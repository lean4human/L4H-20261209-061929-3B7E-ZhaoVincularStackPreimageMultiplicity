-- trureturing-ref: 837f9c718ae0607cf45876459311ba4677717d22
import Target
import D5.S1.Words.Patterns.ZhaoVincularPreimageRefutations

open ZhaoPreimageMultiplicity
open D5.S1.Words.Patterns.ZhaoVincularPreimageRefutations (IsPerm)

-- Scan adjacent pairs for the last two letters of a 1-23 occurrence.
private def risingAbove (x : Nat) : List Nat → Bool
  | a :: b :: rest => (x < a && a < b) || risingAbove x (b :: rest)
  | _ => false

private theorem risingAbove_spec (x : Nat) (word : List Nat) :
    risingAbove x word = true ↔
      ∃ j : Nat, j + 1 < word.length ∧ x < word[j]! ∧ word[j]! < word[j + 1]! := by
  induction word with
  | nil => simp [risingAbove]
  | cons a tail ih =>
    cases tail with
    | nil => simp [risingAbove]
    | cons b rest =>
      simp only [risingAbove, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih]
      constructor
      · rintro (⟨hxa, hab⟩ | ⟨j, hj, hx, hlt⟩)
        · exact ⟨0, by simp, hxa, hab⟩
        · exact ⟨j + 1, by simpa only [List.length_cons, Nat.add_lt_add_iff_right] using hj,
            by simpa only [List.getElem!_cons_succ] using hx,
            by simpa only [List.getElem!_cons_succ] using hlt⟩
      · rintro ⟨j, hj, hx, hlt⟩
        cases j with
        | zero => exact Or.inl ⟨hx, hlt⟩
        | succ j =>
          exact Or.inr ⟨j, by simpa only [List.length_cons, Nat.add_lt_add_iff_right] using hj,
            by simpa only [List.getElem!_cons_succ] using hx,
            by simpa only [List.getElem!_cons_succ] using hlt⟩

private def containsFast : List Nat → Bool
  | [] => false
  | x :: xs => risingAbove x xs || containsFast xs

private theorem containsFast_indices (word : List Nat) :
    containsFast word = true ↔
      ∃ i j : Nat, i < j ∧ j + 1 < word.length ∧
        word[i]! < word[j]! ∧ word[j]! < word[j + 1]! := by
  induction word with
  | nil => simp [containsFast]
  | cons x xs ih =>
    simp only [containsFast, Bool.or_eq_true, risingAbove_spec, ih]
    constructor
    · rintro (⟨j, hj, hx, hlt⟩ | ⟨i, j, hij, hj, hx, hlt⟩)
      · exact ⟨0, j + 1, Nat.zero_lt_succ _, by simpa using hj,
          by simpa only [List.getElem!_cons_zero, List.getElem!_cons_succ] using hx,
          by simpa only [List.getElem!_cons_succ] using hlt⟩
      · exact ⟨i + 1, j + 1, Nat.succ_lt_succ hij, by simpa using hj,
          by simpa only [List.getElem!_cons_succ] using hx,
          by simpa only [List.getElem!_cons_succ] using hlt⟩
    · rintro ⟨i, j, hij, hj, hx, hlt⟩
      cases j with
      | zero => omega
      | succ j =>
        have hj' : j + 1 < xs.length := by simpa using hj
        cases i with
        | zero =>
          exact Or.inl ⟨j, hj',
            by simpa only [List.getElem!_cons_zero, List.getElem!_cons_succ] using hx,
            by simpa only [List.getElem!_cons_succ] using hlt⟩
        | succ i =>
          exact Or.inr ⟨i, j, Nat.lt_of_succ_lt_succ hij, hj',
            by simpa only [List.getElem!_cons_succ] using hx,
            by simpa only [List.getElem!_cons_succ] using hlt⟩

private theorem containsFast_spec (word : List Nat) :
    containsFast word = true ↔ Contains123 word := by
  rw [containsFast_indices]
  constructor
  · rintro ⟨i, j, hij, hj, hi, hlt⟩
    exact ⟨⟨i, by omega⟩, ⟨j, by omega⟩, hij, hj, hi, hlt⟩
  · rintro ⟨i, j, hij, hj, hi, hlt⟩
    exact ⟨i.val, j.val, hij, hj, hi, hlt⟩

private def pushFast (x : Nat) : List Nat → List Nat × List Nat
  | [] => ([], [x])
  | a :: stack =>
    if containsFast (x :: a :: stack) then
      let result := pushFast x stack
      (a :: result.1, result.2)
    else ([], x :: a :: stack)

private theorem pushFast_eq (x : Nat) (stack : List Nat) :
    pushFast x stack = push x stack := by
  induction stack with
  | nil => rfl
  | cons a stack ih => simp only [pushFast, push, containsFast_spec, ih]

private def processFast : List Nat → List Nat → List Nat
  | [], stack => stack
  | x :: xs, stack =>
    let result := pushFast x stack
    result.1 ++ processFast xs result.2

private theorem processFast_eq (input stack : List Nat) :
    processFast input stack = process input stack := by
  induction input generalizing stack with
  | nil => rfl
  | cons x xs ih => simp only [processFast, process, pushFast_eq, ih]

private def sortFast (input : List Nat) : List Nat := processFast input []

private theorem sortFast_eq (input : List Nat) : sortFast input = stackSort input :=
  processFast_eq input []

-- The thirteen outputs from the previous proof of Zhao's multiplicity
-- counterexample, with permutation membership as in the cited TrureTuring source.
private def witnesses : List (List Nat) :=
    [[4, 3, 5, 2, 6, 1, 7],
     [4, 3, 5, 2, 7, 1, 6],
     [4, 3, 6, 2, 7, 1, 5],
     [5, 4, 3, 2, 1, 7, 6],
     [5, 6, 4, 3, 2, 1, 7],
     [5, 7, 4, 3, 2, 1, 6],
     [6, 4, 3, 2, 1, 7, 5],
     [6, 4, 3, 2, 7, 1, 5],
     [6, 4, 5, 3, 2, 1, 7],
     [6, 5, 3, 2, 1, 7, 4],
     [6, 5, 3, 4, 2, 1, 7],
     [6, 5, 4, 2, 1, 7, 3],
     [6, 5, 4, 2, 3, 1, 7]]
private def selectOutputs (inputs : List (List Nat)) : List (List Nat) :=
  (inputs.map sortFast).filter witnesses.contains

-- In permutation-enumeration order, record the zero-based witness index for
-- each output retained by selectOutputs. The kernel checks this entire trace.
private def witnessIndices : List Nat :=
  [7, 2, 7, 7, 2, 2, 7, 7, 7, 7, 7, 2, 2, 1, 1, 1, 1, 5, 5, 5, 5, 1, 5, 5, 5, 5, 5, 5, 1, 1, 5,
   5, 1, 1, 1, 1, 5, 5, 5, 5, 3, 3, 1, 3, 3, 1, 1, 3, 3, 3, 3, 1, 3, 3, 3, 3, 1, 3, 3, 3, 3, 2,
   2, 2, 2, 2, 2, 7, 6, 6, 2, 7, 6, 6, 2, 2, 7, 6, 6, 7, 6, 6, 2, 7, 6, 6, 7, 6, 6, 2, 7, 6, 6,
   7, 6, 6, 9, 9, 9, 9, 9, 9, 9, 9, 11, 11, 11, 11, 12, 0, 10, 10, 0, 0, 12, 12, 12, 8, 8, 8,
   8, 0, 4, 4, 4, 4, 0, 4, 4, 4, 4, 11, 11, 11, 11, 10, 10, 12, 10, 10, 10, 12, 10, 12, 12, 9,
   9, 9, 9, 9, 9, 9, 9, 4, 4, 0, 0, 4, 4, 0, 0, 8, 8, 0, 8, 8, 0, 4, 4, 4, 4, 11, 11, 11, 11,
   12, 0, 10, 10, 8, 8, 0, 8, 8, 12, 0, 12, 12, 11, 11, 11, 11, 8, 8, 10, 10, 8, 8, 0, 12, 10,
   10, 0, 10, 12, 10, 12, 12]

private def decodeWitnesses : List (List Nat) :=
  witnessIndices.map fun i => witnesses[i]!

private theorem selectedOutputs_seven :
    selectOutputs (permutations 7) = decodeWitnesses := by
  decide +kernel

private theorem witness_counts :
    witnesses.all (fun w => decodeWitnesses.count w == 16) = true := by
  decide +kernel

private theorem preimageCount_eq_count (n : Nat) (w : List Nat) :
    preimageCount n w = ((permutations n).map sortFast).count w := by
  have hNodup : (permutations n).Nodup :=
    (List.permutations_perm_permutations' _).nodup_iff.mp
      (List.nodup_permutations _ (List.nodup_range' _))
  calc
    preimageCount n w = ((permutations n).filter (fun input => stackSort input == w)).length :=
      List.toFinset_card_of_nodup (hNodup.filter _)
    _ = ((permutations n).map sortFast).count w := by
      simp only [List.count_eq_length_filter, List.filter_map, List.length_map,
        Function.comp_def, sortFast_eq]

private theorem witness_fibre (w : List Nat) (hw : w ∈ witnesses) :
    preimageCount 7 w = 16 := by
  have hContains : witnesses.contains w = true := List.contains_iff_mem.mpr hw
  calc
    preimageCount 7 w = ((permutations 7).map sortFast).count w :=
      preimageCount_eq_count 7 w
    _ = (selectOutputs (permutations 7)).count w := (List.count_filter hContains).symm
    _ = decodeWitnesses.count w := congrArg (List.count w) selectedOutputs_seven
    _ = 16 := beq_iff_eq.mp (List.all_eq_true.mp witness_counts w hw)

private theorem multiplicity_seven_lower_bound : 13 ≤ multiplicity 7 16 := by
  have hDistinct : witnesses.Nodup := by decide +kernel
  have hPerms : witnesses.all (fun w => decide (IsPerm 7 w)) = true := by decide +kernel
  have hSubset : witnesses ⊆ (permutations 7).filter (fun w => preimageCount 7 w == 16) := by
    intro w hw
    have hPerm : IsPerm 7 w := of_decide_eq_true (List.all_eq_true.mp hPerms w hw)
    exact List.mem_filter.mpr ⟨List.mem_permutations'.mpr hPerm, beq_iff_eq.mpr (witness_fibre w hw)⟩
  unfold multiplicity
  exact hDistinct.length_le_of_subset hSubset

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hSeven := h 7 (by decide)
  have hPower : (2 : Nat) ^ (7 - 3) = 16 := rfl
  have hLinear : 2 * 7 - 2 = 12 := rfl
  rw [hPower, hLinear] at hSeven
  exact Nat.not_succ_le_self 12
    (Nat.le_trans multiplicity_seven_lower_bound (Nat.le_of_eq hSeven))
