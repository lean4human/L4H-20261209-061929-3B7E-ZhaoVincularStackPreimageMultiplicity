-- trureturing-ref: 837f9c718ae0607cf45876459311ba4677717d22
import Target
import D5.S1.Words.Patterns.ZhaoVincularPreimageRefutations

open D5.S1.Words.Patterns.ZhaoVincularPreimageRefutations

private theorem push_eq (x : Nat) (stack : List Nat) :
    ZhaoPreimageMultiplicity.push x stack = Push false x stack := by
  induction stack with
  | nil => rfl
  | cons a tail ih =>
      have hContains : ZhaoPreimageMultiplicity.Contains123 (x :: a :: tail) ↔
          Contains false (x :: a :: tail) := Iff.rfl
      simp only [ZhaoPreimageMultiplicity.push, Push, hContains, ih]

private theorem process_eq (input stack : List Nat) :
    ZhaoPreimageMultiplicity.process input stack = Process false input stack := by
  induction input generalizing stack with
  | nil => rfl
  | cons x xs ih =>
      rw [ZhaoPreimageMultiplicity.process, Process, push_eq, ih]

private theorem multiplicity_eq (n k : Nat) :
    ZhaoPreimageMultiplicity.multiplicity n k = Multiplicity n k := by
  simp only [ZhaoPreimageMultiplicity.multiplicity, ZhaoPreimageMultiplicity.preimageCount,
    ZhaoPreimageMultiplicity.permutations, ZhaoPreimageMultiplicity.stackSort, process_eq,
    Multiplicity, F, Fibre, Sn, SC]

-- Check one fibre per declaration so each computation has its own heartbeat budget.
private theorem fibre_4352617 :
    IsPerm 7 [4, 3, 5, 2, 6, 1, 7] ∧ F false 7 [4, 3, 5, 2, 6, 1, 7] = 16 := by decide +kernel

private theorem fibre_4352716 :
    IsPerm 7 [4, 3, 5, 2, 7, 1, 6] ∧ F false 7 [4, 3, 5, 2, 7, 1, 6] = 16 := by decide +kernel

private theorem fibre_4362715 :
    IsPerm 7 [4, 3, 6, 2, 7, 1, 5] ∧ F false 7 [4, 3, 6, 2, 7, 1, 5] = 16 := by decide +kernel

private theorem fibre_5432176 :
    IsPerm 7 [5, 4, 3, 2, 1, 7, 6] ∧ F false 7 [5, 4, 3, 2, 1, 7, 6] = 16 := by decide +kernel

private theorem fibre_5643217 :
    IsPerm 7 [5, 6, 4, 3, 2, 1, 7] ∧ F false 7 [5, 6, 4, 3, 2, 1, 7] = 16 := by decide +kernel

private theorem fibre_5743216 :
    IsPerm 7 [5, 7, 4, 3, 2, 1, 6] ∧ F false 7 [5, 7, 4, 3, 2, 1, 6] = 16 := by decide +kernel

private theorem fibre_6432175 :
    IsPerm 7 [6, 4, 3, 2, 1, 7, 5] ∧ F false 7 [6, 4, 3, 2, 1, 7, 5] = 16 := by decide +kernel

private theorem fibre_6432715 :
    IsPerm 7 [6, 4, 3, 2, 7, 1, 5] ∧ F false 7 [6, 4, 3, 2, 7, 1, 5] = 16 := by decide +kernel

private theorem fibre_6453217 :
    IsPerm 7 [6, 4, 5, 3, 2, 1, 7] ∧ F false 7 [6, 4, 5, 3, 2, 1, 7] = 16 := by decide +kernel

private theorem fibre_6532174 :
    IsPerm 7 [6, 5, 3, 2, 1, 7, 4] ∧ F false 7 [6, 5, 3, 2, 1, 7, 4] = 16 := by decide +kernel

private theorem fibre_6534217 :
    IsPerm 7 [6, 5, 3, 4, 2, 1, 7] ∧ F false 7 [6, 5, 3, 4, 2, 1, 7] = 16 := by decide +kernel

private theorem fibre_6542173 :
    IsPerm 7 [6, 5, 4, 2, 1, 7, 3] ∧ F false 7 [6, 5, 4, 2, 1, 7, 3] = 16 := by decide +kernel

private theorem fibre_6542317 :
    IsPerm 7 [6, 5, 4, 2, 3, 1, 7] ∧ F false 7 [6, 5, 4, 2, 3, 1, 7] = 16 := by decide +kernel

/-- At length seven, at least thirteen distinct outputs have exactly sixteen preimages. -/
private theorem multiplicity_seven_lower_bound : 13 ≤ Multiplicity 7 16 := by
  let witnesses : List (List Nat) :=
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
  have hDistinct : witnesses.Nodup := by decide +kernel
  have hWitnesses : ∀ w ∈ witnesses, IsPerm 7 w ∧ F false 7 w = 16 := by
    simp only [witnesses, List.forall_mem_cons]
    exact ⟨fibre_4352617, fibre_4352716, fibre_4362715,
      fibre_5432176, fibre_5643217, fibre_5743216, fibre_6432175,
      fibre_6432715, fibre_6453217, fibre_6532174, fibre_6534217,
      fibre_6542173, fibre_6542317, by simp⟩
  have hSubset : witnesses ⊆ (Sn 7).filter (fun w => F false 7 w == 16) := by
    intro w hw
    simpa only [List.mem_filter, Sn, List.mem_permutations', beq_iff_eq, IsPerm] using
      hWitnesses w hw
  exact hDistinct.length_le_of_subset hSubset

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hSeven := h 7 (by decide)
  rw [multiplicity_eq] at hSeven
  change Multiplicity 7 16 = 12 at hSeven
  exact Nat.not_succ_le_self 12
    (Nat.le_trans multiplicity_seven_lower_bound (Nat.le_of_eq hSeven))
