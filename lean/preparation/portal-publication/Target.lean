import Mathlib.Data.List.Permutation
import Mathlib.Data.Finset.Card

/-- An occurrence of 1-23, with the last two positions adjacent in the word. -/
def ZhaoPreimageMultiplicity.Contains123 (word : List Nat) : Prop :=
  ∃ i : Fin word.length, ∃ j : Fin word.length,
    i.val < j.val ∧ j.val + 1 < word.length ∧
      word[i.val]! < word[j.val]! ∧ word[j.val]! < word[j.val + 1]!

instance (word : List Nat) : Decidable (ZhaoPreimageMultiplicity.Contains123 word) := by
  unfold ZhaoPreimageMultiplicity.Contains123
  infer_instance

/-- Try to push the next input letter. If forbidden, emit the top and retry.
    The pair records the emitted letters and the resulting stack, top first. -/
def ZhaoPreimageMultiplicity.push (x : Nat) : List Nat → List Nat × List Nat
  | [] => ([], [x])
  | a :: stack =>
    if ZhaoPreimageMultiplicity.Contains123 (x :: a :: stack) then
      let result := ZhaoPreimageMultiplicity.push x stack
      (a :: result.1, result.2)
    else ([], x :: a :: stack)

/-- Process the remaining input, then drain the stack from top to bottom. -/
def ZhaoPreimageMultiplicity.process : List Nat → List Nat → List Nat
  | [], stack => stack
  | x :: xs, stack =>
    let result := ZhaoPreimageMultiplicity.push x stack
    result.1 ++ ZhaoPreimageMultiplicity.process xs result.2

def ZhaoPreimageMultiplicity.stackSort (input : List Nat) : List Nat :=
  ZhaoPreimageMultiplicity.process input []

/-- Enumerate each permutation of 1 through n once. -/
def ZhaoPreimageMultiplicity.permutations (n : Nat) : List (List Nat) :=
  (List.range' 1 n).permutations'

def ZhaoPreimageMultiplicity.preimageCount (n : Nat) (output : List Nat) : Nat :=
  (((ZhaoPreimageMultiplicity.permutations n).filter
    (fun input => ZhaoPreimageMultiplicity.stackSort input == output)).toFinset).card

def ZhaoPreimageMultiplicity.multiplicity (n fibreSize : Nat) : Nat :=
  ((ZhaoPreimageMultiplicity.permutations n).filter
    (fun output => ZhaoPreimageMultiplicity.preimageCount n output == fibreSize)).length

/-- William Zhao, arXiv:2410.17057v1, Conjecture 5.2, second sentence. -/
def wishpool_target_prop : Prop :=
  ∀ n : Nat, 3 ≤ n →
    ZhaoPreimageMultiplicity.multiplicity n (2 ^ (n - 3)) = 2 * n - 2
