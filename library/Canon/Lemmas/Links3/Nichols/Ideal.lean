import Canon.Published3.Nichols.Algebra

/-!
# The ideal of a Nichols algebra: rules

The ideal of the Nichols algebra of a braiding matrix is stable under the skew derivations on both
sides and under changes of scale of the generators, so that these pass to the Nichols algebra.

## Main results

* `Published3.mem_nicholsIdeal_iff`: an element belongs to the ideal if it has no constant term and
  its right skew derivatives belong to the ideal.
* `Published3.rescale_mem_nicholsIdeal`, `Published3.rightDerivation_mem_nicholsIdeal`,
  `Published3.leftDerivation_mem_nicholsIdeal`: the ideal is stable.
-/

namespace Published3

open FreeAlgebra Nichols

variable {k I : Type*} [Field k] [DecidableEq I] {q : I → I → kˣ} {a : FreeAlgebra k I}

/-- An element belongs to the ideal of the Nichols algebra exactly if it has no constant term and
all its right skew derivatives belong to the ideal. -/
theorem mem_nicholsIdeal_iff : a ∈ nicholsIdeal q ↔
    algebraMapInv a = 0 ∧ ∀ i, rightDerivation q i a ∈ nicholsIdeal q := by
  refine ⟨fun h => ⟨h [], fun i w => ?_⟩, fun h w => ?_⟩
  · rw [← wordDerivation_concat]
    exact h _
  · induction w using List.reverseRecOn with
    | nil => exact h.1
    | append_singleton w i _ =>
      rw [wordDerivation_concat]
      exact h.2 i w

/-- The ideal is stable under the right skew derivations. -/
theorem rightDerivation_mem_nicholsIdeal (i : I) (ha : a ∈ nicholsIdeal q) :
    rightDerivation q i a ∈ nicholsIdeal q :=
  (mem_nicholsIdeal_iff.1 ha).2 i

/-- The ideal is stable under changes of scale. -/
theorem rescale_mem_nicholsIdeal (c : I → kˣ) (ha : a ∈ nicholsIdeal q) :
    rescale c a ∈ nicholsIdeal q := fun w => by
  rw [wordDerivation_rescale, map_smul, algebraMapInv_rescale, ha, smul_zero]

/-- The right and the left skew derivatives have the same constant term. -/
theorem algebraMapInv_leftDerivation (q : I → I → kˣ) (i : I) (a : FreeAlgebra k I) :
    algebraMapInv (leftDerivation q i a) = algebraMapInv (rightDerivation q i a) := by
  induction a with
  | grade0 r => simp
  | grade1 j => simp
  | mul a b ha hb =>
    simp only [leftDerivation_mul, rightDerivation_mul, map_add, map_mul, ha, hb,
      algebraMapInv_rescale]
    ring
  | add a b ha hb => simp [ha, hb]

/-- The ideal is stable under the left skew derivations. -/
theorem leftDerivation_mem_nicholsIdeal (i : I) (ha : a ∈ nicholsIdeal q) :
    leftDerivation q i a ∈ nicholsIdeal q := fun w => by
  have h : wordDerivation q w (leftDerivation q i a) =
      leftDerivation q i (wordDerivation q w a) := by
    induction w with
    | nil => rfl
    | cons j w ih => rw [wordDerivation_cons, ih, rightDerivation_leftDerivation,
        wordDerivation_cons]
  rw [h, algebraMapInv_leftDerivation, ← wordDerivation_cons]
  exact ha _

end Published3
