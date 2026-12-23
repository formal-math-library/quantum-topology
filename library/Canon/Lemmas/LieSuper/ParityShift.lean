import Canon.Lemmas.LieSuper.Classical

/-!
# The parity shift of a super vector space

Exchanging the even and the odd basis vectors of a super vector space changes neither the degrees
of its matrices nor their supercommutator, and it turns the matrices that preserve an even form
with Gram matrix `G` in the graded sense into those that preserve the form with Gram matrix
`(-1)^(ε a) G a b`; the latter is skew-supersymmetric when the former is supersymmetric.

## Main results

* `LieSuperalgebraB.reindex_mem_parityPart_iff`: the degree of a matrix is unchanged.
* `LieSuperalgebraB.superCommutator_reindex`: the supercommutator is unchanged.
* `LieSuperalgebraB.superSkew_reindex_iff`: a matrix preserves `G` in the graded sense exactly
  when, after the exchange, it preserves `(-1)^(ε a) G a b`.
-/

open Matrix

namespace LieSuperalgebraB

variable {R : Type*} [CommRing R] {ι ι' : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι]
  [DecidableEq ι'] {ε : ι → ZMod 2} {ε' : ι' → ZMod 2} (e : ι ≃ ι')

omit [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] in
/-- A matrix has the same degree before and after the exchange of the even and the odd basis
vectors. -/
theorem reindex_mem_parityPart_iff (he : ∀ a, ε' (e a) = ε a + 1) {i : ZMod 2}
    {X : Matrix ι ι R} :
    Matrix.reindex e e X ∈ parityPart ε' i ↔ X ∈ parityPart ε i := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hs : ∀ a b, ε' (e a) + ε' (e b) = ε a + ε b := by
    intro a b
    rw [he, he]
    linear_combination h11
  rw [mem_parityPart, mem_parityPart]
  constructor
  · intro h a b hab
    have := h (e a) (e b) (by rwa [hs])
    simpa using this
  · intro h a b hab
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    rw [hs] at hab
    simpa using h a b hab

/-- The supercommutator of two matrices is the same before and after the exchange of the even and
the odd basis vectors. -/
theorem superCommutator_reindex (he : ∀ a, ε' (e a) = ε a + 1) (X Y : Matrix ι ι R) :
    LieSuper.superCommutator (parityPart (R := R) ε') (Matrix.reindex e e X)
        (Matrix.reindex e e Y) =
      Matrix.reindex e e (LieSuper.superCommutator (parityPart (R := R) ε) X Y) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hs : ∀ a b, ε' (e a) + ε' (e b) = ε a + ε b := by
    intro a b
    rw [he, he]
    linear_combination h11
  ext a b
  obtain ⟨a, rfl⟩ := e.surjective a
  obtain ⟨b, rfl⟩ := e.surjective b
  have hr : ∀ Z : Matrix ι ι R, ∀ u v, Matrix.reindex e e Z (e u) (e v) = Z u v := fun Z u v => by
    simp
  rw [hr, superCommutator_matrix_apply, superCommutator_matrix_apply, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hr, hr, hr, hr, hs, hs]

omit [DecidableEq ι] [DecidableEq ι'] in
/-- A matrix preserves an even form with Gram matrix `G` in the graded sense exactly when, after
the exchange of the even and the odd basis vectors, it preserves the form with Gram matrix
`(-1)^(ε a) G a b` in the graded sense. -/
theorem superSkew_reindex_iff (he : ∀ a, ε' (e a) = ε a + 1) {G : Matrix ι ι R}
    {G' : Matrix ι' ι' R} (hG : ∀ a b, ε a ≠ ε b → G a b = 0)
    (hG' : ∀ a b, G' (e a) (e b) = (-1 : R) ^ (ε a).val * G a b) (X : Matrix ι ι R) :
    (∀ a b, ((Matrix.reindex e e X)ᵀ * G') a b +
        (-1 : R) ^ ((ε' a + ε' b).val * (ε' a).val) * (G' * Matrix.reindex e e X) a b = 0) ↔
      ∀ a b, (Xᵀ * G) a b + (-1 : R) ^ ((ε a + ε b).val * (ε a).val) * (G * X) a b = 0 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have key : ∀ a b, ((Matrix.reindex e e X)ᵀ * G') (e a) (e b) +
      (-1 : R) ^ ((ε' (e a) + ε' (e b)).val * (ε' (e a)).val) *
        (G' * Matrix.reindex e e X) (e a) (e b) =
      (-1 : R) ^ (ε b).val *
        ((Xᵀ * G) a b + (-1 : R) ^ ((ε a + ε b).val * (ε a).val) * (G * X) a b) := by
    intro a b
    have e1 : ((Matrix.reindex e e X)ᵀ * G') (e a) (e b) = (-1 : R) ^ (ε b).val * (Xᵀ * G) a b := by
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum, ← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hG']
      by_cases hcb : ε c = ε b
      · simp [hcb]
        ring
      · rw [hG c b hcb]
        simp
    have e2 : (G' * Matrix.reindex e e X) (e a) (e b) = (-1 : R) ^ (ε a).val * (G * X) a b := by
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum, ← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hG']
      simp
      ring
    rw [e1, e2, he, he]
    rcases ZMod.two_eq_zero_or_one (ε a) with ha | ha <;>
      rcases ZMod.two_eq_zero_or_one (ε b) with hb | hb <;>
      simp [ha, hb, h11, ZMod.val_one] <;> ring
  constructor
  · intro h a b
    have h1 := h (e a) (e b)
    rw [key] at h1
    exact (IsUnit.mul_right_eq_zero (isUnit_one.neg.pow _)).1 h1
  · intro h a b
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    rw [key, h a b, mul_zero]

end LieSuperalgebraB
