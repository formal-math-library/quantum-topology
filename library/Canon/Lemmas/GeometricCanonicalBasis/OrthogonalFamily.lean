import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.CategoryTheory.Shift.Basic
import Mathlib.RingTheory.LocalRing.Basic

/-!
# Orthogonal families of objects

Let `M` be a family of nonzero objects of a linear category with a shift by `ℤ`. If the only
endomorphisms of the members are scalars, their endomorphism rings are local. If there are no
morphisms of negative degree between members, and none of degree zero between different ones, no
member is isomorphic to a shift of another one or to a proper shift of itself.
-/

open CategoryTheory CategoryTheory.Limits

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {C : Type*} [Category* C] [Preadditive C]

/-- A nonzero object whose endomorphisms are scalars has a local endomorphism ring. -/
theorem isLocalRing_end_of_forall_eq_smul (K : Type*) [Field K] [Linear K C] {X : C}
    (h0 : ¬ IsZero X) (h : ∀ f : X ⟶ X, ∃ c : K, f = c • 𝟙 X) : IsLocalRing (End X) := by
  have : Nontrivial (End X) := ⟨0, 1, fun h => h0 ((IsZero.iff_id_eq_zero _).2 h.symm)⟩
  refine .of_isUnit_or_isUnit_one_sub_self fun f => ?_
  obtain ⟨c, rfl⟩ := h f
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul]
    exact Or.inr ((sub_zero (1 : End X)).symm ▸ isUnit_one)
  · exact Or.inl ((isUnit_iff_isIso _).2 ⟨c⁻¹ • 𝟙 _, by simp [smul_smul, hc], by
      simp [smul_smul, hc]⟩)

variable [HasShift C ℤ] {B : Type*} {M : B → C}

/-- No member of an orthogonal family is isomorphic to a shift of another one or to a proper shift
of itself. -/
theorem eq_of_iso_shift (h0 : ∀ b, ¬ IsZero (M b))
    (h : ∀ {b b' : B} {n : ℤ} (f : M b ⟶ (M b')⟦n⟧), n < 0 ∨ n = 0 ∧ b ≠ b' → f = 0) {b b' : B}
    {n : ℤ} (e : M b ≅ (M b')⟦n⟧) : b = b' ∧ n = 0 := by
  have key {b b' : B} {n : ℤ} (e : M b ≅ (M b')⟦n⟧) : ¬ (n < 0 ∨ n = 0 ∧ b ≠ b') := fun hn =>
    h0 b ((IsZero.iff_id_eq_zero _).2 (by rw [← e.hom_inv_id, h e.hom hn, zero_comp]))
  have h₁ := key e
  have h₂ := key ((shiftShiftNeg (M b') n).symm ≪≫ (shiftFunctor _ (-n)).mapIso e.symm)
  have h₃ : n = 0 := by lia
  exact ⟨by_contra fun h' => h₁ (Or.inr ⟨h₃, h'⟩), h₃⟩

end ComparisonTheorems.GeometricCanonicalBasis
