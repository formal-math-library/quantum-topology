/-
Complexes with one line under isomorphisms.
-/
import Canon.Lemmas.FloerTheory.TwistedInfinity.Laurent

/-!
# One line under isomorphisms of complexes

## Main results

* `FloerTheory.TwistedInfinity.HasOneLine.of_linearEquiv`: one line along an isomorphism of complexes.
* `FloerTheory.TwistedInfinity.HasOneLine.of_isUnit`: conjugate matrices.
* `FloerTheory.TwistedInfinity.HasOneLine.of_equiv`: renamed generators.
-/

open Matrix

namespace FloerTheory.TwistedInfinity.HasOneLine

variable {A : Type*} [CommRing A] {χ : A →+* ℤ} {G G' : Type*} [Fintype G] [Fintype G']
  {D : Matrix G G A}

/-- **One line along an isomorphism of complexes**, with the same character. -/
theorem of_linearEquiv (h : HasOneLine χ D) {D' : Matrix G' G' A} (f : (G → A) ≃ₗ[A] (G' → A))
    (hf : ∀ v, D' *ᵥ f v = f (D *ᵥ v)) : HasOneLine χ D' := by
  obtain ⟨e, he, hk⟩ := h
  have hker (v) (hv : v ∈ LinearMap.ker D'.mulVecLin) : f.symm v ∈ LinearMap.ker D.mulVecLin := by
    refine f.injective ?_
    rw [mulVecLin_apply, ← hf, f.apply_symm_apply, map_zero]
    exact hv
  refine ⟨e.comp (f.symm.toLinearMap.restrict hker), he.comp fun v => ⟨⟨f v, ?_⟩,
    Subtype.ext (f.symm_apply_apply v.1)⟩, fun v => (hk _).trans ⟨fun ⟨w, hw⟩ => ⟨f w, ?_⟩,
      fun ⟨w, hw⟩ => ⟨f.symm w, ?_⟩⟩⟩
  · rw [LinearMap.mem_ker, mulVecLin_apply, hf, show D *ᵥ v.1 = 0 from v.2, map_zero]
  · rw [hf, hw]
    exact f.apply_symm_apply v.1
  · refine f.injective ?_
    rw [← hf, f.apply_symm_apply, hw]
    exact (f.apply_symm_apply v.1).symm

/-- One line for a conjugate matrix. -/
theorem of_isUnit [DecidableEq G] (h : HasOneLine χ D) {D' P : Matrix G G A} (hP : IsUnit P)
    (hD : D' * P = P * D) : HasOneLine χ D' := by
  obtain ⟨P, rfl⟩ := hP
  refine h.of_linearEquiv (Matrix.toLin'OfInv P.inv_mul P.mul_inv) fun v => ?_
  simp [Matrix.toLin'OfInv, hD]

/-- One line after renaming the generators. -/
theorem of_equiv (h : HasOneLine χ D) {D' : Matrix G' G' A} (e : G ≃ G')
    (hD : ∀ x y, D' (e x) (e y) = D x y) : HasOneLine χ D' := by
  obtain rfl : D' = D.submatrix e.symm e.symm := Matrix.ext fun x y => by
    rw [submatrix_apply, ← hD, e.apply_symm_apply, e.apply_symm_apply]
  exact h.of_linearEquiv (LinearEquiv.funCongrLeft A A e.symm) fun v =>
    (submatrix_mulVec_equiv D (v ∘ e.symm) e.symm e.symm).trans
      (congrArg (fun w => (D *ᵥ w) ∘ e.symm) (funext fun i => congrArg v (e.symm_apply_apply i)))

end FloerTheory.TwistedInfinity.HasOneLine
