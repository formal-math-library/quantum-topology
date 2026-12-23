/-
Maps of the half plane in other real affine coordinates, with scaled covectors.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.NearMaps
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Reparametrise

/-!
# Maps in other coordinates

A piece that is glued in at a small scale is seen in other real affine coordinates, and its
covectors are multiplied by a positive number.  The gradient and the linearised equation change by
the scale.

## Main results

* `KnotContact.gradientSize_scaleFibre_comp_affine`: the gradient.
* `KnotContact.boundarySpace_scaleFibre`, `KnotContact.linearTerm_scaleFibre_comp_affine`: the
  boundary condition and the term of order zero of the linearised equation.
-/

open Set
open scoped ContDiff

namespace KnotContact

open Compactness (Target fibreScaling gradientSize)

variable {N : Phase → Phase} {L : Set Phase} {T : Target} {u : ℂ → Phase} {x l c : ℝ} {z : ℂ}

/-- The inverse frames and the scalings of the covectors. -/
theorem inverse_complexFrame_scaleFibre (hc : c ≠ 0) (y Y : Phase) :
    (complexFrame T.acs (scaleFibre c y)).inverse (scaleFibre c Y) =
      (complexFrame (T.scale c).acs y).inverse Y := by
  obtain ⟨e, he, -⟩ := exists_equiv_scaleFibre hc
  have h : complexFrame T.acs (scaleFibre c y) =
      (e : Phase →L[ℝ] Phase).comp (complexFrame (T.scale c).acs y) :=
    ContinuousLinearMap.ext fun v => (complexFrame_scaleFibre hc y v).trans (he _).symm
  rw [h, ContinuousLinearMap.inverse_equiv_comp, ← he]
  simp

/-- The boundary condition and the scalings of the covectors. -/
theorem boundarySpace_scaleFibre (hN : IsRetraction L N) (hc : 0 < c) {y : Phase} (hy : y.2 ≠ 0) :
    boundarySpace N T.acs (scaleFibre c y) = boundarySpace N (T.scale c).acs y := by
  ext v
  obtain ⟨e, he, -⟩ := exists_equiv_scaleFibre hc.ne'
  change fderiv ℝ N _ (complexFrame T.acs _ v) = 0 ↔ fderiv ℝ N y (complexFrame _ y v) = 0
  rw [complexFrame_scaleFibre hc.ne', fderiv_scaleFibre_apply hN hc hy, ← he,
    EmbeddingLike.map_eq_zero_iff]

theorem fderivWithin_scaleFibre_comp_affine (hl : 0 < l) (hc : 0 < c) (hz : z ∈ upperHalf)
    (hu : DifferentiableWithinAt ℝ u upperHalf (x + l * z)) :
    fderivWithin ℝ (fun ζ => scaleFibre c (u (x + l * ζ))) upperHalf z =
      l • (fibreScaling c).comp (fderivWithin ℝ u upperHalf (x + l * z)) := by
  have h₁ : HasFDerivWithinAt (fun ζ : ℂ => x + l * ζ) (l • .id ℝ ℂ) upperHalf z := by
    simpa using (((hasFDerivWithinAt_id (𝕜 := ℝ) z upperHalf).const_smul l).const_add (x : ℂ))
  have h₂ := (hu.hasFDerivWithinAt.comp z h₁ fun ζ hζ => by
    simpa [upperHalf] using mul_nonneg hl.le hζ).fderivWithin
      (ScaledHalfPlane.uniqueDiffOn_upperHalf z hz)
  refine (Compactness.fderivWithin_scaleFibre hc
    (ScaledHalfPlane.uniqueDiffOn_upperHalf z hz)).trans ((congrArg _ h₂).trans ?_)
  ext v <;> simp

/-- The gradient in other coordinates. -/
theorem gradientSize_scaleFibre_comp_affine (hl : 0 < l) (hc : 0 < c) (hz : z ∈ upperHalf)
    (hu : DifferentiableWithinAt ℝ u upperHalf (x + l * z)) :
    gradientSize upperHalf (fun ζ => scaleFibre c (u (x + l * ζ))) z =
      l * gradientSize upperHalf u (x + l * z) := by
  set A := fderivWithin ℝ u upperHalf (x + l * z) with hA
  have h₂ : (ContinuousLinearMap.fst ℝ Space Space).comp (l • (fibreScaling c).comp A) =
      l • (ContinuousLinearMap.fst ℝ Space Space).comp A := rfl
  have h₃ : (ContinuousLinearMap.snd ℝ Space Space).comp (l • (fibreScaling c).comp A) =
      l • c • (ContinuousLinearMap.snd ℝ Space Space).comp A := rfl
  rw [gradientSize, gradientSize, ← hA, fderivWithin_scaleFibre_comp_affine hl hc hz hu, h₂, h₃,
    norm_smul, norm_smul, norm_smul, scaleFibre, norm_smul, Real.norm_of_nonneg hl.le,
    Real.norm_of_nonneg hc.le]
  field_simp

/-- The term of order zero of the linearised equation in other coordinates. -/
theorem linearTerm_scaleFibre_comp_affine (hN : IsRetraction L N)
    (hT : ContDiffOn ℝ ∞ T.acs {x | x.2 ≠ 0}) (hl : 0 < l) (hc : 0 < c) (hz : z ∈ upperHalf)
    (hu : DifferentiableWithinAt ℝ u upperHalf (x + l * z)) (h0 : (u (x + l * z)).2 ≠ 0) :
    linearTerm N (T.scale c).acs (fun ζ => scaleFibre c⁻¹ (u (x + l * ζ))) z =
      l • linearTerm N T.acs u (x + l * z) := by
  have h (v : ℂ) : (l • (fibreScaling c⁻¹).comp (fderivWithin ℝ u upperHalf (x + l * z))) v =
      scaleFibre c⁻¹ (l • fderivWithin ℝ u upperHalf (x + l * z) v) :=
    (map_smul (fibreScaling c⁻¹) l _).symm
  rw [smul_linearTerm, linearTerm, fderivWithin_scaleFibre_comp_affine hl (inv_pos.2 hc) hz hu, h,
    h, ← hN.fderiv_lowTerm_scale hT hc (smul_ne_zero (inv_ne_zero hc.ne') h0)]
  simp only [scaleFibre_scaleFibre_inv hc.ne']

end KnotContact
