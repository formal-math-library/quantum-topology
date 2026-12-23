/-
The curve of genus two as a double torus.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.LabelCrossing
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SewnTori
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CurveCrossing
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.LabelCover
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.NeckSheets
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.CrossedPairs
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.RealSurface

/-!
# The curve of genus two as a double torus

The curve of genus two has the coordinates of a double torus for which the two maps to the circle
are the two functions of the curve, up to squares.  So its coverings are the slices of the ends of
the product of the plane without two points and the double torus, and the covering of the curve is
connected.

## Main results

* `FurtherProofs.PropertyP.exists_isFramedDoubleTorus_curve`
* `FurtherProofs.PropertyP.pathConnectedSpace_curveRoots`
-/

open FloerAnalysis.Diag.Hyperelliptic
open scoped ContDiff Manifold
open Set Function

noncomputable section

namespace FurtherProofs.PropertyP

/-- **The curve is a double torus**, and its functions are the labels of the torus up to squares. -/
theorem exists_isFramedDoubleTorus_curve : ∃ (up low : ℂ → Curve 2) (α : Fin 2 → C(Curve 2, Circle))
    (n : Fin 3 → Curve 2 → ℝ) (u : Fin 3 → (x : Curve 2) → TangentSpace 𝓘(ℝ, ℂ) x)
    (r : Fin 2 → Curve 2 → ℂ), IsFramedDoubleTorus up low α n u ∧ (∀ i, Continuous (r i)) ∧
      ∀ i x, (α i x : ℂ) = r i x ^ 2 * curveRoots.toFun i x := by
  obtain ⟨β, hβ⟩ := isDoubleTorus_sewnTori.exists_isTorusLabel
  obtain ⟨o⟩ := StableMappingClass.Moduli.exists_orientation_real (Curve 2)
  obtain ⟨o'⟩ := StableMappingClass.Moduli.exists_orientation_real SewnTori
  obtain ⟨Φ, r, t, hr, ht, hΦ⟩ := isCrossedPair_curveDirection.exists_diffeomorph o o'
    Complex.finrank_real_complex Complex.finrank_real_complex (isOfType 2) isOfType_sewnTori
    (hβ.isCrossedPair isDoubleTorus_sewnTori)
  have h := isDoubleTorus_sewnTori.comp_diffeomorph Φ.symm
  obtain ⟨n, u, hn, hu⟩ := h.exists_isStableFrame
  have hα : IsTorusLabel 𝓘(ℝ, ℂ) (Φ.symm ∘ upperTorus) (Φ.symm ∘ lowerTorus) fun i => β i ∘ Φ :=
    ⟨fun i => (hβ.contMDiff i).comp Φ.contMDiff, fun i z hz => by simpa using hβ.apply_up i z hz,
      fun i z hz => by simpa using hβ.apply_low i z hz⟩
  have hr' : ∀ i, Continuous (![r, t] i) := fun i => by
    fin_cases i
    exacts [hr.continuous, ht.continuous]
  have hr2 : ∀ i x, ![r, t] i x ^ 2 * curveDirection i x = β i (Φ x) := fun i x => by
    fin_cases i
    exacts [(hΦ x).1, (hΦ x).2]
  have h0 : ∀ i x, 0 < ‖curveRoots.toFun i x‖ := fun i x => norm_pos_iff.2 (curveRoots.ne_zero i x)
  refine ⟨_, _, fun i => ⟨β i ∘ Φ, (hα.contMDiff i).continuous⟩, n, u,
    fun i x => ![r, t] i x * ((√‖curveRoots.toFun i x‖)⁻¹ : ℝ),
    ⟨h, hα, hn, fun i z hz => (hu z hz i).1, fun i z hz => (hu z hz i).2⟩, fun i => ?_,
      fun i x => (hr2 i x).symm.trans ?_⟩
  · exact (hr' i).mul (Complex.continuous_ofReal.comp
      ((Real.continuous_sqrt.comp (curveRoots.continuous_toFun i).norm).inv₀ fun x =>
        (Real.sqrt_pos.2 (h0 i x)).ne'))
  · rw [mul_pow, ← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (h0 i x).le, mul_assoc,
      Complex.ofReal_inv, ← div_eq_inv_mul]
    rfl

/-- **The covering of the curve is connected.** -/
instance pathConnectedSpace_curveRoots : PathConnectedSpace curveRoots.Cover := by
  obtain ⟨up, low, α, n, u, r, h, hr, hα⟩ := exists_isFramedDoubleTorus_curve
  have h0 : ∀ i x, r i x ≠ 0 := fun i x h0 => (α i x).coe_ne_zero (by
    rw [hα, h0, zero_pow two_ne_zero, zero_mul])
  have h1 : ∀ i x, curveRoots.toFun i (id x) = (r i x)⁻¹ ^ 2 * (circleRoots α).toFun i x :=
    fun i x => by
      rw [inv_pow]
      exact ((inv_mul_eq_iff_eq_mul₀ (pow_ne_zero 2 (h0 i x))).2 (hα i x)).symm
  have := h.isDoubleTorus.pathConnectedSpace_circleRoots h.isTorusLabel
  refine (range_eq_univ.1 ?_ : Surjective (RootData.coverMap h1)).pathConnectedSpace
    (RootData.continuous_coverMap h1 continuous_id fun i => (hr i).inv₀ (h0 i))
  rw [RootData.range_coverMap, range_id, preimage_univ]

end FurtherProofs.PropertyP
