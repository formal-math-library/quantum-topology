/-
The tube of a band in a surface times the circle.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Proofs.OrientedTube
import Canon.Bridge.Proofs.CGP.SurgeryGluingCurves

/-!
# Tubes of bands

A band in a surface, thickened along the circle, is a tube in the product of the surface with the
circle.  It lies over half of the circle.

## Main results

* `InstantonKnot.exists_tube_of_band`: the tube.
-/

open scoped Manifold ContDiff
open Set Function Metric Topology Knot InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

open Canon (IsAnnularBand)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N]

/-- **The tube of a band** in a surface times the circle. -/
theorem exists_tube_of_band (o : Manifold.Orientation (𝓡 3) N) {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (Ψ : (S × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N) {e : ℝ × ℝ → S} (he : IsAnnularBand (𝓡 2) e) :
    ∃ (σ : ℝ) (K : Link (𝓡 3) N 1) (T : Tube K), σ ≠ 0 ∧ T.PreservesOrientation o ∧
      ∀ t w, T 0 (t, w) = Ψ (e ((2 * Real.pi)⁻¹ * t, w.re),
        Circle.exp (Real.pi + Real.arctan (σ * w.im))) := by
  have h2 : (2 * Real.pi)⁻¹ ≠ 0 := by positivity
  let κ : ℝ × ℂ → N := fun p => Ψ (e ((2 * Real.pi)⁻¹ * p.1, p.2.re),
    Circle.exp (Real.pi + Real.arctan p.2.im))
  refine exists_tube_preservesOrientation o (κ := κ) ?_ (fun t w => ?_) fun s t w w' h => ?_
  · have h3 : ∀ y, IsLocalDiffeomorphAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun y => Real.pi + Real.arctan y) y := by
      intro y
      have hc : ContDiff ℝ ∞ (fun y : ℝ => Real.pi + Real.arctan y) :=
        contDiff_const.add Real.contDiff_arctan
      obtain ⟨d, h0, hd⟩ : ∃ d : ℝ, d ≠ 0 ∧
          HasDerivAt (fun y : ℝ => Real.pi + Real.arctan y) d y :=
        ⟨1 / (1 + y ^ 2), by positivity, (Real.hasDerivAt_arctan y).const_add Real.pi⟩
      have hb : Function.Bijective (fderiv ℝ (fun y : ℝ => Real.pi + Real.arctan y) y) := by
        rw [hd.hasFDerivAt.fderiv]
        refine ⟨fun a b e => ?_, fun b => ?_⟩
        · simpa [h0] using e
        · exact ⟨b / d, by simp [h0]⟩
      refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint
        (Filter.Eventually.of_forall fun _ => hc.contMDiff.contMDiffAt) ?_
      rw [mfderiv_eq_fderiv]
      exact hb
    let A : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ :=
      (ContinuousLinearEquiv.smulLeft (Units.mk0 _ h2) : ℝ ≃L[ℝ] ℝ).prodCongr (.refl ℝ ℂ)
    have h4 : IsLocalDiffeomorph 𝓘(ℝ) (𝓡 1) ∞ (Circle.exp ∘ fun y => Real.pi + Real.arctan y) :=
      fun y => (h3 y).comp _ _ (Manifold.isLocalDiffeomorph_circleExp _)
    exact fun p => ((A.toDiffeomorph.isLocalDiffeomorph p).comp _ _
      (Canon.tubeBandCoord.isLocalDiffeomorph _)).comp _ _
        ((he.isLocalDiffeomorph.prodMap h4 _).comp _ _ (Ψ.isLocalDiffeomorph _))
  · simp only [κ]
    rw [mul_add, inv_mul_cancel₀ Real.two_pi_pos.ne', he.periodic]
  · obtain ⟨h3, h4⟩ := Prod.ext_iff.1 (Ψ.injective h)
    obtain ⟨h5, m, h6⟩ := he.injective_mod _ _ h3
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h4
    have h7 : k = 0 := by
      have h8 := Real.neg_pi_div_two_lt_arctan w.im
      have h9 := Real.neg_pi_div_two_lt_arctan w'.im
      have h10 := Real.arctan_lt_pi_div_two w.im
      have h11 := Real.arctan_lt_pi_div_two w'.im
      have h12 : (k : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith [Real.pi_pos]
      have h13 : (-1 : ℝ) * (2 * Real.pi) < k * (2 * Real.pi) := by linarith [Real.pi_pos]
      have h14 := lt_of_mul_lt_mul_right h12 Real.two_pi_pos.le
      have h15 := lt_of_mul_lt_mul_right h13 Real.two_pi_pos.le
      norm_cast at h14 h15
      omega
    refine ⟨Complex.ext h5 (Real.arctan_injective ?_), -m, ?_⟩
    · simpa [h7] using hk
    · push_cast
      rw [show (m : ℝ) = (2 * Real.pi)⁻¹ * (t - s) by linear_combination -h6]
      field_simp
      ring

end FurtherProofs.InstantonKnot
