/-
Equivariant functions with the same zeros as a generic section.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Sections
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cut.Congruence
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cut.Number
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.BlownUpFamilies
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.NearbyTransverse

/-!
# Generic sections and equivariant functions

A generic section of the line bundle of a basepoint is smooth along smooth families only.  There is
an equivariant function, of class `C²` in the norm of `L²`, that has the same zeros on the moduli
spaces of trajectories of dimension two, with the same derivatives.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegular.exists_isCutFunction`: the function.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegular.exists_integralCut_eq`: its zeros are counted
  as those of the section.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MonopoleFloer

namespace FurtherProofs.MonopoleKnot

/-- Numbers near each other vanish together. -/
theorem eq_zero_iff_of_norm_sub_le {a b : ℂ} (h : ‖a - b‖ ≤ 3 / 4 * ‖b‖) : a = 0 ↔ b = 0 := by
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · rw [h0, zero_sub, norm_neg] at h
    exact norm_eq_zero.1 (by linarith [norm_nonneg b])
  · rw [h0, sub_zero, norm_zero, mul_zero] at h
    exact norm_le_zero_iff.1 h

namespace SliceDatum

/-- **An equivariant function near a generic section**, with the same zeros. -/
theorem IsRegular.exists_isCutFunction {D : SliceDatum} (hD : D.IsRegular) {p : D.Slice}
    {σ : BlownUp D.Slice → ℂ}
    (hσ : IsGenericSection D.isLocalFrameOn D.field D.perturbation p σ) {P : PhaseAtlas D.frame}
    {τ : MonopoleFloer.Field D.Slice → ℂ} (hτ : D.IsBasepointFactor p P.character τ) :
    ∃ f g, D.IsEquivariantFunction P.character f ∧ D.IsEquivariantFunction P.character g ∧
      D.IsCutFunction f g 3 ∧ (∀ c, D.IsOnTrajectory 2 c →
        ‖τ c * f c - σ (blowUp D.frame c)‖ ≤ 3 / 4 * ‖σ (blowUp D.frame c)‖) ∧
        D.HasSameZeros σ fun c => τ c.blowDown * f c.blowDown := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hτ0 (x) : τ x ≠ 0 := norm_ne_zero_iff.1 ((hτ.norm_eq_one x).trans_ne one_ne_zero)
  let s (x : MonopoleFloer.Field D.Slice) : ℂ := (τ x)⁻¹ * σ (blowUp D.frame x)
  have hs {k : ℕ} {z : (Fin k → ℝ) → MonopoleFloer.Field D.Slice} (hz : IsSmoothFamily z)
      (hz0 : ∀ t, (z t).2 ≠ 0) : ContDiff ℝ ∞ fun t => s (z t) :=
    ((hτ.contDiff hz).inv fun t => hτ0 _).mul
      (hσ.1.2 k _ (isSmoothPointFamily_blowUp D.isLocalFrameOn hz hz0))
  have hsg (x) (hx : IsSmoothField x) (g) (hg : g ∈ gaugeGroup D.Slice) :
      s (gaugeField D.isLocalFrameOn D.field g x) = P.character g * s x := by
    have h1 := hτ.apply_gaugeField hx hg
    have h2 := hσ.1.apply_gauge hg (c := blowUp D.frame x) ⟨hx.1,
      ((_ : ℝ) • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hx.2⟩
    simp only [s, blowUp_gaugeField hu0 hg, h2]
    have h3 := hτ0 x
    have h4 := hτ0 (gaugeField D.isLocalFrameOn D.field g x)
    field_simp
    linear_combination -σ (blowUp D.frame x) * h1
  have hσs (x) : σ (blowUp D.frame x) = τ x * s x := (mul_inv_cancel_left₀ (hτ0 x) _).symm
  have hd {F : MonopoleFloer.Field D.Slice → ℂ}
      (hF : ∀ {k : ℕ} {z : (Fin k → ℝ) → MonopoleFloer.Field D.Slice}, IsSmoothFamily z →
        (∀ t, (z t).2 ≠ 0) → ContDiff ℝ ∞ fun t => F (z t)) {x k : MonopoleFloer.Field D.Slice}
      (hx : IsSmoothField x) (hx0 : x.2 ≠ 0) (hk : IsSmoothField k) (h0 : F x = 0) :
      deriv (fun r : ℝ => τ (x + r • k) * F (x + r • k)) 0 =
        τ x * deriv (fun r : ℝ => F (x + r • k)) 0 := by
    have h1 := (differentiableAt_of_ne_zero (fun hz _ => hτ.contDiff hz) hx hx0 hk).hasDerivAt.mul
      (differentiableAt_of_ne_zero hF hx hx0 hk).hasDerivAt
    refine h1.deriv.trans ?_
    simp [h0]
  have hst (x y z) (hx : D.IsGenerator x) (hy : D.IsGenerator y)
      (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z) (h0 : s (z 0) = 0) :
      D.IsTransverse s x y z := by
    have hc := isSmoothField_slice hz.smooth 0
    have hc0 := hz.spinor_ne_zero hu hu0 D.isTame hx.spinor_ne_zero 0
    obtain ⟨a, ha⟩ := hx.exists_isRepresentedBy
    obtain ⟨b, hb⟩ := hy.exists_isRepresentedBy
    have h1 := (hσ.2 a b _ (isTrajectory_iff.2 ⟨x, y, z, ha, hb, hz, rfl⟩)
      (by rw [hσs, h0, mul_zero])).1
    intro c
    obtain ⟨v, -, hv, hv0, hvc⟩ := h1 (τ (z 0) * c)
    obtain ⟨h2, h3⟩ := decaysBetween_pushTangent hu hu0 D.isTame hz hx.toIsMonopole
      hy.toIsMonopole hv
    refine ⟨_, h2, h3.trans (funext fun t => by simp [hv0, pushTangent]), ?_⟩
    have h4 := sectionDeriv_liftTangent (w := z)
      (k := fun t => pushTangent (blowUp D.frame (z t)) (v t)) hσ.1 hc hc0
      (isSmoothField_slice h2.1 0)
    simp only [hσs] at h4
    rw [hd hs hc hc0 (isSmoothField_slice h2.1 0) h0] at h4
    refine mul_left_cancel₀ (hτ0 (z 0)) (h4.symm.trans (Eq.trans ?_ hvc))
    have h5 := isConfiguration_blowUp D.isLocalFrameOn hc hc0
    simp only [sectionDeriv, liftTangent_pushTangent D.isLocalFrameOn h5.1 h5.2.ne'
      (hv.1.2 0).1.2.continuous (hv.1.2 0).2]
  obtain ⟨f, g, hf, hg, h1, h2, h3⟩ := hD.exists_transverse_near P hs hsg hst
  have hfσ (c) (hc : D.IsOnTrajectory 2 c) :
      ‖τ c * f c - σ (blowUp D.frame c)‖ ≤ 3 / 4 * ‖σ (blowUp D.frame c)‖ := by
    obtain ⟨x, y, z, hx, hy, hz, hm, rfl⟩ := hc
    rw [hσs, ← mul_sub, norm_mul, norm_mul, hτ.norm_eq_one, one_mul, one_mul]
    exact (h3 x y z hx hy hz hm).1
  refine ⟨f, g, hf, hg, ⟨h2 _, fun a hx hy hz _ h0 => h1 _ _ _ hx hy hz h0 a⟩, hfσ,
    fun x y z hx hy hz hm => ?_⟩
  have hb (x) (hx : IsSmoothField x) : (blowUp D.frame x).blowDown = x := by
    by_cases h0 : x.2 = 0
    · exact Prod.ext rfl (by simp [BlownUp.blowDown, blowUp, h0])
    · exact blowDown_blowUp D.isLocalFrameOn hx h0
  have hc := isSmoothField_slice hz.smooth 0
  have hc0 := hz.spinor_ne_zero hu hu0 D.isTame hx.spinor_ne_zero 0
  obtain ⟨h4, h5⟩ := h3 x y z hx hy hz hm.le
  replace h4 := eq_zero_iff_of_norm_sub_le h4
  simp only [hσs, hb _ hc, mul_eq_zero, hτ0, false_or]
  refine ⟨h4.symm, fun h0 h hh hh0 => ?_⟩
  have hh' := isSmoothField_slice hh.1 0
  simp only [hb _ (isSmoothField_add_smul hc hh' _)]
  rw [hd hs hc hc0 hh' h0, hd (fun hz _ => hf.contDiff hz) hc hc0 hh' (h4.2 h0), h5 h0 h hh hh0]

/-- **The map `U` counts the zeros of an equivariant function.** -/
theorem IsRegular.exists_integralCut_eq {D : SliceDatum} (hD : D.IsRegular) {p : D.Slice}
    (d : D.OrientationData)
    (σ : {σ // IsGenericSection D.isLocalFrameOn D.field D.perturbation p σ})
    (P : PhaseAtlas D.frame) :
    ∃ τ f g, D.IsBasepointFactor p P.character τ ∧ D.IsEquivariantFunction P.character f ∧
      D.IsEquivariantFunction P.character g ∧ D.IsCutFunction f g 3 ∧
        (fun a b : D.CriticalClass => integralCut d σ a b) =
          D.cutNumber d fun c => τ c.blowDown * f c.blowDown := by
  obtain ⟨τ, hτ⟩ := exists_isBasepointFactor P p
  obtain ⟨f, g, hf, hg, h, -, hz⟩ := hD.exists_isCutFunction σ.2 hτ
  exact ⟨τ, f, g, hτ, hf, hg, h, funext₂ fun a b =>
    (if_neg fun h => a.notMem_stableClasses h.1).trans
      (hz.signedCount_eq hD σ.2.1 (hτ.isBasepointSection hf) d a b)⟩

end SliceDatum

end FurtherProofs.MonopoleKnot
