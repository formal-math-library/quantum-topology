/-
The map of the middle ball that puts the model of the core in.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.Spin
import Canon.Lemmas.Lasagna.GlTwo.Insert.RadialShrink
import Canon.Lemmas.Lasagna.GlTwo.Twist.Exists

/-!
# The map of the middle ball

The model of the core at a small scale agrees, where both are the inverse squeeze, with the spin
of the trivial twist over the radius of the middle ball.  Their union keeps the outer spheres; a
radial map then spreads the small ball that holds the core over a large one.

## Main results

* `Lasagna.GlTwo.exists_middleModel`: the map.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The twist that aims at the pole at scale `1` is trivial. -/
theorem Twist.gamma_const_zero_one {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (p : P)
    (x : S3) : (Twist.const (0 : R3) 1 one_pos : Twist P).gamma p x = x := by
  rw [Twist.gamma_apply]
  show simSphere 0 one_pos (Pole.sphereTurn (turnedPole 0) x) = x
  rw [turnedPole_zero, Pole.sphereTurn_pole, simSphere_zero_one x one_pos rfl]

/-- The trivial twist. -/
private abbrev still : Twist ℝ := Twist.const (0 : R3) 1 one_pos

private theorem toDiffeo_still_symm (p : ℝ) (ξ : S3) :
    (still.toDiffeo p 1).symm ξ = (squeeze 1).symm ξ := by
  have hg : ∀ x, still.gamma p x = x := Twist.gamma_const_zero_one p
  have e : still.toDiffeo p 1 ((squeeze 1).symm ξ) = ξ := by
    show squeeze 1 (still.gamma p ((squeeze 1).symm ξ)) = ξ
    rw [hg, Diffeomorph.apply_symm_apply]
  conv_lhs => rw [← e]
  exact Diffeomorph.symm_apply_apply _ _

private theorem radial_smul_of_pos {c : ℝ} (hc : 0 < c) {v : E4} (hv : v ≠ 0) :
    Manifold.SphereCone.radial Pole.pole (c • v) = Manifold.SphereCone.radial Pole.pole v := by
  conv_lhs => rw [← Manifold.SphereCone.norm_smul_radial Pole.pole hv, smul_smul]
  exact Manifold.SphereCone.radial_smul Pole.pole (mul_pos hc (norm_pos_iff.2 hv)) _

/-- Inside half the radius the trivially twisted spin is the inverse squeeze at any scale. -/
private theorem spin_still_eq {R b : ℝ} (hR : 0 < R) (hb : 0 < b) {v : E4} (hv : v ≠ 0)
    (h : 2 * ‖v‖ ≤ R) : spin still (fun _ => R) (0, v) =
      b • sphereWise (fun _ => (squeeze 1).symm) (b⁻¹ • v) := by
  conv_lhs => rw [← Manifold.SphereCone.norm_smul_radial Pole.pole hv]
  rw [spin_of_le (p := (0 : ℝ)) hR (norm_pos_iff.2 hv) h, toDiffeo_still_symm, sphereWise,
    radial_smul_of_pos (inv_pos.2 hb) hv, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hb.le),
    smul_smul, mul_inv_cancel_left₀ hb.ne']

/-- A map of the space given near the origin and off it. -/
private def patch (c : ℝ) (A B : E4 → E4) (v : E4) : E4 := if c ≤ ‖v‖ then B v else A v

private theorem patch_of_le {c d : ℝ} {A B : E4 → E4}
    (hAB : ∀ v, c ≤ ‖v‖ → ‖v‖ ≤ d → B v = A v) {v : E4} (h : ‖v‖ ≤ d) : patch c A B v = A v := by
  rw [patch]
  split_ifs with hv
  exacts [hAB v hv h, rfl]

private theorem contDiff_patch {c d : ℝ} (hc : 0 < c) (hcd : c < d) {A B : E4 → E4}
    (hA : ContDiff ℝ ∞ A) (hB : ∀ v : E4, v ≠ 0 → ContDiffAt ℝ ∞ B v)
    (hAB : ∀ v, c ≤ ‖v‖ → ‖v‖ ≤ d → B v = A v) : ContDiff ℝ ∞ (patch c A B) := by
  refine contDiff_iff_contDiffAt.2 fun v => ?_
  rcases lt_or_ge ‖v‖ d with h | h
  · refine hA.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with w hw
    exact patch_of_le hAB (show ‖w‖ < d from hw).le
  · have hv : c < ‖v‖ := hcd.trans_le h
    refine (hB v (norm_pos_iff.1 (hc.trans hv))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hv] with w hw
    exact if_pos (show c < ‖w‖ from hw).le

private theorem contDiffAt_spin_slice {T : Twist ℝ} {R : ℝ} (hR : 0 < R) {v : E4} (hv : v ≠ 0) :
    ContDiffAt ℝ ∞ (fun w => spin T (fun _ => R) (0, w)) v :=
  ((contDiffAt_spin (T := T) (ρ := fun _ => R) (p := 0) contDiff_const (fun _ => hR) hv).comp v
    (contDiffAt_const.prodMk contDiffAt_id) :)

private theorem contDiffAt_spin_slice_symm {T : Twist ℝ} {R : ℝ} (hR : 0 < R) {v : E4}
    (hv : v ≠ 0) :
    ContDiffAt ℝ ∞ (sphereWise fun r => (spinStage T (fun _ => R) 0 r).symm) v :=
  ((contDiffAt_sphereWise (G := fun p r => (spinStage T (fun _ : ℝ => R) p r).symm)
    (contMDiff_spinStage_symm contDiff_const fun _ => hR) (p := 0) hv).comp v
      (contDiffAt_const.prodMk contDiffAt_id) :)

/-- The core model at scale `b` inside, the trivially twisted spin outside. -/
private theorem exists_middleUnion {Ω Ωi : E4 → E4} (hΩ : ContDiff ℝ ∞ Ω)
    (hΩi : ContDiff ℝ ∞ Ωi) (hl : ∀ v, Ωi (Ω v) = v) (hr : ∀ v, Ω (Ωi v) = v)
    (hdet : ∀ v, 0 < (fderiv ℝ Ω v).det)
    (hfar : ∀ v, 4 ≤ ‖v‖ → Ω v = sphereWise (fun _ => (squeeze 1).symm) v)
    {b R : ℝ} (hb : 0 < b) (hbR : 16 * b ≤ R) :
    ∃ S Si : E4 → E4, ContDiff ℝ ∞ S ∧ ContDiff ℝ ∞ Si ∧ (∀ y, Si (S y) = y) ∧
      (∀ y, S (Si y) = y) ∧ (∀ y, 0 < (fderiv ℝ S y).det) ∧
      (∀ v, 4 * b ≤ ‖v‖ → S v = spin still (fun _ => R) (0, v)) ∧
      (∀ v, 2 * ‖v‖ ≤ R → S v = b • Ω (b⁻¹ • v)) ∧
      ∀ v, ‖v‖ < 4 * b → ‖S v‖ < 4 * b := by
  have hR : 0 < R := by linarith
  set A : E4 → E4 := fun v => b • Ω (b⁻¹ • v)
  set A' : E4 → E4 := fun v => b • Ωi (b⁻¹ • v)
  set B : E4 → E4 := fun v => spin still (fun _ => R) (0, v)
  set B' : E4 → E4 := sphereWise fun r => (spinStage still (fun _ => R) 0 r).symm
  have hBB : ∀ v, B' (B v) = v := sphereWise_symm_apply _
  have hBB' : ∀ v, B (B' v) = v := sphereWise_apply_symm _
  have hn : ∀ v : E4, ‖b⁻¹ • v‖ = ‖v‖ / b := fun v => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hb.le), inv_mul_eq_div]
  have hAA : ∀ v, A' (A v) = v := fun v => by
    simp only [A, A', inv_smul_smul₀ hb.ne', hl, smul_inv_smul₀ hb.ne']
  have hAA' : ∀ v, A (A' v) = v := fun v => by
    simp only [A, A', inv_smul_smul₀ hb.ne', hr, smul_inv_smul₀ hb.ne']
  have hAB : ∀ v, 4 * b ≤ ‖v‖ → ‖v‖ ≤ R / 2 → B v = A v := fun v h h' => by
    simp only [A, B]
    rw [hfar _ (by rw [hn, le_div_iff₀ hb]; linarith),
      spin_still_eq hR hb (norm_pos_iff.1 (by linarith)) (by linarith)]
  have hAB' : ∀ y, 4 * b ≤ ‖y‖ → ‖y‖ ≤ R / 2 → B' y = A' y := fun y h h' => by
    have e : ‖B' y‖ = ‖y‖ := norm_sphereWise _ _
    have h1 := congrArg A' (hAB _ (e.symm ▸ h) (e.symm ▸ h'))
    rwa [hBB', hAA, eq_comm] at h1
  have hsmall : ∀ w, ‖w‖ < 4 → ‖Ω w‖ < 4 := fun w hw => by
    by_contra h
    set u := sphereWise (fun _ => squeeze 1) (Ω w)
    have hu : ‖u‖ = ‖Ω w‖ := norm_sphereWise _ _
    have e : Ω u = Ω w := by rw [hfar u (by linarith), sphereWise_symm_apply]
    have : u = w := by rw [← hl u, e, hl]
    rw [this] at hu
    linarith
  have hsmall' : ∀ w, ‖w‖ < 4 → ‖Ωi w‖ < 4 := fun w hw => by
    by_contra h
    have e := norm_sphereWise (fun _ => (squeeze 1).symm) (Ωi w)
    rw [← hfar _ (not_lt.1 h), hr] at e
    linarith
  have hA4 : ∀ v, ‖v‖ < 4 * b → ‖A v‖ < 4 * b := fun v hv => by
    have h := hsmall (b⁻¹ • v) (by rw [hn, div_lt_iff₀ hb]; linarith)
    rw [norm_smul, Real.norm_of_nonneg hb.le]
    nlinarith
  have hA4' : ∀ v, ‖v‖ < 4 * b → ‖A' v‖ < 4 * b := fun v hv => by
    have h := hsmall' (b⁻¹ • v) (by rw [hn, div_lt_iff₀ hb]; linarith)
    rw [norm_smul, Real.norm_of_nonneg hb.le]
    nlinarith
  set S : E4 → E4 := patch (4 * b) A B
  set Si : E4 → E4 := patch (4 * b) A' B'
  have hS : ContDiff ℝ ∞ S := contDiff_patch (by linarith) (show 4 * b < R / 2 by linarith)
    ((hΩ.comp (contDiff_const_smul b⁻¹)).const_smul b) (fun v hv => contDiffAt_spin_slice hR hv)
    hAB
  have hSi : ContDiff ℝ ∞ Si := contDiff_patch (by linarith) (show 4 * b < R / 2 by linarith)
    ((hΩi.comp (contDiff_const_smul b⁻¹)).const_smul b)
    (fun v hv => contDiffAt_spin_slice_symm hR hv) hAB'
  have hout : ∀ v, 4 * b ≤ ‖v‖ → S v = B v := fun v hv => if_pos hv
  have hin : ∀ v, ¬4 * b ≤ ‖v‖ → S v = A v := fun v hv => if_neg hv
  have hli : ∀ v, Si (S v) = v := fun v => by
    by_cases h : 4 * b ≤ ‖v‖
    · rw [hout v h]
      exact (if_pos ((norm_spin still (fun _ => R) (0, v)).symm ▸ h)).trans (hBB v)
    · rw [hin v h]
      exact (if_neg (hA4 v (not_le.1 h)).not_ge).trans (hAA v)
  have hri : ∀ v, S (Si v) = v := fun v => by
    by_cases h : 4 * b ≤ ‖v‖
    · rw [show Si v = B' v from if_pos h, hout _ ((norm_sphereWise _ v).symm ▸ h), hBB']
    · rw [show Si v = A' v from if_neg h, hin _ (hA4' v (not_le.1 h)).not_ge, hAA']
  have hpos : ∀ v, 0 < (fderiv ℝ S v).det := fun v => by
    have hne : ∀ w, (fderiv ℝ S w).det ≠ 0 := fun w h => by
      have e := congrArg ContinuousLinearMap.det ((fderiv_comp w
        (hSi.differentiable (by simp) _) (hS.differentiable (by simp) w)).symm.trans (by
          rw [show Si ∘ S = id from funext hli, fderiv_id]))
      simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
        LinearMap.det_comp, ContinuousLinearMap.coe_id, LinearMap.det_id] at e h
      rw [h, mul_zero] at e
      exact zero_ne_one e
    have hc : Continuous fun w => (fderiv ℝ S w).det :=
      ContinuousLinearMap.continuous_det.comp (hS.continuous_fderiv (by simp))
    have h0 : 0 < (fderiv ℝ S 0).det := by
      have e : S =ᶠ[𝓝 0] A := by
        filter_upwards [ball_mem_nhds (0 : E4) (show 0 < 4 * b by linarith)] with y hy
        exact hin y (mem_ball_zero_iff.1 hy).not_ge
      have hd : HasFDerivAt A (b • (fderiv ℝ Ω 0).comp (b⁻¹ • ContinuousLinearMap.id ℝ E4))
          0 := by
        have h1 : HasFDerivAt Ω (fderiv ℝ Ω 0) (b⁻¹ • (0 : E4)) := by
          rw [smul_zero]
          exact (hΩ.differentiable (by simp) 0).hasFDerivAt
        exact (h1.comp 0 ((hasFDerivAt_id (0 : E4)).const_smul b⁻¹)).const_smul b
      rw [e.fderiv_eq, hd.fderiv, ContinuousLinearMap.det]
      simp only [ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.toLinearMap_comp,
        LinearMap.det_smul, LinearMap.det_comp, ContinuousLinearMap.coe_id, LinearMap.det_id]
      have := hdet 0
      rw [ContinuousLinearMap.det] at this
      positivity
    by_contra hle
    obtain ⟨w, hw⟩ := intermediate_value_univ₂ (a := v) (b := 0) hc continuous_const
      (not_lt.1 hle) h0.le
    exact hne w hw
  exact ⟨S, Si, hS, hSi, hli, hri, hpos, hout, fun v hv => patch_of_le hAB (by linarith),
    fun v hv => (hin v hv.not_ge).symm ▸ hA4 v hv⟩

/-- A diffeomorphism of four-space, the identity off the ball of radius `q`, that is the core
model `Ω` at scale `b` spread over radius `p` near the origin and the trivially twisted spin, with
radii moved to `p` at least, further out. -/
theorem exists_middleModel {Ω Ωi : E4 → E4} (hΩ : ContDiff ℝ ∞ Ω) (hΩi : ContDiff ℝ ∞ Ωi)
    (hl : ∀ v, Ωi (Ω v) = v) (hr : ∀ v, Ω (Ωi v) = v) (hdet : ∀ v, 0 < (fderiv ℝ Ω v).det)
    (hfar : ∀ v, 4 ≤ ‖v‖ → Ω v = sphereWise (fun _ => (squeeze 1).symm) v)
    {ρ b R p q : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hb : 0 < b) (hbR : 16 * b ≤ R) (hRp : R ≤ p)
    (hpq : p < q) :
    ∃ J Ji : E4 → E4, ContDiff ℝ ∞ J ∧ ContDiff ℝ ∞ Ji ∧ (∀ y, Ji (J y) = y) ∧
      (∀ y, J (Ji y) = y) ∧ (∀ y, 0 < (fderiv ℝ J y).det) ∧ (∀ y, q ≤ ‖y‖ → J y = y) ∧
      (∀ v, 4 * b ≤ ‖v‖ → ∃ r, p ≤ r ∧ (‖v‖ ≤ q → r ≤ q) ∧ (q ≤ ‖v‖ → r = ‖v‖) ∧
        J v = r • (‖v‖⁻¹ • spin (Twist.const (0 : R3) 1 one_pos : Twist ℝ) (fun _ => R) (0, v))) ∧
      ∀ v, 2 * ‖v‖ ≤ R →
        (‖Ω (b⁻¹ • v)‖ ≤ ρ → J v = (p / ρ) • Ω (b⁻¹ • v)) ∧
        (ρ ≤ ‖Ω (b⁻¹ • v)‖ → ∃ r, p ≤ r ∧ r ≤ q ∧
          J v = r • (‖Ω (b⁻¹ • v)‖⁻¹ • Ω (b⁻¹ • v))) := by
  have hp : 0 < p := by linarith
  obtain ⟨S, Si, hS, hSi, hSl, hSr, hSdet, hout, hin, hball⟩ :=
    exists_middleUnion hΩ hΩi hl hr hdet hfar hb hbR
  have hε : 0 < b * ρ / p := by positivity
  have hε1 : b * ρ / p ≤ 1 := (div_le_one hp).2 (by nlinarith)
  obtain ⟨k, φ, hφ, hφk, hk, hkp, hkq, hmono⟩ := exists_radialShrink hε hε1 hp hpq
  set μ : E4 → E4 := invFun (φ 1)
  have hμl : ∀ y, μ (φ 1 y) = y := leftInverse_invFun (hφ.bijective 1).1
  have hμr : ∀ y, φ 1 (μ y) = y := rightInverse_invFun (hφ.bijective 1).2
  have hμd : ContDiff ℝ ∞ μ := hφ.inverse.contDiff_apply 1
  -- the image of a point is on its ray
  have hray : ∀ y : E4, y ≠ 0 → μ y = ‖μ y‖ • (‖y‖⁻¹ • y) ∧ ‖μ y‖ * k ‖μ y‖ = ‖y‖ := fun y hy => by
    have e : k ‖μ y‖ • μ y = y := (hφk _).symm.trans (hμr y)
    have en : ‖μ y‖ * k ‖μ y‖ = ‖y‖ := by
      conv_rhs => rw [← e, norm_smul, Real.norm_of_nonneg (hk _).le]
      ring
    refine ⟨?_, en⟩
    conv_rhs => arg 2; arg 2; rw [← e]
    have hny : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
    rw [smul_smul, smul_smul, show ‖μ y‖ * ‖y‖⁻¹ * k ‖μ y‖ = 1 by
      rw [mul_right_comm, en, mul_inv_cancel₀ hny], one_smul]
  have hfarout : ∀ y : E4, b * ρ ≤ ‖y‖ → ∃ r, p ≤ r ∧ (‖y‖ ≤ q → r ≤ q) ∧
      (q ≤ ‖y‖ → r = ‖y‖) ∧ μ y = r • (‖y‖⁻¹ • y) := fun y hy => by
    obtain ⟨h1, h2⟩ := hray y (norm_pos_iff.1 ((mul_pos hb hρ).trans_le hy))
    refine ⟨_, ?_, fun h => ?_, fun h => ?_, h1⟩
    · by_contra hlt
      rw [hkp _ (not_le.1 hlt).le] at h2
      have : ‖μ y‖ * (b * ρ / p) < p * (b * ρ / p) :=
        mul_lt_mul_of_pos_right (not_le.1 hlt) hε
      rw [mul_div_cancel₀ _ hp.ne'] at this
      linarith
    · by_contra hgt
      rw [hkq _ (not_le.1 hgt).le, mul_one] at h2
      linarith
    · rcases le_or_gt q ‖μ y‖ with hq | hq
      · rwa [hkq _ hq, mul_one] at h2
      · have : ‖μ y‖ * k ‖μ y‖ < q * k q :=
          hmono (mem_Ici.2 (norm_nonneg _)) (mem_Ici.2 (hp.trans hpq).le) hq
        rw [hkq q le_rfl, mul_one] at this
        linarith
  refine ⟨fun v => μ (S v), fun v => Si (φ 1 v), hμd.comp hS, hSi.comp (hφ.contDiff_apply 1),
    fun v => by simp only [hμr, hSl], fun v => by simp only [hSr, hμl], fun v => ?_,
    fun v hv => ?_, fun v hv => ?_, fun v hv => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [show (fun v => μ (S v)) = μ ∘ S from rfl, fderiv_comp v (hμd.differentiable (by simp) _)
      (hS.differentiable (by simp) v)]
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    exact mul_pos (hφ.inverse.det_pos 1 _) (hSdet v)
  · show μ (S v) = v
    rw [hout v (by linarith), spin_of_ge (p := (0 : ℝ)) (by linarith) (by linarith)]
    conv_lhs => rw [← one_smul ℝ v, ← hkq ‖v‖ hv, ← hφk]
    exact hμl v
  · obtain ⟨r, h1, h2, h3, h4⟩ := hfarout (S v) (by
      rw [hout v hv, norm_spin]
      nlinarith)
    rw [hout v hv, norm_spin] at h2 h3 h4
    exact ⟨r, h1, h2, h3, by show μ (S v) = _; rw [hout v hv]; exact h4⟩
  · set W := Ω (b⁻¹ • v)
    show μ (S v) = (p / ρ) • W
    have hw : ‖(p / ρ) • W‖ ≤ p := by
      rw [norm_smul, Real.norm_of_nonneg (div_pos hp hρ).le, div_mul_eq_mul_div, div_le_iff₀ hρ]
      exact mul_le_mul_of_nonneg_left h hp.le
    have e : S v = φ 1 ((p / ρ) • W) := by
      rw [hin v hv, hφk, hkp _ hw, smul_smul]
      congr 1
      field_simp
    rw [e, hμl]
  · set W := Ω (b⁻¹ • v)
    have hn : ‖S v‖ = b * ‖W‖ := by rw [hin v hv, norm_smul, Real.norm_of_nonneg hb.le]
    obtain ⟨r, h1, h2, -, h4⟩ := hfarout (S v) (hn ▸ mul_le_mul_of_nonneg_left h hb.le)
    refine ⟨r, h1, h2 ?_, h4.trans ?_⟩
    · rcases lt_or_ge ‖v‖ (4 * b) with hvb | hvb
      · linarith [hball v hvb]
      · rw [hout v hvb, norm_spin]
        linarith
    · rw [hn, hin v hv, smul_smul (b * ‖W‖)⁻¹, mul_inv, mul_comm b⁻¹, mul_assoc,
        inv_mul_cancel₀ hb.ne', mul_one]

end Lasagna.GlTwo

end
