/-
The integral over a rim of a one-form near one with a positive differential.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.Circle
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.OrbitIntegral

/-!
# One-forms on the rims

If the differential of a one-form is positive on the discs across a flow, every form near it has a
positive integral over the rims, for all thin boxes about the discs.

## Main results

* `FurtherProofs.TautFoliation.exists_forall_integral_onRim_pos`.
-/

noncomputable section

open Set Filter Topology Complex
open Canon Canon.MorseDynamics
open FurtherProofs.TautFoliation.RimField
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {M : Canon.ClosedOrientedManifold 3} {N : ℕ}

/-- The rims are circles in the planes of the discs. -/
theorem point_rim (B : FlowBoxes M.carrier N) (i : Fin N) (z : ℂ) :
    B.point i (z, 0) = B.planePoint i ((B.radius⁻¹ : ℝ) * z) := by
  refine congrArg (B.chart i).symm ?_
  ext k
  fin_cases k <;> simp [ofModel]

/-- In a chart the rims are circles. -/
theorem differential_chart_rim (B : FlowBoxes M.carrier N) (i : Fin N) (θ : ℝ) :
    differential (𝓡 3) (𝓡 3) (B.chart i) (B.point i (exp (θ * I), 0))
      (differential 𝓘(ℝ, ℝ) (𝓡 3) (fun a : ℝ => B.point i (exp (a * I), 0)) θ 1) =
        ofModel B.radius B.halfHeight (exp (θ * I) * I, 0) := by
  set g : ℝ → Space := fun a => ofModel B.radius B.halfHeight (exp (a * I), 0)
  have hg : ∀ a : ℝ, HasDerivAt g (ofModel B.radius B.halfHeight (exp (a * I) * I, 0)) a := fun a =>
    (ofModel B.radius B.halfHeight).hasFDerivAt.comp_hasDerivAt a
      (((((hasDerivAt_id a).ofReal_comp).mul_const I).cexp.prodMk (hasDerivAt_const a (0 : ℝ))
        ).congr_deriv (by simp))
  have hmem : ∀ a, g a ∈ (B.chart i).target := fun a =>
    B.subset_target i ⟨_, B.mem_box_rim (Complex.norm_exp_ofReal_mul_I a), rfl⟩
  have h1 := differential_comp (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) (K := 𝓡 3) (g := B.chart i)
    (f := fun a : ℝ => B.point i (exp (a * I), 0)) (x := θ)
    (((contMDiffOn_of_mem_maximalAtlas (B.chart_mem i)).contMDiffAt
      ((B.chart i).open_source.mem_nhds ((B.chart i).map_target (hmem θ)))).mdifferentiableAt
        (by simp))
    ((((contMDiffOn_symm_of_mem_maximalAtlas (B.chart_mem i)).contMDiffAt
      ((B.chart i).open_target.mem_nhds (hmem θ))).mdifferentiableAt (by simp)).comp θ
        (hg θ).differentiableAt.mdifferentiableAt)
  have h2 : (B.chart i) ∘ (fun a : ℝ => B.point i (exp (a * I), 0)) = g :=
    funext fun a => (B.chart i).right_inv (hmem a)
  rw [h2] at h1
  have h3 := DFunLike.congr_fun h1 (1 : ℝ)
  rw [ContinuousLinearMap.comp_apply] at h3
  rw [← h3, differential, mfderiv_eq_fderiv]
  exact (hg θ).hasFDerivAt.fderiv ▸ by simp

/-- The size of a one-form on the rims. -/
theorem abs_onRim_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {e : M.carrier → E}
    {B : FlowBoxes M.carrier N} {K L r : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (hr : 0 ≤ r)
    (hB : ∀ i, ∀ x ∈ (B.chart i).source, ∀ v : Space, ‖differential (𝓡 3) 𝓘(ℝ, E) e x v‖ ≤
      L * (r * ‖differential (𝓡 3) (𝓡 3) (B.chart i) x v‖ +
        |differential (𝓡 3) (𝓡 3) (B.chart i) x v 2|))
    {l : (x : M.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hl : ∀ x (v : Space), |l x ![v]| ≤ K * ‖differential (𝓡 3) 𝓘(ℝ, E) e x v‖)
    (i : Fin N) (θ : ℝ) : |onRim B l i θ| ≤ K * (L * r) := by
  have hmem : B.point i (exp (θ * I), 0) ∈ (B.chart i).source := (B.chart i).map_target
    (B.subset_target i ⟨_, B.mem_box_rim (Complex.norm_exp_ofReal_mul_I θ), rfl⟩)
  refine (hl _ _).trans (mul_le_mul_of_nonneg_left ((hB i _ hmem _).trans
    (mul_le_mul_of_nonneg_left ?_ hL)) hK)
  rw [differential_chart_rim]
  have h1 : ‖ofModel B.radius B.halfHeight (exp (θ * I) * I, 0)‖ ≤ 1 := by
    have h3 : (exp (θ * I) * I).re ^ 2 + (exp (θ * I) * I).im ^ 2 = 1 := by
      have h4 : normSq (exp (θ * I) * I) = 1 := by
        rw [normSq_eq_norm_sq, norm_mul, Complex.norm_exp_ofReal_mul_I, norm_I]
        norm_num
      rw [← h4, normSq_apply]
      ring
    have h5 : B.radius⁻¹ ^ 2 ≤ 1 :=
      pow_le_one₀ (inv_nonneg.2 B.radius_pos.le) (inv_le_one_of_one_le₀ B.isThreshold.one_lt.le)
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff, Fin.sum_univ_three, one_pow]
    refine ⟨zero_le_one, ?_⟩
    simp only [ofModel, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      Real.norm_eq_abs, sq_abs]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero]
    nlinarith [h3, h5]
  have h2 : ofModel B.radius B.halfHeight (exp (θ * I) * I, 0) 2 = 0 := by
    simp [ofModel]
  rw [h2, abs_zero, add_zero]
  exact mul_le_of_le_one_right hr h1

/-- Polar coordinates in the plane of a disc, the radius being twice the sine of the first. -/
private def polar (D : FlowDiscs M.carrier N) (i : Fin N) (p : ℝ × ℝ) : M.carrier :=
  D.planePoint i ((2 * Real.sin p.1 : ℝ) * exp (p.2 * I))

private theorem contMDiff_polar (D : FlowDiscs M.carrier N) (i : Fin N) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (polar D i) := fun p => by
  refine (D.contMDiffAt_planePoint i ?_).comp p (ContDiff.contMDiff ?_).contMDiffAt
  · have h := abs_le.2 ⟨Real.neg_one_le_sin p.1, Real.sin_le_one p.1⟩
    rw [norm_mul, norm_exp_ofReal_mul_I, norm_real, Real.norm_eq_abs, abs_mul, abs_two]
    linarith
  · exact (ofRealCLM.contDiff.comp (contDiff_const.mul (Real.contDiff_sin.comp contDiff_fst))).mul
      ((ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).cexp

private theorem mfderiv_polar (D : FlowDiscs M.carrier N) (i : Fin N) (b θ : ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (polar D i) (b, θ) ((0, 1) : ℝ × ℝ) =
      differential 𝓘(ℝ, ℝ) (𝓡 3) (fun a : ℝ => polar D i (b, a)) θ 1 := by
  have h2 := (hasDerivAt_const θ b).prodMk (hasDerivAt_id θ)
  have h3 := mfderiv_comp θ ((contMDiff_polar D i).mdifferentiableAt (x := (b, θ)) (by simp))
    h2.differentiableAt.mdifferentiableAt
  refine ((DFunLike.congr_fun h3 (1 : ℝ)).trans (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3)
    (polar D i) (b, θ)) ?_)).symm
  rw [mfderiv_eq_fderiv]
  exact (DFunLike.congr_fun h2.hasFDerivAt.fderiv (1 : ℝ)).trans (one_smul ℝ _)

private theorem onRim_eq (B : FlowBoxes M.carrier N) (i : Fin N)
    (l : (x : M.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) {b : ℝ}
    (hb : 2 * Real.sin b = B.radius⁻¹) (θ : ℝ) : onRim B l i θ =
      l (polar B.toFlowDiscs i (b, θ)) ![mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (polar B.toFlowDiscs i) (b, θ)
        ((0, 1) : ℝ × ℝ)] := by
  have h1 : (fun a : ℝ => B.point i (exp (a * I), 0)) = fun a => polar B.toFlowDiscs i (b, a) :=
    funext fun a => by rw [point_rim, polar, hb]
  let G : M.carrier → Space → ℝ := fun x v => l x ![v]
  refine congrArg₂ G (congrFun h1 θ) ?_
  rw [h1]
  exact (mfderiv_polar _ i b θ).symm

/-- **Positive integrals over the rims.** -/
theorem exists_forall_integral_onRim_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e : M.carrier → E} (D : FlowDiscs M.carrier N) {L r : ℝ} (hL : 0 ≤ L) (hr : 0 ≤ r)
    (hD : ∀ i, ∀ x ∈ (D.chart i).source, ∀ v : Space, ‖differential (𝓡 3) 𝓘(ℝ, E) e x v‖ ≤
      L * (r * ‖differential (𝓡 3) (𝓡 3) (D.chart i) x v‖ +
        |differential (𝓡 3) (𝓡 3) (D.chart i) x v 2|))
    {l : (x : M.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hl : Manifold.IsSmoothForm (𝓡 3) l)
    (hpos : ∀ i, ∀ x ∈ (D.chart i).source, ∀ v w : Space,
      differential (𝓡 3) (𝓡 3) (D.chart i) x v = EuclideanSpace.single 0 1 →
      differential (𝓡 3) (𝓡 3) (D.chart i) x w = EuclideanSpace.single 1 1 →
      0 < Manifold.extDeriv (𝓡 3) l x ![v, w]) :
    ∃ ε > 0, ∀ l₀ : (x : M.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ,
      Manifold.IsSmoothForm (𝓡 3) l₀ →
      (∀ x (v : Space), |l₀ x ![v] - l x ![v]| ≤ ε * ‖differential (𝓡 3) 𝓘(ℝ, E) e x v‖) →
      ∀ B : FlowBoxes M.carrier N, B.toFlowDiscs = D →
        ∀ i, 0 < ∫ θ in 0..2 * Real.pi, onRim B l₀ i θ := by
  have hc := fun i (l : (x : M.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (hl : Manifold.IsSmoothForm (𝓡 3) l) =>
      Manifold3.PageStokes.continuous_apply_mfderiv hl (contMDiff_polar D i) (0, 1)
  -- the radii that occur
  set K : Set ℝ := Icc (Real.arcsin (1 / 4)) (Real.arcsin (1 / 2))
  have hsin : ∀ b ∈ K, 1 / 4 ≤ Real.sin b ∧ Real.sin b ≤ 1 / 2 := fun b hb => by
    have h1 : b ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨(Real.neg_pi_div_two_le_arcsin _).trans hb.1, hb.2.trans (Real.arcsin_le_pi_div_two _)⟩
    exact ⟨(Real.arcsin_le_iff_le_sin ⟨by norm_num, by norm_num⟩ h1).1 hb.1,
      (Real.le_arcsin_iff_sin_le h1 ⟨by norm_num, by norm_num⟩).1 hb.2⟩
  obtain ⟨m, hm, hmin⟩ : ∃ m > 0, ∀ i, ∀ b ∈ K, m ≤ ∫ θ in 0..2 * Real.pi, l (polar D i (b, θ))
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (polar D i) (b, θ) ((0, 1) : ℝ × ℝ)] := by
    choose m hm hmin using fun i => isCompact_Icc.exists_forall_le' (s := K) (a := 0)
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun b θ =>
        l (polar D i (b, θ)) ![mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (polar D i) (b, θ) ((0, 1) : ℝ × ℝ)])
          (hc i l hl) 0 (2 * Real.pi)).continuousOn fun b hb => by
        have h1 := integral_circle_pos D hl hpos i (ρ := 2 * Real.sin b)
          ⟨by linarith [(hsin b hb).1], by linarith [(hsin b hb).2]⟩
        simp only [mfderiv_polar]
        exact h1
    obtain ⟨m₀, h1, h2⟩ := (((eventually_all.2 fun i => eventually_le_nhds (hm i)).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact ⟨m₀, h2, fun i b hb => (h1 i).trans (hmin i b hb)⟩
  refine ⟨m / (2 * Real.pi * (L * r) + 1), by positivity, fun l₀ hl₀ hnear B hBD i => ?_⟩
  subst hBD
  have hr2 : B.radius < 2 := by
    have h1 := B.isThreshold.sq_lt
    nlinarith [B.thickness_le_one, B.radius_pos]
  have hr1 := B.isThreshold.one_lt
  have h1 : B.radius⁻¹ / 2 ∈ Icc (1 / 4 : ℝ) (1 / 2) := by
    have h2 : 1 / 2 < B.radius⁻¹ := by
      rw [one_div]
      exact inv_strictAnti₀ B.radius_pos hr2
    have h3 : B.radius⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr1
    constructor <;> linarith
  have hb : 2 * Real.sin (Real.arcsin (B.radius⁻¹ / 2)) = B.radius⁻¹ := by
    rw [Real.sin_arcsin (by linarith [h1.1]) (by linarith [h1.2])]
    ring
  have hint : ∀ l : (x : M.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ,
      Manifold.IsSmoothForm (𝓡 3) l → Continuous (onRim B l i) := fun l hl => by
    rw [show onRim B l i = _ from funext fun θ => onRim_eq B i l hb θ]
    exact (hc i l hl).comp (Continuous.prodMk_right _)
  have hm1 := hmin i _ ⟨Real.monotone_arcsin h1.1, Real.monotone_arcsin h1.2⟩
  simp only [← onRim_eq B i l hb] at hm1
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi)
    (f := fun θ => onRim B l₀ i θ - onRim B l i θ)
    (C := m / (2 * Real.pi * (L * r) + 1) * (L * r)) fun θ _ =>
      abs_onRim_le (l := fun x => l₀ x - l x) (by positivity) hL hr hD hnear i θ
  rw [intervalIntegral.integral_sub ((hint l₀ hl₀).intervalIntegrable _ _)
    ((hint l hl).intervalIntegrable _ _), sub_zero, abs_of_pos Real.two_pi_pos] at h2
  have h3 : m / (2 * Real.pi * (L * r) + 1) * (L * r) * (2 * Real.pi) < m := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have h4 := (abs_le.1 h2).1
  linarith

end FurtherProofs.TautFoliation

end
