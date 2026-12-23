/-
The integral of a one-form over a circle in a disc across a flow.
-/
import Canon.Lemmas.Manifold3.PageStokes
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Proofs.Radii

/-!
# Circles in discs across a flow

If the differential of a one-form is positive on the disc, so is the integral of the form over every
circle about the centre.

## Main results

* `FurtherProofs.TautFoliation.integral_circle_pos`.
-/

noncomputable section

open Set Filter Topology Complex
open Canon Canon.MorseDynamics
open FurtherProofs.TautFoliation.RimField
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The horizontal plane in three-space. -/
private def plane : ℂ →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => !₂[z.re, z.im, 0]
      map_add' := fun y z => by ext l; fin_cases l <;> simp
      map_smul' := fun a z => by ext l; fin_cases l <;> simp }

/-- An alternating two-form on the image of the plane. -/
theorem apply_pair (g : Space [⋀^Fin 2]→L[ℝ] ℝ) (A : ℂ →L[ℝ] Space) (u v : ℂ) :
    g ![A u, A v] = (u.re * v.im - u.im * v.re) * g ![A 1, A I] := by
  have h (u v : ℂ) : (g.compContinuousLinearMap A).toAlternatingMap ![u, v] = g ![A u, A v] :=
    congrArg g (funext fun j => by fin_cases j <;> rfl)
  have h1 := DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det basisOneI
    (g.compContinuousLinearMap A).toAlternatingMap) ![u, v]
  rw [AlternatingMap.smul_apply, coe_basisOneI, h, h, Module.Basis.det_apply,
    Matrix.det_fin_two] at h1
  simp [Module.Basis.toMatrix_apply] at h1
  linear_combination h1

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M] {N : ℕ}
  (D : FlowDiscs M N)

theorem RimField.FlowDiscs.contMDiffAt_planePoint (i : Fin N) {z : ℂ} (hz : ‖z‖ ≤ 2) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ (D.planePoint i) z :=
  ((contMDiffOn_symm_of_mem_maximalAtlas (D.chart_mem i)).contMDiffAt
    ((D.chart i).open_target.mem_nhds (D.mem_target_of_norm_le hz))).comp z
      plane.contDiff.contMDiff.contMDiffAt

theorem RimField.FlowDiscs.differential_chart_mfderiv_planePoint (i : Fin N) {z : ℂ} (hz : ‖z‖ ≤ 2)
    (v : ℂ) : differential (𝓡 3) (𝓡 3) (D.chart i) (D.planePoint i z)
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (D.planePoint i) z v) = !₂[v.re, v.im, 0] := by
  have h1 : D.chart i ∘ D.planePoint i =ᶠ[𝓝 z] plane := by
    filter_upwards [plane.continuous.continuousAt.eventually
      ((D.chart i).open_target.mem_nhds (D.mem_target_of_norm_le hz))] with w hw
    exact (D.chart i).right_inv hw
  have h2 := mfderiv_comp z ((contMDiffAt_of_mem_maximalAtlas (D.chart_mem i)
    (D.planePoint_mem_source hz)).mdifferentiableAt (by simp))
    ((D.contMDiffAt_planePoint i hz).mdifferentiableAt (by simp))
  rw [h1.mfderiv_eq, mfderiv_eq_fderiv, plane.fderiv] at h2
  exact (DFunLike.congr_fun h2 v).symm

/-- If the differential of a one-form is positive on a disc across a flow, so is the integral of the
form over every circle about the centre. -/
theorem integral_circle_pos
    {l : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hl : Manifold.IsSmoothForm (𝓡 3) l)
    (hpos : ∀ i, ∀ x ∈ (D.chart i).source, ∀ v w : Space,
      differential (𝓡 3) (𝓡 3) (D.chart i) x v = EuclideanSpace.single 0 1 →
      differential (𝓡 3) (𝓡 3) (D.chart i) x w = EuclideanSpace.single 1 1 →
      0 < Manifold.extDeriv (𝓡 3) l x ![v, w]) (i : Fin N) {ρ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) (3 / 2)) :
    0 < ∫ θ in 0..2 * Real.pi, l (D.planePoint i (ρ * exp (θ * I)))
      ![differential 𝓘(ℝ, ℝ) (𝓡 3) (fun a : ℝ => D.planePoint i (ρ * exp (a * I))) θ 1] := by
  set b := Real.arcsin (ρ / 2) with hb
  have hsin : Real.sin b = ρ / 2 := Real.sin_arcsin (by linarith [hρ.1]) (by linarith [hρ.2])
  have hb0 : 0 < b := Real.arcsin_pos.2 (half_pos hρ.1)
  have hb1 : b ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  -- polar coordinates in the disc of radius two
  let c : ℝ × ℝ → ℂ := fun p => 2 * Real.sin p.1 * exp (p.2 * I)
  have hc (p : ℝ × ℝ) : ‖c p‖ ≤ 2 := by
    have h := abs_le.2 ⟨Real.neg_one_le_sin p.1, Real.sin_le_one p.1⟩
    simp only [c, norm_mul, norm_exp_ofReal_mul_I, norm_real, norm_ofNat, Real.norm_eq_abs]
    linarith
  have hcs : ContDiff ℝ ∞ c := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (Real.sin p.1 : ℂ) :=
      ofRealCLM.contDiff.comp (Real.contDiff_sin.comp contDiff_fst)
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.2 : ℂ) := ofRealCLM.contDiff.comp contDiff_snd
    exact (contDiff_const.mul h1).mul (h2.mul contDiff_const).cexp
  have hc1 (p : ℝ × ℝ) : fderiv ℝ c p (1, 0) = 2 * Real.cos p.1 * exp (p.2 * I) :=
    ((hcs.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).unique
        (((Real.hasDerivAt_sin p.1).ofReal_comp.const_mul 2).mul_const (exp (p.2 * I)))
  have hc2 (p : ℝ × ℝ) : fderiv ℝ c p (0, 1) = 2 * Real.sin p.1 * (exp (p.2 * I) * I) := by
    refine ((hcs.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).unique ?_
    change HasDerivAt (fun t : ℝ => 2 * (Real.sin p.1 : ℂ) * exp (t * I)) _ _
    simpa using (((hasDerivAt_id p.2).ofReal_comp.mul_const I).cexp.const_mul
      (2 * (Real.sin p.1 : ℂ)))
  have hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ fun p => D.planePoint i (c p) := fun p =>
    (D.contMDiffAt_planePoint i (hc p)).comp p hcs.contMDiff.contMDiffAt
  have hΦd (p v : ℝ × ℝ) : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (fun p => D.planePoint i (c p)) p v =
      mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (D.planePoint i) (c p) (fderiv ℝ c p v) := by
    have h := mfderiv_comp p ((D.contMDiffAt_planePoint i (hc p)).mdifferentiableAt (by simp))
      (hcs.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h
    exact DFunLike.congr_fun h v
  have key := Manifold3.PageStokes.integral_edge_lt hl hΦ hb0 Real.two_pi_pos (fun p => ?_)
    fun p hp => ?_
  · let G : M → Space → ℝ := fun x v => l x ![v]
    have h0 (t : ℝ) : G (D.planePoint i (c (0, t)))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (fun p => D.planePoint i (c p)) (0, t) (0, 1)) = 0 := by
      refine (l _).map_coord_zero 0 ((hΦd _ _).trans ?_)
      rw [hc2, Real.sin_zero, ofReal_zero, mul_zero, zero_mul]
      exact map_zero _
    have h1 (t : ℝ) : G (D.planePoint i (c (b, t)))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (fun p => D.planePoint i (c p)) (b, t) (0, 1)) =
        G (D.planePoint i (ρ * exp (t * I)))
          (differential 𝓘(ℝ, ℝ) (𝓡 3) (fun a : ℝ => D.planePoint i (ρ * exp (a * I))) t 1) := by
      have hcb (t : ℝ) : c (b, t) = ρ * exp (t * I) := by
        change 2 * ((Real.sin b : ℝ) : ℂ) * exp (t * I) = _
        rw [hsin]
        push_cast
        ring
      have h2 := (hasDerivAt_const t b).prodMk (hasDerivAt_id t)
      have h3 := mfderiv_comp t (hΦ.mdifferentiableAt (x := (b, t)) (by simp))
        h2.differentiableAt.mdifferentiableAt
      refine congrArg₂ G (congrArg _ (hcb t)) ?_
      rw [show (fun a : ℝ => D.planePoint i (ρ * exp (a * I))) =
        (fun p => D.planePoint i (c p)) ∘ fun a => (b, a) from
          funext fun a => congrArg (D.planePoint i) (hcb a).symm]
      refine ((DFunLike.congr_fun h3 (1 : ℝ)).trans (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3)
        (fun p => D.planePoint i (c p)) (b, t)) ?_)).symm
      rw [mfderiv_eq_fderiv]
      exact (DFunLike.congr_fun h2.hasFDerivAt.fderiv (1 : ℝ)).trans (one_smul ℝ _)
    have h2 : ∫ t in 0..2 * Real.pi, G (D.planePoint i (c (0, t)))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (fun p => D.planePoint i (c p)) (0, t) (0, 1)) <
      ∫ t in 0..2 * Real.pi, G (D.planePoint i (c (b, t)))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (fun p => D.planePoint i (c p)) (b, t) (0, 1)) := key
    simpa only [h0, h1, intervalIntegral.integral_zero] using h2
  · refine congrArg (D.planePoint i) ?_
    simp [c, add_mul, exp_add]
  · have h1 := hpos i _ (D.planePoint_mem_source (hc p)) _ _
      ((D.differential_chart_mfderiv_planePoint i (hc p) 1).trans (by ext l; fin_cases l <;> simp))
      ((D.differential_chart_mfderiv_planePoint i (hc p) I).trans (by ext l; fin_cases l <;> simp))
    rw [hΦd, hΦd, hc1, hc2]
    have h2 := Real.cos_pos_of_mem_Ioo ⟨by linarith [hp.1.1], hp.1.2.trans_le hb1⟩
    have h3 := Real.sin_pos_of_pos_of_lt_pi hp.1.1 (by linarith [hp.1.2, Real.pi_pos])
    refine lt_of_lt_of_eq (mul_pos (a := 4 * (Real.cos p.1 * Real.sin p.1)) (by positivity) h1)
      ((congrArg (· * _) ?_).trans (apply_pair (Manifold.extDeriv (𝓡 3) l (D.planePoint i (c p)))
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (D.planePoint i) (c p)) _ _).symm)
    simp [-ofReal_cos, -ofReal_sin]
    linear_combination -4 * Real.cos p.1 * Real.sin p.1 * Real.sin_sq_add_cos_sq p.2

end FurtherProofs.TautFoliation

end
