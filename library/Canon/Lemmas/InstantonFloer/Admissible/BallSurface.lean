/-
Surfaces of every genus in a ball of a three-manifold.
-/
import Canon.InstantonFloer.Admissible.FibreSurface
import Canon.Lemmas.Manifold.PeriodExact
import Canon.Lemmas.Manifold3.SmoothHandlebody
import Canon.Lemmas.Surface.StandardSmooth
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Surfaces in a ball

The standard surface of genus `g` in three-space lies in every closed 3-manifold with a chart onto
three-space.  It bounds a handlebody there, so its dual map to the circle lifts to the line.

## Main result

* `InstantonFloer.Admissible.FibreSurface.exists_exp_of_chart`: the surface and the lift.
-/

open Set Metric Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace InstantonFloer.Admissible.FibreSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]

/-- **Null-homologous surfaces of every genus** in a manifold with a chart onto three-space. -/
theorem exists_exp_of_chart (g : ℕ) {c : Y}
    (hc : (chartAt (EuclideanSpace ℝ (Fin 3)) c).target = univ) :
    ∃ (R : FibreSurface (𝓡 3) Y) (F : Y → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ) ∞ F ∧
      (R.map = fun y => Complex.exp (2 * Real.pi * F y * .I)) ∧
        Nonempty (R.carrier ≃ₜ Surface.standard g) := by
  let φ := chartAt (EuclideanSpace ℝ (Fin 3)) c
  let G := Surface.StandardModel.defect g
  have hφ (q) : q ∈ φ.target := hc ▸ mem_univ q
  obtain ⟨r, hr, hG⟩ :=
    (Manifold3.isCompact_smoothHandlebody g).isBounded.subset_closedBall_lt 0 (φ c)
  rw [Manifold3.smoothHandlebody_eq] at hG
  -- the function that defines the surface, made constant outside a ball
  let f : SmoothBumpFunction (𝓡 3) c :=
    { rIn := r + 1
      rOut := r + 2
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith
      closedBall_subset := by simp [hc] }
  let F₀ (y : Y) : ℝ := 1 + f y • (G (φ y) - 1)
  have hF₀ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ F₀ := contMDiff_const.add (f.contMDiff_smul
    (((Surface.contDiff_defect g).contMDiff.comp_contMDiffOn contMDiffOn_chart).sub
      contMDiffOn_const))
  have h1 {y : Y} (hy : y ∈ φ.source) (h : G (φ y) ≤ 0) : F₀ =ᶠ[𝓝 y] fun z => G (φ z) := by
    have h2 : dist (extChartAt (𝓡 3) c y) (extChartAt (𝓡 3) c c) < f.rIn :=
      (hG h).trans_lt (lt_add_one r)
    filter_upwards [f.eventuallyEq_one_of_dist_lt hy h2] with z hz
    simp [F₀, hz]
  have h0 (y : Y) : F₀ y = 0 ↔ y ∈ φ.source ∧ G (φ y) = 0 := by
    refine ⟨fun h => ?_, fun h => (h1 h.1 h.2.le).eq_of_nhds.trans h.2⟩
    by_cases hy : y ∈ φ.source
    · refine ⟨hy, by_contra fun hn => ?_⟩
      rcases lt_or_gt_of_ne hn with h' | h'
      · exact hn ((h1 hy h'.le).eq_of_nhds.symm.trans h)
      · have h2 : 1 + f y * (G (φ y) - 1) = 0 := h
        rcases (f.le_one (x := y)).lt_or_eq with h3 | h3
        · nlinarith [f.nonneg (x := y)]
        · rw [h3] at h2
          linarith
    · have h2 : f y = 0 := by rw [f.coe_def, indicator_of_notMem hy]
      simp [F₀, h2] at h
  -- scaled to values between `-1` and `1`
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hF₀.continuous.continuousOn
  have hB0 : 0 < |B| + 1 := by positivity
  let F : Y → ℝ := (|B| + 1)⁻¹ • F₀
  have hF : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ F := (contDiff_const_smul (|B| + 1)⁻¹).comp_contMDiff hF₀
  have h2 (y : Y) : Complex.exp (2 * Real.pi * F y * .I) = 1 ↔ y ∈ φ.source ∧ G (φ y) = 0 := by
    rw [← h0, Complex.exp_eq_one_iff]
    refine ⟨fun ⟨n, hn⟩ => ?_, fun h => ⟨0, by simp [F, h]⟩⟩
    have h3 : F y = n := by
      have h4 : (2 * Real.pi * .I : ℂ) * F y = (2 * Real.pi * .I) * n := by
        linear_combination hn
      exact_mod_cast mul_left_cancel₀ Complex.two_pi_I_ne_zero h4
    have h4 : |F y| < 1 := by
      change |(|B| + 1)⁻¹ * F₀ y| < 1
      rw [abs_mul, abs_of_pos (inv_pos.2 hB0), inv_mul_lt_one₀ hB0]
      exact (hB y trivial).trans_lt ((le_abs_self B).trans_lt (lt_add_one _))
    rw [h3] at h4
    rw [Int.abs_lt_one_iff.1 (by exact_mod_cast h4 : |n| < 1), Int.cast_zero] at h3
    exact (smul_eq_zero.1 h3).resolve_left (inv_ne_zero hB0.ne')
  have h3 : ContDiff ℝ ∞ fun t : ℝ => Complex.exp (2 * Real.pi * t * .I) :=
    ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const).cexp
  refine ⟨.ofMap (h3.comp_contMDiff hF) (fun y => ?_) fun y hy h => ?_, F, hF, rfl, ⟨{
    toFun := fun y => ⟨φ y, sub_eq_zero.1 ((h2 y).1 y.2).2⟩
    invFun := fun q => ⟨φ.symm q, (h2 _).2 ⟨φ.map_target (hφ q), by
      rw [φ.right_inv (hφ q)]
      exact sub_eq_zero.2 q.2⟩⟩
    left_inv := fun y => Subtype.ext (φ.left_inv ((h2 y).1 y.2).1)
    right_inv := fun q => Subtype.ext (φ.right_inv (hφ q))
    continuous_toFun := (φ.continuousOn.comp_continuous continuous_subtype_val
      fun y => ((h2 y).1 y.2).1).subtype_mk _
    continuous_invFun := (φ.symm.continuousOn.comp_continuous continuous_subtype_val
      fun q => hφ q).subtype_mk _ }⟩⟩
  · rw [Function.comp_apply, ← Complex.norm_exp_ofReal_mul_I (2 * Real.pi * F y)]
    push_cast
    rfl
  · obtain ⟨hy, hGy⟩ := (h2 y).1 hy
    obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 (Surface.StandardModel.fderiv_defect_ne_zero
      (sub_eq_zero.1 hGy : φ y ∈ Surface.standard g))
    have hy' : y ∈ (extChartAt (𝓡 3) c).source := (extChartAt_source (𝓡 3) c).symm ▸ hy
    obtain ⟨u, hu⟩ := (isInvertible_mfderiv_extChartAt hy').bijective.2 v
    have hG' : DifferentiableAt ℝ G (φ y) := (Surface.contDiff_defect g).differentiable (by simp) _
    have h4 : HasMFDerivAt (𝓡 3) 𝓘(ℝ) F₀ y ((fderiv ℝ G (φ y)).comp
        (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (extChartAt (𝓡 3) c) y)) :=
      HasMFDerivAt.congr_of_eventuallyEq (HasMFDerivAt.comp y hG'.hasFDerivAt.hasMFDerivAt
        (mdifferentiableAt_extChartAt hy).hasMFDerivAt) (h1 hy hGy.le)
    have h5 := angularForm_exp_apply (𝓡 3) (hF.mdifferentiableAt (by simp)) (x := y) fun _ => u
    rw [HasMFDerivAt.mfderiv (h4.const_smul _)] at h5
    have h6 : (|B| + 1)⁻¹ • fderiv ℝ G (φ y) v = 0 := by
      rw [← hu]
      exact h5.symm.trans (DFunLike.congr_fun h _)
    exact hv ((smul_eq_zero.1 h6).resolve_left (inv_ne_zero hB0.ne'))

end InstantonFloer.Admissible.FibreSurface
