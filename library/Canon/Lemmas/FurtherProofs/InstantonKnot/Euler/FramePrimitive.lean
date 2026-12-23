/-
Closed forms are exact near each point, and closed two-forms in a frame.
-/
import Canon.Lemmas.Manifold.DifferentialForm.ChartBallPrimitive
import Canon.Lemmas.Manifold.DifferentialForm.WedgeLeibniz
import Canon.Lemmas.Manifold.DifferentialForm.WedgeSmooth
import Canon.Lemmas.Manifold.FrameForm
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Primitives near a point

On a manifold without boundary each closed form agrees near each point with the exterior derivative
of a smooth form on the whole manifold.  A two-form on a manifold with a global frame is given by
its components, and it is closed if these satisfy an equation with the brackets of the frame.

## Main results

* `Manifold.exists_isSmoothForm_extDeriv_eventuallyEq`: closed forms are exact near each point.
* `Manifold.exists_frameDeriv_sub_eventuallyEq`: the same for two-forms in a frame.
-/

open scoped Manifold ContDiff Topology
open Set Metric Module

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]

/-- **The Poincaré lemma**: closed forms are exact near each point. -/
theorem exists_isSmoothForm_extDeriv_eventuallyEq {p : ℕ}
    {σ : (x : M) → TangentSpace I x [⋀^Fin (p + 1)]→L[ℝ] ℝ} (hσ : IsSmoothForm I σ)
    (hd : ∀ x, extDeriv I σ x = 0) (x : M) :
    ∃ θ : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ,
      IsSmoothForm I θ ∧ ∀ᶠ y in 𝓝 x, extDeriv I θ y = σ y := by
  set φ := extChartAt I x with hφx
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) := toEuclidean
  have hφ := isOpen_extChartAt_target_of_boundaryless (I := I) x
  set c := L (φ x) with hc
  let g : EuclideanSpace ℝ (Fin (finrank ℝ E)) → M := fun z => φ.symm (L.symm z)
  obtain ⟨r, hr, hrs⟩ : ∃ r > 0, ball c r ⊆ L.symm ⁻¹' φ.target :=
    Metric.mem_nhds_iff.1 (L.symm.continuous.continuousAt.preimage_mem_nhds (by
      rw [hc, L.symm_apply_apply]
      exact hφ.mem_nhds (mem_extChartAt_target x)))
  have hg (z) (hz : z ∈ ball c r) : ∀ᶠ z' in 𝓝 z,
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) I ∞ g z' := by
    filter_upwards [isOpen_ball.mem_nhds hz] with z' hz'
    exact ((contMDiffOn_extChartAt_symm x).contMDiffAt (hφ.mem_nhds (hrs hz'))).comp z'
      L.symm.contDiff.contMDiff.contMDiffAt
  obtain ⟨θ, hθ, hθd⟩ := Gauge.exists_real_primitive_on_chartBall
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E)))) (x₀ := c) (c := c) (ρ := r)
    (σ := pullback _ I g σ) (by simp [chartAt_self_eq])
    (fun z hz => contDiffWithinAt_formInChart_pullback (hg z hz.2) (hσ.contDiffWithinAt _))
    fun z hz => by
      rw [extDeriv_pullback_apply (hg z hz.2) (hσ.differentiableWithinAt _)]
      ext v
      rw [pullback_apply, hd]
      rfl
  -- the chart, cut off
  obtain ⟨B, -, hB⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1
    ((isOpen_extChartAt_preimage' x (isOpen_ball.preimage L.continuous)).mem_nhds
      ⟨mem_extChartAt_source x, show φ x ∈ L ⁻¹' ball c r from mem_ball_self hr⟩)
  let f : M → EuclideanSpace ℝ (Fin (finrank ℝ E)) := fun y => c + B y • (L (φ y) - c)
  have hf : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) ∞ f :=
    contMDiff_const.add (B.contMDiff_smul (((L.contDiff.contMDiff.comp_contMDiffOn
      contMDiffOn_extChartAt)).sub contMDiffOn_const))
  have hfr (y : M) : f y ∈ ball c r := by
    by_cases hy : B y = 0
    · simp [f, hy, hr]
    · have h1 := (hB (subset_tsupport _ hy)).2
      have h2 : ‖L (φ y) - c‖ < r := mem_ball_iff_norm.1 h1
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg B.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) B.le_one).trans_lt h2
  have hfb (y : M) : f y ∈ (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) c).source ∩
      extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) c ⁻¹' ball c r :=
    ⟨by simp [chartAt_self_eq], hfr y⟩
  refine ⟨pullback I _ f θ, isSmoothForm_of_forall_contDiffWithinAt fun y =>
    contDiffWithinAt_formInChart_pullback (.of_forall fun y => hf y) (hθ _ (hfb y)), ?_⟩
  have hid : ∀ᶠ y in 𝓝 x, g (f y) = y := by
    filter_upwards [B.eventuallyEq_one, extChartAt_source_mem_nhds (I := I) x] with y hy hys
    simp only [f, g, hy, Pi.one_apply, one_smul, add_sub_cancel, L.symm_apply_apply]
    exact φ.left_inv hys
  filter_upwards [hid.eventually_nhds] with y hy
  rw [extDeriv_pullback_apply (.of_forall fun y => hf y)
    ((hθ _ (hfb y)).differentiableWithinAt (by simp))]
  ext v
  rw [pullback_apply, hθd _ (hfb y), pullback_apply]
  have h1 : mfderiv I I (g ∘ f) y = (mfderiv _ I g (f y)).comp (mfderiv I _ f y) :=
    mfderiv_comp y ((hg _ (hfr y)).self_of_nhds.mdifferentiableAt (by simp))
      ((hf y).mdifferentiableAt (by simp))
  rw [Filter.EventuallyEq.mfderiv_eq (f₁ := g ∘ f) (f := id) hy, mfderiv_id] at h1
  have key (z : M) (hz : z = y) (w : Fin (p + 1) → E) : σ z w = σ y w := by
    subst hz
    rfl
  refine (key _ hy.self_of_nhds _).trans (congrArg (fun w : Fin (p + 1) → E => σ y w)
    (funext fun l => ?_))
  exact (congrArg (fun L : TangentSpace I y →L[ℝ] E => L (v l)) h1).symm

variable {ι : Type*} {e : ι → (x : M) → TangentSpace I x}

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [T2Space M] in
/-- A form is determined by its values on the fields of a frame. -/
theorem form_eq_of_forall_frame (he : IsLocalFrameOn I E ∞ e univ) {p : ℕ} {x : M}
    {η θ : TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ}
    (h : ∀ v : Fin p → ι, η (fun i => e (v i) x) = θ fun i => e (v i) x) : η = θ := by
  refine ContinuousAlternatingMap.toAlternatingMap_injective
    ((he.toBasisAt (mem_univ x)).ext_alternating fun v _ => ?_)
  simp only [he.toBasisAt_coe]
  exact h v

variable [Fintype ι]

/-- **Closed two-forms in a frame** are exact near each point. -/
theorem exists_frameDeriv_sub_eventuallyEq (he : IsLocalFrameOn I E ∞ e univ)
    {w : ι → ι → M → ℝ} (hw : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ (w i j))
    (hs : ∀ i j x, w i j x = -w j i x)
    (hd : ∀ i j l x, frameDeriv e i (w j l) x + frameDeriv e j (w l i) x +
      frameDeriv e l (w i j) x = ∑ m, (structureFunction he i j m x * w m l x +
        structureFunction he j l m x * w m i x + structureFunction he l i m x * w m j x)) (x : M) :
    ∃ a : ι → M → ℝ, (∀ i, ContMDiff I 𝓘(ℝ) ∞ (a i)) ∧ ∀ᶠ y in 𝓝 x, ∀ i j,
      frameDeriv e i (a j) y - frameDeriv e j (a i) y - ∑ m, structureFunction he i j m y * a m y =
        w i j y := by
  classical
  -- the coframe, and the contraction of the form with the frame
  let u : ι → M → EuclideanSpace ℝ ι := fun i _ => EuclideanSpace.single i 1
  let v : ι → M → EuclideanSpace ℝ ι := fun j y => WithLp.toLp 2 fun i => w i j y
  let B : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ := (2⁻¹ : ℝ) • innerSL ℝ
  have hus (i : ι) : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ (u i) := contMDiff_const
  have hvs (j : ι) : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ (v j) :=
    (PiLp.contDiff_toLp (n := ∞)).contMDiff.comp (contMDiff_pi_space.2 fun i => hw i j)
  have hu (i j : ι) (y : M) : innerSL ℝ (u i y) (v j y) = w i j y := by
    rw [innerSL_apply_apply]
    simp [u, v, EuclideanSpace.inner_single_left]
  have huv (i j : ι) (y : M) : B (u i y) (v j y) = 2⁻¹ * w i j y := by
    simp [B, hu]
  have hdu (i j : ι) (y : M) : frameDeriv e i (u j) y = 0 := frameDeriv_fun_const e i _ y
  have hdv (i j l : ι) (y : M) : B (u i y) (frameDeriv e j (v l) y) =
      2⁻¹ * frameDeriv e j (w i l) y := by
    have h1 := frameDeriv_clm_apply e j (innerSL ℝ (u i y))
      ((hvs l y).mdifferentiableAt (by simp))
    have h2 : (fun z => innerSL ℝ (u i y) (v l z)) = w i l := funext fun z => hu i l z
    rw [← h2, h1]
    rfl
  have hsd (i j l : ι) (y : M) : frameDeriv e i (w j l) y = -frameDeriv e i (w l j) y := by
    have h1 := frameDeriv_clm_apply e i (-ContinuousLinearMap.id ℝ ℝ)
      ((hw l j y).mdifferentiableAt (by simp))
    have h2 : (fun z => (-ContinuousLinearMap.id ℝ ℝ) (w l j z)) = w j l :=
      funext fun z => (hs j l z).symm
    rwa [h2] at h1
  have hα := isSmoothForm_ofFrame he hus
  have hβ := isSmoothForm_ofFrame he hvs
  obtain ⟨θ, hθ, hθd⟩ := exists_isSmoothForm_extDeriv_eventuallyEq (hα.wedgeOne B hβ) (fun y => by
    refine form_eq_of_forall_frame he fun k => ?_
    have hk : (fun i => e (k i) y) = ![e (k 0) y, e (k 1) y, e (k 2) y] := by
      funext i
      fin_cases i <;> rfl
    rw [hk, extDeriv_wedgeOne_apply_one _ hα hβ]
    simp only [extDeriv_ofFrame_apply he hus, extDeriv_ofFrame_apply he hvs, ofFrame_apply_frame,
      hdu, map_sub, map_sum, map_smul, map_zero, sub_apply, sum_apply, smul_apply, zero_apply,
      smul_eq_mul, huv, hdv]
    have h1 (i j l : ι) : ∑ m, structureFunction he i j m y * (2⁻¹ * w m l y) =
        2⁻¹ * ∑ m, structureFunction he i j m y * w m l y := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    have h2 (i j l : ι) : ∑ m, structureFunction he i j m y * (2⁻¹ * w l m y) =
        -(2⁻¹ * ∑ m, structureFunction he i j m y * w m l y) := by
      rw [← h1, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun m _ => by rw [hs l m y]; ring
    have h3 := hd (k 0) (k 1) (k 2) y
    have h4 (m : ι) : structureFunction he (k 2) (k 0) m y =
        -structureFunction he (k 0) (k 2) m y := by
      rw [structureFunction, VectorField.mlieBracket_swap_apply, map_neg, structureFunction]
    simp only [Finset.sum_add_distrib, h4, neg_mul, Finset.sum_neg_distrib] at h3
    rw [h1, h1, h1, h2, h2, h2, hsd (k 0) (k 2) (k 1), hsd (k 1) (k 2) (k 0),
      hsd (k 2) (k 1) (k 0)]
    rw [hsd (k 1) (k 2) (k 0)] at h3
    change _ = (0 : ℝ)
    linarith) x
  have hθs (i : ι) : ContMDiff I 𝓘(ℝ) ∞ fun y => θ y ![e i y] :=
    hθ.contMDiff_apply_vectorField (contMDiffOn_univ.1 (he.contMDiffOn i))
  have hθe : ofFrame he (fun i y => θ y ![e i y]) = θ := funext fun y =>
    form_eq_of_forall_frame he fun k => by
      have hk : (fun i => e (k i) y) = ![e (k 0) y] := by
        funext i
        fin_cases i
        rfl
      rw [hk, ofFrame_apply_frame]
  refine ⟨fun i y => θ y ![e i y], hθs, ?_⟩
  filter_upwards [hθd] with y hy i j
  have h1 := extDeriv_ofFrame_apply he hθs i j y
  rw [hθe, hy, wedgeOne_apply_one, ofFrame_apply_frame, ofFrame_apply_frame, ofFrame_apply_frame,
    ofFrame_apply_frame, huv, huv, hs j i y] at h1
  simp only [smul_eq_mul] at h1
  linarith

end Manifold
