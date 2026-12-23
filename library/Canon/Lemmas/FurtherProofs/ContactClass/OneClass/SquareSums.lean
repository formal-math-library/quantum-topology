/-
Sums of squares of functions that vanish on a curve.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Sums of squares about a curve

If smooth functions on a surface vanish on a curve, and one of them is not critical at a point of
it, then near this point the sum of their squares vanishes on the curve only and has no other
critical points.

## Main results

* `FurtherProofs.ContactClass.eventually_mfderiv_ne_zero`: the points at which a function is not
  critical are an open set.
* `FurtherProofs.ContactClass.eventually_sum_sq_of_curve`: the sum of squares.
-/

open Set Function Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.ContactClass

/-- Near a point of a plane curve, off the curve, the sum of the squares of functions that vanish on
the curve has no critical points if one of them has none on the curve. -/
theorem eventually_sum_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Module.finrank ℝ E = 2) {γ : ℝ → E} {u : ℝ} {e : E} (hγ : HasStrictDerivAt γ e u)
    (he : e ≠ 0) {J : Type*} [Fintype J] {Y : J → E → ℝ}
    (hY : ∀ j, ContDiffAt ℝ ∞ (Y j) (γ u)) (h0 : ∀ j, ∀ᶠ s in 𝓝 u, Y j (γ s) = 0) {j₀ : J}
    (hj₀ : fderiv ℝ (Y j₀) (γ u) ≠ 0) {V : Set ℝ} (hV : V ∈ 𝓝 u) :
    ∀ᶠ z in 𝓝 (γ u), z ∈ γ '' V ∨
      0 < ∑ j, Y j z ^ 2 ∧ fderiv ℝ (fun z => ∑ j, Y j z ^ 2) z ≠ 0 := by
  have hfin : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  set L := fun j => fderiv ℝ (Y j) (γ u) with hL
  have hstrict : ∀ j, HasStrictFDerivAt (Y j) (L j) (γ u) := fun j =>
    (hY j).hasStrictFDerivAt (by simp)
  have hLe : ∀ j, L j e = 0 := fun j => by
    have h1 := ((hstrict j).hasFDerivAt.comp_hasDerivAt u hγ.hasDerivAt).congr_of_eventuallyEq
      (f₁ := fun _ => (0 : ℝ)) ((h0 j).mono fun s hs => hs.symm)
    exact h1.unique (hasDerivAt_const u 0)
  obtain ⟨e', he'⟩ : ∃ e', L j₀ e' ≠ 0 := by
    by_contra! h
    exact hj₀ (ContinuousLinearMap.ext h)
  -- coordinates
  let Φ : ℝ × ℝ → E := fun q => γ (u + q.1) + q.2 • e'
  let D : ℝ × ℝ →L[ℝ] E := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight e +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight e'
  have hΦ : HasStrictFDerivAt Φ D 0 := by
    have h1 : HasStrictFDerivAt (fun q : ℝ × ℝ => u + q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) 0 :=
      hasStrictFDerivAt_fst.const_add u
    have h2 : HasStrictFDerivAt (fun q : ℝ × ℝ => γ (u + q.1))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight e) 0 := by
      have h3 : HasStrictDerivAt γ e (u + (0 : ℝ × ℝ).1) := by simpa using hγ
      exact (h3.hasStrictFDerivAt.comp (0 : ℝ × ℝ) h1).congr_fderiv (by ext <;> simp)
    exact h2.add (hasStrictFDerivAt_snd.smul_const e')
  have hD : Surjective D := by
    have h1 : Injective D := by
      refine (injective_iff_map_eq_zero D).2 fun q hq => ?_
      have h2 : q.1 • e + q.2 • e' = 0 := hq
      have h3 := congrArg (L j₀) h2
      rw [map_add, map_smul, map_smul, hLe, smul_zero, zero_add, map_zero] at h3
      have h4 : q.2 = 0 := (smul_eq_zero.1 h3).resolve_right he'
      rw [h4, zero_smul, add_zero] at h2
      exact Prod.ext ((smul_eq_zero.1 h2).resolve_right he) h4
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap)
      (by simp [hE])).1 h1
  have hΦ0 : Φ 0 = γ u := by simp [Φ]
  rw [← hΦ0, ← hΦ.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 hD), eventually_map]
  -- the size of the error
  obtain ⟨t, ht, hts⟩ : ∃ t > 0, 0 < ∑ j, (L j e' ^ 2 - 2 * t * |L j e'| - t ^ 2) := by
    have h1 : Continuous fun t : ℝ => ∑ j, (L j e' ^ 2 - 2 * t * |L j e'| - t ^ 2) := by fun_prop
    have h2 : 0 < ∑ j, (L j e' ^ 2 - 2 * 0 * |L j e'| - 0 ^ 2) := by
      simp only [mul_zero, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨j₀, Finset.mem_univ _, by positivity⟩
    obtain ⟨t, h3, h4⟩ := ((h1.tendsto 0).eventually (lt_mem_nhds h2)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0)) |>.and self_mem_nhdsWithin |>.exists
    exact ⟨t, h4, h3⟩
  have hΦt : Tendsto Φ (𝓝 0) (𝓝 (γ u)) := hΦ0 ▸ hΦ.continuousAt
  have hγt : Tendsto (fun q : ℝ × ℝ => u + q.1) (𝓝 0) (𝓝 u) := by
    have h1 : Continuous fun q : ℝ × ℝ => u + q.1 := by fun_prop
    exact h1.tendsto' 0 u (by simp)
  have hest : ∀ j, ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), DifferentiableAt ℝ (Y j) (Φ q) ∧
      |Y j (Φ q) - q.2 * L j e'| ≤ t * |q.2| ∧ |fderiv ℝ (Y j) (Φ q) e' - L j e'| ≤ t := fun j => by
    have hpos : 0 < t / (‖e'‖ + 1) := by positivity
    have h1 := (hstrict j).isLittleO.def hpos
    have h2 : Tendsto (fun q : ℝ × ℝ => (Φ q, γ (u + q.1))) (𝓝 0) (𝓝 (γ u, γ u)) :=
      hΦt.prodMk_nhds (hγ.hasDerivAt.continuousAt.tendsto.comp hγt)
    have h3 : Tendsto (fun q => fderiv ℝ (Y j) (Φ q) e') (𝓝 0) (𝓝 (L j e')) :=
      ((ContinuousLinearMap.apply ℝ ℝ e').continuous.tendsto _).comp
        (((hY j).continuousAt_fderiv (by simp)).tendsto.comp hΦt)
    filter_upwards [h2.eventually h1, hγt.eventually (h0 j), h3.eventually
      (Metric.closedBall_mem_nhds _ ht),
      hΦt.eventually (((hY j).of_le (m := 1) (by simp)).eventually (by simp))] with q h4 h5 h6 h7
    refine ⟨h7.differentiableAt (by simp), ?_, by simpa [Real.dist_eq] using h6⟩
    have h8 : Φ q - γ (u + q.1) = q.2 • e' := add_sub_cancel_left _ _
    rw [h8, h5, sub_zero, map_smul, norm_smul, smul_eq_mul] at h4
    refine h4.trans ?_
    have h9 : t / (‖e'‖ + 1) * ‖e'‖ ≤ t := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    calc t / (‖e'‖ + 1) * (‖q.2‖ * ‖e'‖) = t / (‖e'‖ + 1) * ‖e'‖ * |q.2| := by
          rw [Real.norm_eq_abs]; ring
      _ ≤ t * |q.2| := by gcongr
  filter_upwards [eventually_all.2 hest, hγt.eventually hV] with q hq hqV
  rcases eq_or_ne q.2 0 with h1 | h1
  · exact Or.inl ⟨u + q.1, hqV, by simp [Φ, h1]⟩
  -- the derivative across the curve
  have h2 : 0 < ∑ j, q.2 * (Y j (Φ q) * fderiv ℝ (Y j) (Φ q) e') := by
    refine lt_of_lt_of_le (mul_pos (by positivity : 0 < q.2 ^ 2) hts) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    obtain ⟨-, h3, h4⟩ := hq j
    set a := Y j (Φ q) - q.2 * L j e'
    set b := fderiv ℝ (Y j) (Φ q) e' - L j e'
    have h5 : q.2 * (Y j (Φ q) * fderiv ℝ (Y j) (Φ q) e') =
        q.2 ^ 2 * L j e' ^ 2 + q.2 ^ 2 * (L j e' * b) + q.2 * (a * L j e') + q.2 * (a * b) := by
      simp only [a, b]
      ring
    have h6 : |L j e' * b| ≤ t * |L j e'| := by
      rw [abs_mul, mul_comm]
      gcongr
    have h7 : |q.2 * (a * L j e')| ≤ q.2 ^ 2 * (t * |L j e'|) := by
      rw [abs_mul, abs_mul, ← sq_abs q.2]
      nlinarith [mul_le_mul_of_nonneg_right h3 (abs_nonneg (L j e')), abs_nonneg q.2]
    have h8 : |q.2 * (a * b)| ≤ q.2 ^ 2 * t ^ 2 := by
      rw [abs_mul, abs_mul, ← sq_abs q.2]
      have := mul_le_mul h3 h4 (abs_nonneg _) (by positivity)
      nlinarith [abs_nonneg q.2]
    rw [h5]
    nlinarith [neg_abs_le (L j e' * b), neg_abs_le (q.2 * (a * L j e')),
      neg_abs_le (q.2 * (a * b)), sq_nonneg q.2]
  have h3 : HasFDerivAt (fun z => ∑ j, Y j z ^ 2)
      (∑ j, (2 * Y j (Φ q)) • fderiv ℝ (Y j) (Φ q)) (Φ q) :=
    HasFDerivAt.fun_sum fun j _ => by simpa using (hq j).1.hasFDerivAt.pow 2
  refine Or.inr ⟨?_, fun h4 => ?_⟩
  · by_contra! h4
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (Y j (Φ q))).1
      (le_antisymm h4 (Finset.sum_nonneg fun j _ => sq_nonneg _))
    refine h2.ne' (Finset.sum_eq_zero fun j hj => ?_)
    rw [pow_eq_zero_iff two_ne_zero |>.1 (h5 j hj), zero_mul, mul_zero]
  · have h5 := congrArg (fun l : E →L[ℝ] ℝ => q.2 * l e') (h3.fderiv.symm.trans h4)
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      zero_apply, mul_zero] at h5
    rw [Finset.mul_sum] at h5
    refine h2.ne' (mul_left_cancel₀ (two_ne_zero' ℝ) ?_)
    rw [mul_zero, ← h5, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- Sums of squares of smooth functions are smooth. -/
theorem contMDiffAt_sum_sq {J : Type*} [Fintype J] {Y : J → X → ℝ} {z : X}
    (hY : ∀ j, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (Y j) z) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun z => ∑ j, Y j z ^ 2) z := by
  have h1 : ContDiff ℝ ∞ fun v : J → ℝ => ∑ j, v j ^ 2 := by fun_prop
  exact h1.contMDiff.contMDiffAt.comp z (contMDiffAt_pi_space.2 hY)

/-- The derivative of a function is zero if it is zero in a chart. -/
theorem mfderiv_ne_zero_of_comp_symm {F : X → ℝ} {x z : X}
    (hz : z ∈ (chartAt E x).source) (hF : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) F z)
    (h : fderiv ℝ (F ∘ (extChartAt 𝓘(ℝ, E) x).symm) (extChartAt 𝓘(ℝ, E) x z) ≠ 0) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) F z ≠ 0 := by
  intro h0
  refine h ?_
  have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm
      (extChartAt 𝓘(ℝ, E) x z) := by
    have h2 := contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x
    have h3 : IsOpen (extChartAt 𝓘(ℝ, E) x).target := isOpen_extChartAt_target x
    exact (h2.contMDiffAt (h3.mem_nhds ((extChartAt 𝓘(ℝ, E) x).map_source
      (by rwa [extChartAt_source])))).mdifferentiableAt (by simp)
  have h2 : (extChartAt 𝓘(ℝ, E) x).symm (extChartAt 𝓘(ℝ, E) x z) = z :=
    (extChartAt 𝓘(ℝ, E) x).left_inv (by rwa [extChartAt_source])
  rw [← mfderiv_eq_fderiv, mfderiv_comp _ (by rwa [h2]) h1]
  rw [h2, h0]
  exact ContinuousLinearMap.zero_comp _

/-- The derivative of a function is zero if it is zero in the chart at the point. -/
theorem fderiv_comp_symm_ne_zero {F : X → ℝ} {x : X} (hF : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ F x)
    (h : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) F x ≠ 0) :
    ContDiffAt ℝ ∞ (F ∘ (extChartAt 𝓘(ℝ, E) x).symm) (extChartAt 𝓘(ℝ, E) x x) ∧
      fderiv ℝ (F ∘ (extChartAt 𝓘(ℝ, E) x).symm) (extChartAt 𝓘(ℝ, E) x x) ≠ 0 := by
  set φ := extChartAt 𝓘(ℝ, E) x with hφ
  have hφd : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ x (ContinuousLinearMap.id ℝ E) := by
    have h1 := ((contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := ∞)
      (mem_chart_source E x)).mdifferentiableAt (by simp)).hasMFDerivAt
    rwa [mfderiv_extChartAt_self] at h1
  have hsym : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ.symm (φ x) :=
    (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target _))
  have hc : ContDiffAt ℝ ∞ (F ∘ φ.symm) (φ x) :=
    (ContMDiffAt.comp _ (by rwa [extChartAt_to_inv]) hsym).contDiffAt
  refine ⟨hc, fun h0 => h ?_⟩
  have h2 : F =ᶠ[𝓝 x] (F ∘ φ.symm) ∘ φ := by
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) x] with z hz
    rw [comp_apply, comp_apply, φ.left_inv hz]
  have h3 := ((hc.differentiableAt (by simp)).mdifferentiableAt.hasMFDerivAt.comp x hφd).mfderiv
  rw [h2.mfderiv_eq, h3, mfderiv_eq_fderiv]
  exact congrArg (fun l : E →L[ℝ] ℝ => l.comp (ContinuousLinearMap.id ℝ E)) h0

/-- The points at which a function is not critical are an open set. -/
theorem eventually_mfderiv_ne_zero {F : X → ℝ} {x : X}
    (hF : ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ F z)
    (h : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) F x ≠ 0) : ∀ᶠ z in 𝓝 x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) F z ≠ 0 := by
  obtain ⟨h1, h2⟩ := fderiv_comp_symm_ne_zero hF.self_of_nhds h
  filter_upwards [hF, (chartAt E x).open_source.mem_nhds (mem_chart_source E _),
    (continuousAt_extChartAt (I := 𝓘(ℝ, E)) x).eventually
      ((h1.continuousAt_fderiv (by simp)).eventually_ne h2)] with z hz hzs hz1
  exact mfderiv_ne_zero_of_comp_symm hzs (hz.mdifferentiableAt (by simp)) hz1

/-- Near a point of a curve on a surface, off the curve, the sum of the squares of functions that
vanish on the curve has no critical points if one of them has none on the curve. -/
theorem eventually_sum_sq_of_curve (hE : Module.finrank ℝ E = 2) {g : ℝ → X} {u : ℝ}
    (hg : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ g u) (hg0 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) g u (1 : ℝ) ≠ 0)
    {J : Type*} [Fintype J] {Y : J → X → ℝ}
    (hY : ∀ j, ∀ᶠ z in 𝓝 (g u), ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (Y j) z)
    (h0 : ∀ j, ∀ᶠ s in 𝓝 u, Y j (g s) = 0) {j₀ : J}
    (hj₀ : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (Y j₀) (g u) ≠ 0) {V : Set ℝ} (hV : V ∈ 𝓝 u) :
    ∀ᶠ z in 𝓝 (g u), z ∈ g '' V ∨ 0 < ∑ j, Y j z ^ 2 ∧
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun z => ∑ j, Y j z ^ 2) z ≠ 0 := by
  set φ := extChartAt 𝓘(ℝ, E) (g u) with hφ
  have hgs : ∀ᶠ s in 𝓝 u, g s ∈ φ.source :=
    hg.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds _)
  have hsy : φ.symm (φ (g u)) = g u := extChartAt_to_inv _
  have hγ : ContDiffAt ℝ ∞ (φ ∘ g) u := ((contMDiffAt_extChartAt' (mem_chart_source E _)).comp u
    hg).contDiffAt
  have hγ' : HasStrictDerivAt (φ ∘ g) (deriv (φ ∘ g) u) u := hγ.hasStrictDerivAt (by simp)
  have hφd : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ (g u) (ContinuousLinearMap.id ℝ E) := by
    have h1 := ((contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := ∞)
      (mem_chart_source E (g u))).mdifferentiableAt (by simp)).hasMFDerivAt
    rwa [mfderiv_extChartAt_self] at h1
  have he : deriv (φ ∘ g) u ≠ 0 := by
    let D : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) g u
    have h1 : HasFDerivAt (φ ∘ g) D u :=
      (hφd.comp u (hg.mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt
    rw [h1.hasDerivAt.deriv]
    exact hg0
  have hsym : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ.symm (φ (g u)) :=
    (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) (g u)).contMDiffAt
      ((isOpen_extChartAt_target (g u)).mem_nhds (mem_extChartAt_target _))
  have hYc : ∀ j, ContDiffAt ℝ ∞ (Y j ∘ φ.symm) (φ (g u)) := fun j =>
    (ContMDiffAt.comp _ (by rw [hsy]; exact (hY j).self_of_nhds) hsym).contDiffAt
  have h1 := eventually_sum_sq hE hγ' he hYc (fun j => ?_)
    (fderiv_comp_symm_ne_zero (hY j₀).self_of_nhds hj₀).2 (inter_mem hV hgs)
  · filter_upwards [(chartAt E (g u)).open_source.mem_nhds (mem_chart_source E _),
      eventually_all.2 hY, (continuousAt_extChartAt (I := 𝓘(ℝ, E)) (g u)).eventually h1]
      with z hz hzY hz1
    have hzs : z ∈ φ.source := by rwa [hφ, extChartAt_source]
    have hF : (fun y => ∑ j, (Y j ∘ φ.symm) y ^ 2) = (fun z => ∑ j, Y j z ^ 2) ∘ φ.symm := rfl
    refine hz1.imp ?_ fun hz1 => ⟨?_, mfderiv_ne_zero_of_comp_symm hz ?_ (hF ▸ hz1.2)⟩
    · rintro ⟨s, ⟨hs, hs'⟩, he⟩
      exact ⟨s, hs, φ.injOn hs' hzs he⟩
    · have h2 : φ.symm (φ z) = z := φ.left_inv hzs
      simpa only [comp_apply, ← hφ, h2] using hz1.1
    · exact (contMDiffAt_sum_sq hzY).mdifferentiableAt (by simp)
  · filter_upwards [h0 j, hgs] with s hs hs'
    simpa [φ.left_inv hs'] using hs

end FurtherProofs.ContactClass
