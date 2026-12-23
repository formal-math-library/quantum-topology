/-
Derivatives of square integrable paths.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.Pregluing
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Rellich
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# Derivatives of square integrable paths

The derivative of a square integrable path in a Hilbert space is the derivative of its translates.
Paths with bounded derivatives are compact on bounded intervals.

## Main definition

* `FurtherProofs.InstantonKnot.IsTimeDeriv x x'`: the path `x'` is the derivative of `x`.

## Main results

* `FurtherProofs.InstantonKnot.IsTimeDeriv.cut`: the rule of Leibniz.
* `FurtherProofs.InstantonKnot.isTimeDeriv_toLp`: differentiable functions.
* `FurtherProofs.InstantonKnot.mem_approximable_of_isTimeDeriv`: the compactness of Rellich.
-/

open scoped ContDiff Topology BoundedContinuousFunction RealInnerProductSpace NNReal
open Set Filter MeasureTheory
open FloerAnalysis (fibreMul coeFn_fibreMul)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F]

section Shift

/-- Two moves. -/
theorem cutPath_one_add (c c' : ℝ) (x : SquarePaths H) :
    cutPath 1 c (cutPath 1 c' x) = cutPath 1 (c + c') x :=
  cutPath_cutPath (fun _ => (one_mul (1 : ℝ)).symm) rfl x

/-- The values of a moved path. -/
theorem coeFn_cutPath_one (c : ℝ) (x : SquarePaths H) :
    cutPath 1 c x =ᵐ[volume] fun t => x (t + c) := by
  filter_upwards [coeFn_cutPath 1 c x] with t h
  rw [h]
  exact one_smul ℝ _

/-- A path which moves is continuous. -/
theorem continuous_cutPath_one (x : SquarePaths H) : Continuous fun c => cutPath 1 c x := by
  let g : ℝ → C(ℝ, ℝ) := ContinuousMap.curry ⟨fun p : ℝ × ℝ => p.2 + p.1, by fun_prop⟩
  have h1 := (continuous_const (y := x)).compMeasurePreservingLp (g := g)
    (ContinuousMap.continuous _) (fun c => measurePreserving_add_right volume c) (by simp)
  refine h1.congr fun c => Lp.ext ?_
  exact (Lp.coeFn_compMeasurePreserving x (measurePreserving_add_right volume c)).trans
    (coeFn_cutPath_one c x).symm

/-- Moves are isometries. -/
theorem inner_cutPath_one (c : ℝ) (x y : SquarePaths H) :
    ⟪cutPath 1 c x, cutPath 1 c y⟫ = ⟪x, y⟫ := by
  rw [L2.inner_def, L2.inner_def, ← integral_add_right_eq_self (fun t => ⟪x t, y t⟫) c]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_cutPath_one c x, coeFn_cutPath_one c y] with t h1 h2
  rw [h1, h2]

/-- Differences of constant operators. -/
theorem sub_compLpL (G G' : H →L[ℝ] F) (x : SquarePaths H) :
    (G - G').compLpL 2 volume x = G.compLpL 2 volume x - G'.compLpL 2 volume x := by
  rw [eq_sub_iff_add_eq, ← add_apply, ← ContinuousLinearMap.add_compLpL, sub_add_cancel]

/-- Constant symmetric operators are symmetric. -/
theorem inner_compLpL {G : H →L[ℝ] H} (hG : G.toLinearMap.IsSymmetric) (x y : SquarePaths H) :
    ⟪G.compLpL 2 volume x, y⟫ = ⟪x, G.compLpL 2 volume y⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [G.coeFn_compLpL (p := 2) x, G.coeFn_compLpL (p := 2) y] with t h1 h2
  rw [h1, h2]
  exact hG _ _

end Shift

/-- The path `x'` is the derivative of the path `x` in the time, in the square mean. -/
def IsTimeDeriv (x x' : SquarePaths H) : Prop := HasDerivAt (fun c => cutPath 1 c x) x' 0

variable {x x' y y' : SquarePaths H}

/-- The derivative at other times. -/
theorem IsTimeDeriv.hasDerivAt (h : IsTimeDeriv x x') (c : ℝ) :
    HasDerivAt (fun c => cutPath 1 c x) (cutPath 1 c x') c := by
  have h1 : HasDerivAt (fun a => cutPath 1 (a - c) x) x' c :=
    HasDerivAt.comp_sub_const c c (by rwa [sub_self])
  refine ((cutPath 1 c : SquarePaths H →L[ℝ] SquarePaths H).hasFDerivAt.comp_hasDerivAt c
    h1).congr_of_eventuallyEq (.of_forall fun a => ?_)
  rw [Function.comp_apply, cutPath_one_add, add_sub_cancel]

/-- Operators which commute with moves commute with derivatives. -/
theorem IsTimeDeriv.map {A : SquarePaths H →L[ℝ] SquarePaths F}
    (hA : ∀ c x, A (cutPath 1 c x) = cutPath 1 c (A x)) (h : IsTimeDeriv x x') :
    IsTimeDeriv (A x) (A x') :=
  (A.hasFDerivAt.comp_hasDerivAt 0 h).congr_of_eventuallyEq (.of_forall fun c => (hA c x).symm)

/-- Constant operators commute with derivatives. -/
theorem IsTimeDeriv.compLpL (G : H →L[ℝ] F) (h : IsTimeDeriv x x') :
    IsTimeDeriv (G.compLpL 2 volume x) (G.compLpL 2 volume x') :=
  h.map fun c x => compLpL_cutPath G 1 c x

/-- Integration by parts. -/
theorem IsTimeDeriv.inner_add (h : IsTimeDeriv x x') (h' : IsTimeDeriv y y') :
    ⟪x, y'⟫ + ⟪x', y⟫ = 0 := by
  have h1 := HasDerivAt.inner ℝ h h'
  simp only [cutPath_one] at h1
  exact h1.unique ((hasDerivAt_const (0 : ℝ) ⟪x, y⟫).congr_of_eventuallyEq
    (.of_forall fun c => inner_cutPath_one c x y))

variable (H) in
/-- The paths with a derivative in the time, together with it. -/
def timeGraph : Submodule ℝ (SquarePaths H × SquarePaths H) where
  carrier := {p | IsTimeDeriv p.1 p.2}
  add_mem' {p q} hp hq := (HasDerivAt.add hp hq).congr_of_eventuallyEq
    (.of_forall fun c => map_add (cutPath 1 c) p.1 q.1)
  zero_mem' := (hasDerivAt_const (0 : ℝ) (0 : SquarePaths H)).congr_of_eventuallyEq
    (.of_forall fun c => map_zero (cutPath 1 c))
  smul_mem' a p hp := (HasDerivAt.const_smul a hp).congr_of_eventuallyEq
    (.of_forall fun c => map_smul (cutPath 1 c) a p.1)

/-- The means of a path have derivatives. -/
theorem isTimeDeriv_integral [CompleteSpace H] (x : SquarePaths H) (h : ℝ) :
    IsTimeDeriv (∫ s in (0 : ℝ)..h, cutPath 1 s x) (cutPath 1 h x - x) := by
  have hc := continuous_cutPath_one x
  have h1 (c : ℝ) : HasDerivAt (fun c => ∫ s in (0 : ℝ)..c, cutPath 1 s x) (cutPath 1 c x) c :=
    hc.integral_hasStrictDerivAt 0 c |>.hasDerivAt
  have h2 : HasDerivAt (fun c => (∫ s in (0 : ℝ)..(c + h), cutPath 1 s x) -
      ∫ s in (0 : ℝ)..c, cutPath 1 s x) (cutPath 1 h x - x) 0 := by
    have h3 := (HasDerivAt.comp_add_const 0 h (h1 (0 + h))).sub (h1 0)
    rwa [zero_add, cutPath_one] at h3
  refine h2.congr_of_eventuallyEq (.of_forall fun c => ?_)
  dsimp only
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ (hc.intervalIntegrable _ _),
    intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  simp only [cutPath_one_add]
  rw [intervalIntegral.integral_comp_add_left (fun s => cutPath 1 s x), add_zero]

/-- Terms which converge at each time. -/
theorem tendsto_fibreMul {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {w : ι → ℝ →ᵇ H →L[ℝ] H} {w₀ : ℝ →ᵇ H →L[ℝ] H} {C : ℝ} (hC : ∀ᶠ i in l, ∀ t, ‖w i t‖ ≤ C)
    (h : ∀ t, Tendsto (fun i => w i t) l (𝓝 (w₀ t))) (x : SquarePaths H) :
    Tendsto (fun i => fibreMul volume 2 (w i) x) l (𝓝 (fibreMul volume 2 w₀ x)) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  have h1 (i : ι) : ⇑(fibreMul volume 2 (w i) x) - ⇑(fibreMul volume 2 w₀ x) =ᵐ[volume]
      fun t => (w i t - w₀ t) (x t) := by
    filter_upwards [coeFn_fibreMul (w i) x, coeFn_fibreMul w₀ x] with t h1 h2
    rw [Pi.sub_apply, h1, h2, sub_apply]
  refine (FloerAnalysis.GLUA.tendsto_eLpNorm_zero_of_dominated two_ne_zero (by simp)
    ((Lp.memLp x).norm.const_mul (C + ‖w₀‖)) (.of_forall fun i =>
      ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)).congr (h1 i)) ?_
    (.of_forall fun t => ?_)).congr fun i => eLpNorm_congr_ae (h1 i).symm
  · filter_upwards [hC] with i hi
    exact .of_forall fun t => (w i t - w₀ t).le_of_opNorm_le ((norm_sub_le _ _).trans
      (add_le_add (hi t) (w₀.norm_coe_le_norm t))) _
  · simpa [Function.comp_def] using ((ContinuousLinearMap.apply ℝ H (x t)).continuous.tendsto
      _).comp ((h t).sub_const (w₀ t))

/-- The bound of a path which is cut off. -/
theorem norm_cutPath_le_mul (θ : ℝ →ᵇ ℝ) (c : ℝ) (x : SquarePaths H) :
    ‖cutPath θ c x‖ ≤ ‖θ‖ * ‖x‖ := by
  have hm := measurePreserving_add_right (volume : Measure ℝ) c
  rw [← Lp.norm_compMeasurePreserving x hm]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [coeFn_cutPath θ c x, Lp.coeFn_compMeasurePreserving x hm] with t h1 h2
  rw [h1, h2, norm_smul]
  exact mul_le_mul_of_nonneg_right (θ.norm_coe_le_norm t) (norm_nonneg _)

/-- Terms move along with paths. -/
theorem cutPath_one_fibreMul {w w' : ℝ →ᵇ H →L[ℝ] H} {c : ℝ} (h : ∀ t, w' t = w (t + c))
    (x : SquarePaths H) :
    cutPath 1 c (fibreMul volume 2 w x) = fibreMul volume 2 w' (cutPath 1 c x) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_cutPath_one c (fibreMul volume 2 w x), coeFn_fibreMul w' (cutPath 1 c x),
    coeFn_cutPath_one c x, (measurePreserving_add_right (volume : Measure ℝ)
      c).quasiMeasurePreserving.ae (coeFn_fibreMul w x)] with t h1 h2 h3 h4
  rw [h1, h2, h3, h4, h]

/-- **The rule of Leibniz** for terms. -/
theorem IsTimeDeriv.fibreMul {w w' : ℝ →ᵇ H →L[ℝ] H} (hw : ∀ t, HasDerivAt w (w' t) t)
    (h : IsTimeDeriv x x') : IsTimeDeriv (FloerAnalysis.fibreMul volume 2 w x)
      (FloerAnalysis.fibreMul volume 2 w x' + FloerAnalysis.fibreMul volume 2 w' x) := by
  let T (a : ℝ) : ℝ →ᵇ H →L[ℝ] H := w.compContinuous ⟨(· + a), by fun_prop⟩
  have hT (a t : ℝ) : ‖T a t‖ ≤ ‖w‖ := w.norm_coe_le_norm (t + a)
  have hq := hasDerivAt_iff_tendsto_slope_zero.1 h
  simp only [zero_add, cutPath_one] at hq
  have h1 : Tendsto (fun a => FloerAnalysis.fibreMul volume 2 (T a) (a⁻¹ • (cutPath 1 a x - x)))
      (𝓝[≠] 0) (𝓝 (FloerAnalysis.fibreMul volume 2 w x')) := by
    have h2 : Tendsto (fun a => FloerAnalysis.fibreMul volume 2 (T a)
        (a⁻¹ • (cutPath 1 a x - x) - x')) (𝓝[≠] 0) (𝓝 0) :=
      squeeze_zero_norm (fun a => norm_fibreMul_le (hT a) _)
        (by simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 hq).const_mul ‖w‖))
    have h3 : Tendsto (fun a => FloerAnalysis.fibreMul volume 2 (T a) x') (𝓝[≠] 0)
        (𝓝 (FloerAnalysis.fibreMul volume 2 w x')) := by
      refine tendsto_fibreMul (.of_forall hT) (fun t => ?_) x'
      have h4 : Tendsto (fun a => w (t + a)) (𝓝 0) (𝓝 (w (t + 0))) :=
        (w.continuous.comp (continuous_const.add continuous_id)).tendsto 0
      rw [add_zero] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    simpa [← map_add] using h2.add h3
  have h2 : Tendsto (fun a : ℝ => FloerAnalysis.fibreMul volume 2 (a⁻¹ • (T a - w)) x) (𝓝[≠] 0)
      (𝓝 (FloerAnalysis.fibreMul volume 2 w' x)) := by
    refine tendsto_fibreMul (C := ‖w'‖) ?_ (fun t => hasDerivAt_iff_tendsto_slope_zero.1 (hw t)) x
    filter_upwards [self_mem_nhdsWithin] with a ha t
    have h3 : ‖w (t + a) - w t‖ ≤ ‖w'‖ * ‖t + a - t‖ :=
      convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t _ => (hw t).hasDerivWithinAt) (fun t _ => w'.norm_coe_le_norm t) (mem_univ t)
          (mem_univ _)
    rw [add_sub_cancel_left] at h3
    change ‖a⁻¹ • (w (t + a) - w t)‖ ≤ _
    rwa [norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 ha), mul_comm]
  refine hasDerivAt_iff_tendsto_slope_zero.2 ((h1.add h2).congr fun a => ?_)
  rw [zero_add, cutPath_one, cutPath_one_fibreMul (w' := T a) fun _ => rfl, map_smul, map_smul,
    map_sub, map_sub, smul_apply, sub_apply, ← smul_add, sub_add_sub_cancel]

/-- **The rule of Leibniz.** -/
theorem IsTimeDeriv.cut {θ θ' : ℝ →ᵇ ℝ} (hθ : ∀ t, HasDerivAt θ (θ' t) t) (c : ℝ)
    (h : IsTimeDeriv x x') :
    IsTimeDeriv (cutPath θ c x) (cutPath θ c x' + cutPath θ' c x) := by
  let L := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] H →L[ℝ] H)
  have h1 (θ : ℝ →ᵇ ℝ) (x : SquarePaths H) : cutPath θ c x =
      FloerAnalysis.fibreMul volume 2 (L.compLeftContinuousBounded ℝ θ) (cutPath 1 c x) := by
    refine Lp.ext ?_
    filter_upwards [coeFn_cutPath θ c x, coeFn_fibreMul (L.compLeftContinuousBounded ℝ θ)
      (cutPath 1 c x), coeFn_cutPath_one c x] with t h1 h2 h3
    rw [h1, h2, h3]
    rfl
  rw [h1 θ x, h1 θ x', h1 θ' x]
  refine IsTimeDeriv.fibreMul (fun t => L.hasFDerivAt.comp_hasDerivAt t (hθ t))
    (h.map (A := cutPath 1 c) fun a x => ?_)
  rw [cutPath_one_add, cutPath_one_add, add_comm]

/-- Differentiable functions. -/
theorem isTimeDeriv_toLp {u u' : ℝ → H} {D : ℝ → ℝ} (hu : ∀ t, HasDerivAt u (u' t) t)
    (hD : MemLp D 2 volume) (h : ∀ t, ∀ s ∈ Icc (-1 : ℝ) 1, ‖u' (t + s)‖ ≤ D t)
    (hm : MemLp u 2 volume) (hm' : MemLp u' 2 volume) :
    IsTimeDeriv (hm.toLp u) (hm'.toLp u') := by
  refine hasDerivAt_iff_tendsto_slope_zero.2 ?_
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  have h1 (a : ℝ) : ⇑(a⁻¹ • (cutPath 1 (0 + a) (hm.toLp u) - cutPath 1 0 (hm.toLp u))) -
      ⇑(hm'.toLp u') =ᵐ[volume] fun t => a⁻¹ • (u (t + a) - u t) - u' t := by
    rw [zero_add, cutPath_one]
    filter_upwards [Lp.coeFn_smul a⁻¹ (cutPath 1 a (hm.toLp u) - hm.toLp u),
      Lp.coeFn_sub (cutPath 1 a (hm.toLp u)) (hm.toLp u), coeFn_cutPath_one a (hm.toLp u),
      hm.coeFn_toLp, hm'.coeFn_toLp, (measurePreserving_add_right (volume : Measure ℝ)
        a).quasiMeasurePreserving.ae hm.coeFn_toLp] with t h1 h2 h3 h4 h5 h6
    rw [Pi.sub_apply, h1, Pi.smul_apply, h2, Pi.sub_apply, h3, h4, h5, h6]
  refine (FloerAnalysis.GLUA.tendsto_eLpNorm_zero_of_dominated two_ne_zero (by simp)
    (hD.add hD) (.of_forall fun a =>
      ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)).congr (h1 a)) ?_
    (.of_forall fun t => ?_)).congr fun i => eLpNorm_congr_ae (h1 i).symm
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos)] with a ha ha'
    refine .of_forall fun t => ?_
    have h3 : ‖u (t + a) - u t‖ ≤ D t * ‖t + a - t‖ := by
      refine (convex_uIcc t (t + a)).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun t _ => (hu t).hasDerivWithinAt) (fun s hs => ?_) left_mem_uIcc right_mem_uIcc
      have h4 := h t (s - t) ?_
      · rwa [add_sub_cancel] at h4
      · rw [mem_uIcc] at hs
        constructor <;> rcases hs with hs | hs <;> linarith [ha'.1, ha'.2, hs.1, hs.2]
    rw [add_sub_cancel_left] at h3
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 ha), mul_comm]
      exact h3
    · simpa using h t 0 (by simp)
  · simpa using ((hasDerivAt_iff_tendsto_slope_zero.1 (hu t)).sub_const (u' t))

/-- Functions with compact support. -/
theorem isTimeDeriv_of_hasCompactSupport {u : ℝ → H} (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) (hm : MemLp u 2 volume) (hm' : MemLp (deriv u) 2 volume) :
    IsTimeDeriv (hm.toLp u) (hm'.toLp (deriv u)) := by
  obtain ⟨C, hC⟩ := (hu.continuous_deriv le_rfl).bounded_above_of_compact_support hc.deriv
  obtain ⟨R, hR⟩ := hc.deriv.isBounded.subset_closedBall 0
  refine isTimeDeriv_toLp (D := (Icc (-(R + 1)) (R + 1)).indicator fun _ => C)
    (fun t => (hu.differentiable one_ne_zero t).hasDerivAt)
    (memLp_indicator_const 2 measurableSet_Icc C (.inr (by simp))) (fun t s hs => ?_) hm hm'
  by_cases h : t + s ∈ tsupport (deriv u)
  · have h1 := abs_le.1 (mem_closedBall_zero_iff.1 (hR h))
    rw [indicator_of_mem (by constructor <;> linarith [hs.1, hs.2])]
    exact hC _
  · rw [image_eq_zero_of_notMem_tsupport h, norm_zero]
    exact indicator_nonneg (fun _ _ => (norm_nonneg _).trans (hC 0)) _

/-- Derivatives are weak derivatives. -/
private theorem IsTimeDeriv.integral_deriv_mul {x x' : SquarePaths ℝ} (h : IsTimeDeriv x x')
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    ∫ t, deriv ψ t * x t = -∫ t, ψ t * x' t := by
  have hm := hψ.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume) hψc
  have hm' := (hψ.continuous_deriv le_rfl).memLp_of_hasCompactSupport (p := 2) (μ := volume)
    hψc.deriv
  have h4 := (isTimeDeriv_of_hasCompactSupport hψ hψc hm hm').inner_add h
  rw [L2.inner_def, L2.inner_def, add_comm, ← eq_neg_iff_add_eq_zero] at h4
  refine Eq.trans (integral_congr_ae ?_) (h4.trans (congrArg Neg.neg (integral_congr_ae ?_)))
  · filter_upwards [hm'.coeFn_toLp] with t h5
    rw [h5]
    exact mul_comm _ _
  · filter_upwards [hm.coeFn_toLp] with t h5
    rw [h5]
    exact mul_comm _ _

/-- Square integrable functions on a bounded interval with bounded derivatives have limits. -/
private theorem exists_tendsto_of_isTimeDeriv {K : Set ℝ} (hK : IsCompact K)
    {x x' : ℕ → SquarePaths ℝ} {g : ℕ → ℝ → ℝ} (h : ∀ m, IsTimeDeriv (x m) (x' m))
    (hg : ∀ m, x m =ᵐ[volume] g m) (hgK : ∀ m, ∀ t ∉ K, g m t = 0) {C : ℝ≥0}
    (hC : ∀ m, ‖x m‖₊ ≤ C) (hC' : ∀ m, ‖x' m‖₊ ≤ C) :
    ∃ (φ : ℕ → ℕ) (y : SquarePaths ℝ), StrictMono φ ∧ Tendsto (fun m => x (φ m)) atTop (𝓝 y) := by
  have hm (m : ℕ) : MemLp (g m) 2 volume := (memLp_congr_ae (hg m)).1 (Lp.memLp _)
  have hder (m : ℕ) (_ : Unit) (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
      ∫ t, fderiv ℝ ψ t (Module.Basis.singleton Unit ℝ ()) * g m t = -∫ t, ψ t * x' m t := by
    rw [← (h m).integral_deriv_mul (hψ.of_le (by simp)) hψc]
    refine integral_congr_ae ?_
    filter_upwards [hg m] with t ht
    rw [ht, Module.Basis.singleton_apply, fderiv_apply_one_eq_deriv]
  obtain ⟨φ, hφ, hφc⟩ := Manifold.SobolevEmbedding.exists_subseq_cauchy_eLpNorm (μ := volume)
    (Module.Basis.singleton Unit ℝ) hK (G := fun m _ => x' m) hm hgK (fun m _ => Lp.memLp _)
    hder (A := C) (fun m => by
      rw [← eLpNorm_congr_ae (hg m), ← Lp.enorm_def]
      exact ENNReal.coe_le_coe.2 (hC m)) (fun m _ => by
      rw [← Lp.enorm_def]
      exact ENNReal.coe_le_coe.2 (hC' m))
  have h5 : CauchySeq fun m => x (φ m) := EMetric.cauchySeq_iff.2 fun ε hε => by
    obtain ⟨N, hN⟩ := hφc ε hε
    refine ⟨N, fun i hi j hj => ?_⟩
    rw [Lp.edist_def, eLpNorm_congr_ae ((hg (φ i)).sub (hg (φ j)))]
    exact hN i hi j hj
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete h5
  exact ⟨φ, y, hφ, hy⟩

open PropertyP in
/-- **The compactness of Rellich** on bounded intervals. -/
theorem mem_approximable_of_isTimeDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T T' : E →L[ℝ] SquarePaths ℝ} (h : ∀ x, IsTimeDeriv (T x) (T' x)) {θ : ℝ →ᵇ ℝ}
    (hθ : HasCompactSupport θ) : cutPath θ 0 ∘L T ∈ approximable E (SquarePaths ℝ) := by
  obtain ⟨χ, hχ, hχ1, hχc⟩ : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ t ∈ tsupport θ, χ t = 1) ∧
      HasCompactSupport χ := by
    obtain ⟨R, hR, hθR⟩ := hθ.isCompact.isBounded.subset_closedBall_lt 0 (0 : ℝ)
    let f : ContDiffBump (0 : ℝ) := ⟨R, R + 1, hR, lt_add_one R⟩
    exact ⟨f, f.contDiff, fun t ht => f.one_of_mem_closedBall (hθR ht), f.hasCompactSupport⟩
  obtain ⟨C, hC⟩ := hχ.continuous.bounded_above_of_compact_support hχc
  have hχ' : Continuous (deriv χ) := hχ.continuous_deriv (by simp)
  obtain ⟨C', hC'⟩ := hχ'.bounded_above_of_compact_support hχc.deriv
  let χ₀ : ℝ →ᵇ ℝ := .ofNormedAddCommGroup χ hχ.continuous _ hC
  let χ₁ : ℝ →ᵇ ℝ := .ofNormedAddCommGroup (deriv χ) hχ' _ hC'
  have hd (t : ℝ) : HasDerivAt χ₀ (χ₁ t) t := (hχ.differentiable (by simp) t).hasDerivAt
  let T₀ : E →L[ℝ] SquarePaths ℝ := cutPath χ₀ 0 ∘L T
  let T₁ : E →L[ℝ] SquarePaths ℝ := cutPath χ₀ 0 ∘L T' + cutPath χ₁ 0 ∘L T
  have h1 : cutPath θ 0 ∘L T = (cutPath θ 0 : SquarePaths ℝ →L[ℝ] SquarePaths ℝ) ∘L T₀ := by
    refine ContinuousLinearMap.ext fun x => (cutPath_cutPath (fun t => ?_) (add_zero 0) _).symm
    rw [add_zero]
    by_cases ht : t ∈ tsupport θ
    · rw [show χ₀ t = 1 from hχ1 t ht, mul_one]
    · rw [image_eq_zero_of_notMem_tsupport ht, zero_mul]
  rw [h1]
  refine comp_mem_approximable _ (mem_approximable_of_isCompactOperator
    (isCompactOperator_of_dense dense_univ fun u hu => ?_))
  have hle (S : E →L[ℝ] SquarePaths ℝ) (m : ℕ) : ‖S (u m)‖₊ ≤ ‖S‖₊ :=
    (S.le_opNNNorm (u m)).trans (mul_le_of_le_one_right' (hu m).2)
  refine exists_tendsto_of_isTimeDeriv hχc.isCompact (fun m => (h (u m)).cut hd 0)
    (g := fun m t => χ t * T (u m) t) (fun m => ?_) (fun m t ht => ?_) (C := ‖T₀‖₊ + ‖T₁‖₊)
    (fun m => (hle T₀ m).trans le_self_add) fun m => (hle T₁ m).trans le_add_self
  · filter_upwards [coeFn_cutPath χ₀ 0 (T (u m))] with t ht
    rw [ht, add_zero]
    rfl
  · rw [image_eq_zero_of_notMem_tsupport ht, zero_mul]

/-- Derivatives as integrals. -/
theorem isTimeDeriv_iff [CompleteSpace H] :
    IsTimeDeriv x x' ↔ ∀ c, cutPath 1 c x = x + ∫ s in (0 : ℝ)..c, cutPath 1 s x' := by
  have hc := continuous_cutPath_one x'
  have h1 (c : ℝ) : HasDerivAt (fun c => ∫ s in (0 : ℝ)..c, cutPath 1 s x') (cutPath 1 c x') c :=
    (hc.integral_hasStrictDerivAt 0 c).hasDerivAt
  constructor
  · intro h c
    have h2 (c : ℝ) := (h.hasDerivAt c).sub (h1 c)
    simp only [sub_self] at h2
    have h3 := is_const_of_deriv_eq_zero (fun c => (h2 c).differentiableAt)
      (fun c => (h2 c).deriv) c 0
    simp only [Pi.sub_apply, cutPath_one, intervalIntegral.integral_same, sub_zero] at h3
    exact sub_eq_iff_eq_add.1 h3
  · intro h
    have h2 := (h1 0).const_add x
    rw [cutPath_one] at h2
    exact h2.congr_of_eventuallyEq (.of_forall h)

/-- Limits of derivatives are derivatives. -/
theorem isClosed_timeGraph [CompleteSpace H] :
    IsClosed (timeGraph H : Set (SquarePaths H × SquarePaths H)) := by
  have h1 (c : ℝ) : Continuous fun x' : SquarePaths H => ∫ s in (0 : ℝ)..c, cutPath 1 s x' := by
    refine (LipschitzWith.of_dist_le_mul (K := ‖c‖₊) fun x y => ?_).continuous
    have hc (x : SquarePaths H) := (continuous_cutPath_one x).intervalIntegrable (μ := volume) 0 c
    rw [dist_eq_norm, dist_eq_norm, ← intervalIntegral.integral_sub (hc x) (hc y), mul_comm]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖x - y‖)
      fun s _ => ?_).trans_eq (by simp)
    rw [← map_sub]
    exact norm_cutPath_le (fun _ => by simp) _
  have h2 : (timeGraph H : Set (SquarePaths H × SquarePaths H)) =
      ⋂ c, {p | cutPath 1 c p.1 = p.1 + ∫ s in (0 : ℝ)..c, cutPath 1 s p.2} := by
    ext p
    rw [mem_iInter]
    exact isTimeDeriv_iff
  rw [h2]
  exact isClosed_iInter fun c => isClosed_eq ((cutPath 1 c).continuous.comp continuous_fst)
    (continuous_fst.add ((h1 c).comp continuous_snd))

end FurtherProofs.InstantonKnot
