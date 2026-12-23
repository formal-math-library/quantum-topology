/-
Operations on families of functions on a closed manifold that converge with all derivatives.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Families
import Canon.MonopoleFloer.Trajectory
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Smooth limits

On a closed manifold the functions `f t` tend to `g` with all derivatives when each derivative along
the frame converges in the space of continuous functions.

## Main results

* `FurtherProofs.MonopoleKnot.tendsSmoothly_iff`: convergence of the derivatives.
* `FurtherProofs.MonopoleKnot.tendsSmoothly_smul`: products with numbers that converge.
* `FurtherProofs.MonopoleKnot.tendsSmoothly_clm_apply`: images under a field of linear maps.
* `FurtherProofs.MonopoleKnot.tendsto_integral_inner`: scalar products.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory MonopoleFloer SeibergWitten Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

include he in
/-- The derivatives of a smooth function along the frame are smooth. -/
theorem contMDiff_iteratedFrameDeriv (w : List (Fin 3)) {f : Y → V}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f) : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ (iteratedFrameDeriv e w f) := by
  induction w with
  | nil => exact hf
  | cons i w ih => exact contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) ih

include he in
/-- The derivatives of a sum along the frame. -/
theorem iteratedFrameDeriv_add (w : List (Fin 3)) {f g : Y → V} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ g) :
    iteratedFrameDeriv e w (f + g) = iteratedFrameDeriv e w f + iteratedFrameDeriv e w g := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have h1 := (contMDiff_iteratedFrameDeriv he w hf).mdifferentiable (by simp)
    have h2 := (contMDiff_iteratedFrameDeriv he w hg).mdifferentiable (by simp)
    funext y
    exact (congrArg (fun h => frameDeriv e i h y) ih).trans (frameDeriv_fun_add e i (h1 y) (h2 y))

include he in
/-- The derivatives of a multiple along the frame. -/
theorem iteratedFrameDeriv_smul (w : List (Fin 3)) (r : ℝ) {f : Y → V}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f) :
    iteratedFrameDeriv e w (r • f) = r • iteratedFrameDeriv e w f := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have h1 := (contMDiff_iteratedFrameDeriv he w hf).mdifferentiable (by simp)
    funext y
    exact (congrArg (fun h => frameDeriv e i h y) ih).trans
      (frameDeriv_clm_apply e i (r • ContinuousLinearMap.id ℝ V) (h1 y))

/-- A derivative of a smooth function along the frame as a continuous function. -/
def jetMap (w : List (Fin 3)) {f : Y → V} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f) : C(Y, V) :=
  ⟨iteratedFrameDeriv e w f, (contMDiff_iteratedFrameDeriv he w hf).continuous⟩

variable [CompactSpace Y] {l : Filter ℝ} {f f' : ℝ → Y → V} {g g' : Y → V}
  (hf : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ (f t)) (hf' : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ (f' t))
  (hg : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ g) (hg' : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ g')

/-- **Smooth convergence is convergence of the derivatives** in the space of continuous
functions. -/
theorem tendsSmoothly_iff : TendsSmoothly e l f g ↔
    ∀ w, Tendsto (fun t => jetMap he w (hf t)) l (𝓝 (jetMap he w hg)) := by
  refine forall_congr' fun w => ?_
  rw [Metric.tendsto_nhds]
  refine forall₂_congr fun ε hε => eventually_congr (Eventually.of_forall fun t => ?_)
  rw [ContinuousMap.dist_lt_iff hε]
  exact forall_congr' fun y => by rw [dist_eq_norm]; rfl

include he hf hf' hg hg' in
/-- Sums converge smoothly. -/
theorem tendsSmoothly_add (h : TendsSmoothly e l f g) (h' : TendsSmoothly e l f' g') :
    TendsSmoothly e l (fun t => f t + f' t) (g + g') := by
  refine (tendsSmoothly_iff he (fun t => (hf t).add (hf' t)) (hg.add hg')).2 fun w => ?_
  have h1 := ((tendsSmoothly_iff he hf hg).1 h w).add ((tendsSmoothly_iff he hf' hg').1 h' w)
  have h2 : ∀ {a b : Y → V} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ a) (hb : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ b),
      jetMap he w (ha.add hb) = jetMap he w ha + jetMap he w hb := fun ha hb =>
    ContinuousMap.ext fun y => congrFun (iteratedFrameDeriv_add he w ha hb) y
  rw [h2 hg hg']
  exact h1.congr fun t => (h2 (hf t) (hf' t)).symm

include he hf hg in
/-- Products with numbers that converge converge smoothly. -/
theorem tendsSmoothly_smul {r : ℝ → ℝ} {r₀ : ℝ} (hr : Tendsto r l (𝓝 r₀))
    (h : TendsSmoothly e l f g) : TendsSmoothly e l (fun t => r t • f t) (r₀ • g) := by
  have hs : ∀ (r : ℝ) {a : Y → V}, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ a →
      ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ (r • a) := fun r a ha =>
    (r • ContinuousLinearMap.id ℝ V).contMDiff.comp ha
  refine (tendsSmoothly_iff he (fun t => hs (r t) (hf t)) (hs r₀ hg)).2 fun w => ?_
  have h1 := hr.smul ((tendsSmoothly_iff he hf hg).1 h w)
  have h2 : ∀ (r : ℝ) {a : Y → V} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ a),
      jetMap he w (hs r ha) = r • jetMap he w ha := fun r a ha =>
    ContinuousMap.ext fun y => congrFun (iteratedFrameDeriv_smul he w r ha) y
  rw [h2 r₀ hg]
  exact h1.congr fun t => (h2 (r t) (hf t)).symm

include he hf hg in
/-- Smooth convergence is preserved by a smooth field of linear maps. -/
theorem tendsSmoothly_clm_apply {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : Y → V →L[ℝ] W} (hA : ContMDiff (𝓡 3) 𝓘(ℝ, V →L[ℝ] W) ∞ A) (h : TendsSmoothly e l f g) :
    TendsSmoothly e l (fun t y => A y (f t y)) fun y => A y (g y) := by
  intro w
  induction w using List.reverseRecOn generalizing A f g with
  | nil =>
    intro ε hε
    obtain ⟨K, hK⟩ := (isCompact_univ (X := Y)).exists_bound_of_continuousOn
      hA.continuous.continuousOn
    filter_upwards [h [] (ε / (|K| + 1)) (by positivity)] with t ht y
    have h1 : ‖A y (f t y) - A y (g y)‖ ≤ |K| * ‖f t y - g y‖ := by
      rw [← map_sub]
      exact (A y).le_of_opNorm_le ((hK y (mem_univ y)).trans (le_abs_self K)) _
    have h2 : ‖f t y - g y‖ < ε / (|K| + 1) := ht y
    have h3 : |K| * ‖f t y - g y‖ ≤ |K| * (ε / (|K| + 1)) := by gcongr
    have h4 : |K| * (ε / (|K| + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    exact h1.trans_lt (h3.trans_lt h4)
  | append_singleton w i ih =>
    have hi := contMDiff_totalSpace_of_isLocalFrameOn he i
    have hAi := contMDiff_frameDeriv hi hA
    have hfi := fun t => contMDiff_frameDeriv hi (hf t)
    have hgi := contMDiff_frameDeriv hi hg
    have e1 : ∀ {U : Type _} [NormedAddCommGroup U] [NormedSpace ℝ U] (a : Y → U),
        iteratedFrameDeriv e (w ++ [i]) a = iteratedFrameDeriv e w (frameDeriv e i a) := fun a => by
      simp [iteratedFrameDeriv]
    have h' : TendsSmoothly e l (fun t => frameDeriv e i (f t)) (frameDeriv e i g) :=
      fun v ε hε => by simpa [iteratedFrameDeriv] using h (v ++ [i]) ε hε
    have hap : ∀ {B : Y → V →L[ℝ] W} {a : Y → V}, ContMDiff (𝓡 3) 𝓘(ℝ, V →L[ℝ] W) ∞ B →
        ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ a → ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ fun y => B y (a y) := fun hB ha =>
      contMDiff_bilin (ContinuousLinearMap.id ℝ (V →L[ℝ] W)) hB ha
    have e2 : ∀ {a : Y → V}, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ a →
        iteratedFrameDeriv e (w ++ [i]) (fun y => A y (a y)) =
          iteratedFrameDeriv e w (fun y => frameDeriv e i A y (a y)) +
            iteratedFrameDeriv e w (fun y => A y (frameDeriv e i a y)) := fun {a} ha => by
      rw [← iteratedFrameDeriv_add he w (hap hAi ha) (hap hA (contMDiff_frameDeriv hi ha))]
      refine (e1 _).trans (congrArg _ (funext fun y => ?_))
      exact frameDeriv_fun_bilin e i (ContinuousLinearMap.id ℝ (V →L[ℝ] W))
        (hA.mdifferentiable (by simp) y) (ha.mdifferentiable (by simp) y)
    intro ε hε
    filter_upwards [ih hf hg hAi h (ε / 2) (half_pos hε), ih hfi hgi hA h' (ε / 2) (half_pos hε)]
      with t h1 h2 y
    rw [e2 (hf t), e2 hg, Pi.add_apply, Pi.add_apply, add_sub_add_comm]
    exact (norm_add_le _ _).trans_lt (by linarith [h1 y, h2 y])

/-- Smooth convergence gives convergence at each point. -/
theorem tendsto_of_tendsSmoothly {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {f : ℝ → Y → V} {g : Y → V} (h : TendsSmoothly e l f g) (y : Y) :
    Tendsto (fun t => f t y) l (𝓝 (g y)) :=
  Metric.tendsto_nhds.2 fun ε hε => (h [] ε hε).mono fun t ht => by
    rw [dist_eq_norm]
    exact ht y

variable [MeasurableSpace Y] [BorelSpace Y]

include he in
/-- Scalar products of families that converge smoothly converge. -/
theorem tendsto_integral_inner {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [l.IsCountablyGenerated] {f f' : ℝ → Y → W} {g g' : Y → W} (hf : ∀ t, Continuous (f t))
    (hf' : ∀ t, Continuous (f' t)) (hg : Continuous g) (hg' : Continuous g')
    (h : TendsSmoothly e l f g) (h' : TendsSmoothly e l f' g') :
    Tendsto (fun t => ∫ y, ⟪f t y, f' t y⟫ ∂frameVolume e) l
      (𝓝 (∫ y, ⟪g y, g' y⟫ ∂frameVolume e)) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  obtain ⟨K, hK⟩ := (isCompact_univ (X := Y)).exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨K', hK'⟩ := (isCompact_univ (X := Y)).exists_bound_of_continuousOn hg'.continuousOn
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (K + 1) * (K' + 1))
    (Eventually.of_forall fun t => ((hf t).inner (hf' t)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) |>.aestronglyMeasurable) ?_ (integrable_const _)
    (ae_of_all _ fun y => (tendsto_of_tendsSmoothly h y).inner (tendsto_of_tendsSmoothly h' y))
  filter_upwards [h [] 1 one_pos, h' [] 1 one_pos] with t ht ht'
  refine ae_of_all _ fun y => (norm_inner_le_norm _ _).trans ?_
  have h1 : ‖f t y‖ ≤ K + 1 := by
    have h2 : ‖f t y - g y‖ < 1 := ht y
    linarith [norm_le_norm_sub_add (f t y) (g y), hK y (mem_univ y)]
  have h2 : ‖f' t y‖ ≤ K' + 1 := by
    have h2 : ‖f' t y - g' y‖ < 1 := ht' y
    linarith [norm_le_norm_sub_add (f' t y) (g' y), hK' y (mem_univ y)]
  exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)

end FurtherProofs.MonopoleKnot
