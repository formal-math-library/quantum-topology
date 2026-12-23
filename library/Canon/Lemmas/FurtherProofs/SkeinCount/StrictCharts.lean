/-
Strict differentiability of maps of manifolds with boundary, read in charts.
-/
import Canon.Lemmas.Manifold.BoundaryLevelSet
import Canon.Manifold.Intersection

/-!
# Strict differentiability in charts

A continuously differentiable map of manifolds, possibly with boundary, is strictly differentiable
in the charts at a point, boundary points included.  So a pair of points with one image at which the
differentials of two maps are independent is isolated among such pairs.

## Main results

* `Manifold.isLittleO_extChartAt`: strict differentiability in charts.
* `Manifold.eventually_eq_of_injective_sumDeriv`: such a pair of points is isolated.
* `Manifold.exists_tendsto_boundary`: points near the boundary are pushed to it.
-/

open scoped Manifold Topology ContDiff
open Set Filter Function Asymptotics Metric

noncomputable section

namespace Manifold

/-- On a convex set a continuously differentiable map is strictly differentiable. -/
theorem isLittleO_sub_sub {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : V → W} {s : Set V} {x : V} (hs : Convex ℝ s)
    (hx : x ∈ s) (hud : UniqueDiffWithinAt ℝ s x) (hf : ContDiffWithinAt ℝ 1 f s x)
    {A : V →L[ℝ] W} (hA : HasFDerivWithinAt f A s x) :
    (fun p : V × V => f p.1 - f p.2 - A (p.1 - p.2)) =o[𝓝[s] x ×ˢ 𝓝[s] x]
      fun p => p.1 - p.2 := by
  obtain ⟨u, hu, -, -, f', hf', hf'c⟩ :=
    (contDiffWithinAt_succ_iff_hasFDerivWithinAt' (n := 0) (by simp)).1 (by simpa using hf)
  rw [insert_eq_of_mem hx] at hu
  have hf'A : f' x = A := hud.eq (hf' x (mem_of_mem_nhdsWithin hx hu)) hA
  rw [isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
    (inter_mem (hf'c.continuousWithinAt.eventually (closedBall_mem_nhds (f' x) hc)) hu)
  have hmem : ball x δ ∩ s ∈ 𝓝[s] x :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hδ)) self_mem_nhdsWithin
  filter_upwards [prod_mem_prod hmem hmem] with p hp
  refine ((convex_ball x δ).inter hs).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z hz => (hf' z (hball hz).2).mono inter_subset_right) (fun z hz => ?_) hp.2 hp.1
  rw [← hf'A, ← dist_eq_norm]
  exact (hball hz).1

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

/-- A continuously differentiable map of manifolds is strictly differentiable in charts. -/
theorem isLittleO_extChartAt {f : A → N} {a₀ : A} {y₀ : N} (hf : ContMDiffAt IA IN 1 f a₀)
    (hy : f a₀ = y₀) :
    (fun p : A × A => extChartAt IN y₀ (f p.1) - extChartAt IN y₀ (f p.2) -
      (show EA →L[ℝ] EN from mfderiv IA IN f a₀) (extChartAt IA a₀ p.1 - extChartAt IA a₀ p.2))
      =o[𝓝 a₀ ×ˢ 𝓝 a₀] fun p => extChartAt IA a₀ p.1 - extChartAt IA a₀ p.2 := by
  subst hy
  have hα : Tendsto (extChartAt IA a₀) (𝓝 a₀) (𝓝[range IA] (extChartAt IA a₀ a₀)) :=
    tendsto_nhdsWithin_iff.2 ⟨continuousAt_extChartAt a₀, Eventually.of_forall fun _ =>
      mem_range_self _⟩
  have h := (isLittleO_sub_sub IA.convex_range (mem_range_self _)
    (IA.uniqueDiffOn.uniqueDiffWithinAt (mem_range_self _)) (contMDiffAt_iff.1 hf).2
    (hf.mdifferentiableAt one_ne_zero).hasMFDerivAt.2).comp_tendsto (hα.prodMap hα)
  refine h.congr' ?_ EventuallyEq.rfl
  have hs : ∀ᶠ a in 𝓝 a₀, (extChartAt IA a₀).symm (extChartAt IA a₀ a) = a :=
    eventually_of_mem (extChartAt_source_mem_nhds a₀) fun a ha => (extChartAt IA a₀).left_inv ha
  filter_upwards [hs.prod_mk hs] with p hp
  simp only [comp_apply, Prod.map_fst, Prod.map_snd, hp.1, hp.2]

/-- A function whose image under an injective linear map is small compared with it vanishes
eventually. -/
theorem eventually_eq_zero_of_isLittleO {V W ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {T : V →ₗ[ℝ] W}
    (hT : LinearMap.ker T = ⊥) {l : Filter ι} {x : ι → V} (h : (fun a => T (x a)) =o[l] x) :
    ∀ᶠ a in l, x a = 0 := by
  obtain ⟨K, -, hK⟩ := T.exists_antilipschitzWith hT
  have h1 : x =O[l] fun a => T (x a) :=
    IsBigO.of_bound K (Eventually.of_forall fun a => by simpa using hK.le_mul_dist (x a) 0)
  filter_upwards [(h1.trans_isLittleO h).def (half_pos one_pos)] with a ha
  exact norm_le_zero_iff.1 (by linarith)

/-- A pair of points with one image at which the differentials are independent is isolated among
such pairs. -/
theorem eventually_eq_of_injective_sumDeriv [FiniteDimensional ℝ EA]
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] {f : A → N} {g : B → N} {a₀ : A} {b₀ : B}
    (hf : ContMDiffAt IA IN 1 f a₀) (hg : ContMDiffAt IB IN 1 g b₀) (h : f a₀ = g b₀)
    (hinj : Injective (sumDeriv IA IB IN f g a₀ b₀)) :
    ∀ᶠ x in 𝓝 (a₀, b₀), f x.1 = g x.2 → x = (a₀, b₀) := by
  set α := extChartAt IA a₀
  set β := extChartAt IB b₀
  let ξ : A × B → EA × EB := fun x => (α x.1 - α a₀, β b₀ - β x.2)
  have o₁ := (isLittleO_extChartAt hf rfl).comp_tendsto
    ((continuous_fst.tendsto (a₀, b₀)).prodMk (tendsto_const_nhds (x := a₀)))
  have o₂ := (isLittleO_extChartAt hg h.symm).comp_tendsto
    ((tendsto_const_nhds (x := b₀)).prodMk (continuous_snd.tendsto (a₀, b₀)))
  have b₁ : (fun x : A × B => α x.1 - α a₀) =O[𝓝 (a₀, b₀)] ξ :=
    isBigO_of_le _ fun x => norm_fst_le (ξ x)
  have b₂ : (fun x : A × B => β b₀ - β x.2) =O[𝓝 (a₀, b₀)] ξ :=
    isBigO_of_le _ fun x => norm_snd_le (ξ x)
  have hξ : (fun x => sumDeriv IA IB IN f g a₀ b₀ (ξ x))
      =o[𝓝 (a₀, b₀) ⊓ 𝓟 {x | f x.1 = g x.2}] ξ := by
    refine (((o₁.trans_isBigO b₁).add (o₂.trans_isBigO b₂)).neg_left.mono inf_le_left).congr' ?_
      EventuallyEq.rfl
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with x hx
    simp only [comp_apply, show f x.1 = g x.2 from hx, h]
    change -(_ - (show EA →L[ℝ] EN from mfderiv IA IN f a₀) (α x.1 - α a₀) +
      (_ - (show EB →L[ℝ] EN from mfderiv IB IN g b₀) (β b₀ - β x.2))) =
        (show EA →L[ℝ] EN from mfderiv IA IN f a₀) (α x.1 - α a₀) +
          (show EB →L[ℝ] EN from mfderiv IB IN g b₀) (β b₀ - β x.2)
    abel
  filter_upwards [eventually_inf_principal.1 (eventually_eq_zero_of_isLittleO
      (LinearMap.ker_eq_bot.2 hinj) hξ),
    prod_mem_nhds (extChartAt_source_mem_nhds (I := IA) a₀)
      (extChartAt_source_mem_nhds (I := IB) b₀)] with x hx hs hx'
  have h0 := hx hx'
  exact Prod.ext (α.injOn hs.1 (mem_extChartAt_source a₀) (sub_eq_zero.1 (congrArg Prod.fst h0)))
    (β.injOn hs.2 (mem_extChartAt_source b₀) (sub_eq_zero.1 (congrArg Prod.snd h0)).symm)

/-- Near a boundary point the points of a manifold can be pushed to the boundary along a vector `e`
that points into the manifold. -/
theorem exists_tendsto_boundary {n : ℕ} [NeZero n] {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace n) W] [IsManifold (𝓡∂ n) ∞ W] {w₀ : W}
    (hw₀ : w₀ ∈ (𝓡∂ n).boundary W) {e : EuclideanSpace ℝ (Fin n)} (he : e 0 = 1) :
    ∃ π : W → W, Tendsto π (𝓝 w₀) (𝓝 w₀) ∧ ∀ᶠ w in 𝓝 w₀, π w ∈ (𝓡∂ n).boundary W ∧
      extChartAt (𝓡∂ n) w₀ w - extChartAt (𝓡∂ n) w₀ (π w) = extChartAt (𝓡∂ n) w₀ w 0 • e := by
  set β := extChartAt (𝓡∂ n) w₀ with hβ
  have hβ0 : β w₀ 0 = 0 :=
    (HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero (mem_chart_source _ w₀)).1 hw₀
  let z : W → EuclideanSpace ℝ (Fin n) := fun w => β w - β w 0 • e
  have hz0 : ∀ w, z w 0 = 0 := fun w => by simp [z, he]
  have hz : Tendsto z (𝓝 w₀) (𝓝[range (𝓡∂ n)] (β w₀)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun w => ?_⟩
    · have h1 : Continuous fun x : EuclideanSpace ℝ (Fin n) => x - x 0 • e := by fun_prop
      have h2 := (h1.tendsto (β w₀)).comp (continuousAt_extChartAt (I := 𝓡∂ n) w₀).tendsto
      rw [hβ0, zero_smul, sub_zero] at h2
      exact h2
    · rw [range_modelWithCornersEuclideanHalfSpace]
      exact (hz0 w).ge
  refine ⟨fun w => β.symm (z w), ?_, ?_⟩
  · have := ((continuousAt_extChartAt_symm (I := 𝓡∂ n) w₀).tendsto.mono_left
      nhdsWithin_le_nhds).comp hz
    rwa [β.left_inv (mem_extChartAt_source w₀)] at this
  · filter_upwards [hz.eventually (extChartAt_target_mem_nhdsWithin w₀)] with w hw
    refine ⟨(HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero (x := w₀)
      (by rw [← extChartAt_source (𝓡∂ n)]; exact β.map_target hw)).2 ?_, ?_⟩
    · rw [← hβ, β.right_inv hw, hz0]
    · rw [β.right_inv hw, sub_sub_cancel]

/-- Points of an embedded manifold near one of its points come from points near that one. -/
theorem exists_tendsto_lift {ι Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {f : Y → Z}
    (hf : Topology.IsEmbedding f) {l : Filter ι} {g : ι → Z} {y₀ : Y}
    (hg : ∀ᶠ a in l, g a ∈ range f) (h : Tendsto g l (𝓝 (f y₀))) :
    ∃ y : ι → Y, Tendsto y l (𝓝 y₀) ∧ ∀ᶠ a in l, f (y a) = g a := by
  have := Nonempty.intro y₀
  refine ⟨fun a => invFun f (g a), ?_, hg.mono fun a ha => invFun_eq ha⟩
  rw [hf.isInducing.tendsto_nhds_iff]
  exact h.congr' (hg.mono fun a ha => (invFun_eq ha).symm)

end Manifold
