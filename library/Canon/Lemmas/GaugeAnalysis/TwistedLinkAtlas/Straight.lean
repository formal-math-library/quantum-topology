/-
Charts in which a link is a line run at unit speed.
-/
import Canon.AlgebraicTopology.InstantonFloer.Singular.Category
import Canon.Lemmas.GaugeAnalysis.TwistedLinkAtlas.Positive
import Canon.Lemmas.Manifold.CurvePairChart
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.CircleVelocity

/-!
# Straight charts of a link

A smooth link in an oriented three-manifold is covered by periodic curves, and near each of its
points a positive chart makes it the first axis, each curve running along it at unit speed.  So
the change between two such charts fixes the first basis vector at the points of the axis.

## Main results

* `GaugeAnalysis.TwistedLinkAtlas.exists_straightCharts`: straight charts exist.
* `GaugeAnalysis.TwistedLinkAtlas.IsStraightChart.fderiv_change_axis`: their changes.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb

noncomputable section

namespace GaugeAnalysis.TwistedLinkAtlas

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord 3) Y] [IsManifold (𝓡 3) ∞ Y]

/-- A positive chart in which the set `K` is the first axis and the curves `γ` run along it at
unit speed, and whose target has with each point its projection to the axis. -/
structure IsStraightChart (o : Manifold.Orientation (𝓡 3) Y) (K : Set Y) {ι : Type}
    (γ : ι → ℝ → Y) (φ : OpenPartialHomeomorph Y (Coord 3)) : Prop extends IsPosChart o φ where
  /-- The set is the axis. -/
  mem_iff : ∀ y ∈ φ.source, y ∈ K ↔ φ y 1 = 0 ∧ φ y 2 = 0
  /-- The target contains the projections of its points to the axis. -/
  axis_mem : ∀ r ∈ φ.target, EuclideanSpace.single 0 (r 0) ∈ φ.target
  /-- The curves have unit speed. -/
  speed : ∀ c s, γ c s ∈ φ.source → ∃ b : ℝ, ∀ᶠ s' in 𝓝 s,
    γ c s' ∈ φ.source ∧ φ (γ c s') = EuclideanSpace.single 0 (s' + b)

variable {o : Manifold.Orientation (𝓡 3) Y}

/-- On the axis the change between two straight charts fixes the first basis vector. -/
theorem IsStraightChart.fderiv_change_axis {K : Set Y} {ι : Type} {γ : ι → ℝ → Y}
    (hcov : ∀ p ∈ K, ∃ c s, γ c s = p) {φ φ' : OpenPartialHomeomorph Y (Coord 3)}
    (h : IsStraightChart o K γ φ) (h' : IsStraightChart o K γ φ') {r : Coord 3}
    (hr : r ∈ φ.target) (hr' : φ.symm r ∈ φ'.source) (h1 : r 1 = 0) (h2 : r 2 = 0) :
    fderiv ℝ (φ' ∘ φ.symm) r (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by
  obtain ⟨c, s, hs⟩ : ∃ c s, γ c s = φ.symm r := hcov _ <| by
    rw [h.mem_iff _ (φ.map_target hr), φ.right_inv hr]
    exact ⟨h1, h2⟩
  obtain ⟨b, hb⟩ := h.speed c s (hs ▸ φ.map_target hr)
  obtain ⟨b', hb'⟩ := h'.speed c s (hs ▸ hr')
  have hbr : EuclideanSpace.single 0 (s + b) = r := by
    rw [← hb.self_of_nhds.2, hs, φ.right_inv hr]
  let l : ℝ → Coord 3 := fun t => (t + b) • EuclideanSpace.single 0 1
  have hl : ∀ t, l t = EuclideanSpace.single 0 (t + b) := fun t => by ext k; simp [l]
  have hld : HasDerivAt l (EuclideanSpace.single 0 1) s := by
    simpa [l] using ((hasDerivAt_id s).add_const b).smul_const
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  let l' : ℝ → Coord 3 := fun t => (t + b') • EuclideanSpace.single 0 1
  have hld' : HasDerivAt l' (EuclideanSpace.single 0 1) s := by
    simpa [l'] using ((hasDerivAt_id s).add_const b').smul_const
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have hev : (φ' ∘ φ.symm) ∘ l =ᶠ[𝓝 s] l' := by
    filter_upwards [hb, hb'] with t ht ht'
    show φ' (φ.symm (l t)) = l' t
    rw [hl, ← ht.2, φ.left_inv ht.1, ht'.2]
    ext k
    simp [l']
  have hO : IsOpen (φ.target ∩ φ.symm ⁻¹' φ'.source) :=
    φ.isOpen_inter_preimage_symm φ'.open_source
  have hT : ContDiffOn ℝ ∞ (φ' ∘ φ.symm) (φ.target ∩ φ.symm ⁻¹' φ'.source) :=
    contMDiffOn_iff_contDiffOn.1
      (h'.smooth.comp (h.smooth_symm.mono inter_subset_left) fun q hq => hq.2)
  have hd := ((hT.differentiableOn (by simp)).differentiableAt
    (hO.mem_nhds ⟨hr, hr'⟩)).hasFDerivAt
  rw [← hbr, ← hl] at hd ⊢
  exact ((hd.comp_hasDerivAt s hld).congr_of_eventuallyEq hev.symm).unique hld'

/-- A smooth link has straight charts at all its points. -/
theorem exists_straightCharts [T2Space Y] {K : Set Y} (hK : InstantonFloer.IsSmoothLink K) :
    ∃ (n : ℕ) (γ : Fin n → ℝ → Y), (∀ p ∈ K, ∃ c s, γ c s = p) ∧
      ∀ p ∈ K, ∃ φ, IsStraightChart o K γ φ ∧ p ∈ φ.source := by
  obtain ⟨n, e, he, hd, hU⟩ := hK
  let γ : Fin n → ℝ → Y := fun c => e c ∘ Circle.exp
  have hcov : ∀ p ∈ K, ∃ c s, γ c s = p := by
    intro p hp
    obtain ⟨c, z, rfl⟩ := mem_iUnion.1 (hU ▸ hp : p ∈ ⋃ i, range (e i))
    exact ⟨c, Complex.arg z, congrArg (e c) (Circle.exp_arg z)⟩
  refine ⟨n, γ, hcov, fun p hp => ?_⟩
  obtain ⟨c, t₀, rfl⟩ := hcov p hp
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (γ c) := (he c).contMDiff.comp contMDiff_circleExp
  have hv : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (γ c) t₀ ≠ 0 := by
    intro h0
    have h1 := mfderiv_comp (g := e c) t₀ (((he c).contMDiff).mdifferentiable (by simp) _)
      (Manifold.mdifferentiableAt_circleExp t₀)
    rw [show mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (e c ∘ Circle.exp) t₀ = 0 from h0] at h1
    apply Manifold.circleExpVelocity_ne_zero t₀
    exact (he c).isImmersion.injective_mfderiv (by simp) _
      ((DFunLike.congr_fun h1 (1 : ℝ)).symm.trans
        (map_zero (mfderiv (𝓡 1) (𝓡 3) (e c) (Circle.exp t₀))).symm)
  obtain ⟨φ₀, hφ₀, hp₀, hφ₀0, δ₀, hδ₀, hline⟩ := Manifold.exists_chart_curve hγ hv
  obtain ⟨φ, hφ, hpφ, hsub, u, hu⟩ := exists_isPosChart (o := o)
    (contMDiffOn_of_mem_maximalAtlas hφ₀) (contMDiffOn_symm_of_mem_maximalAtlas hφ₀) hp₀ 2
  obtain ⟨δ₁, hδ₁, hsrc⟩ : ∃ δ₁ > (0 : ℝ), ∀ r : ℝ, |r| < δ₁ → γ c (t₀ + r) ∈ φ.source := by
    have hmem : (fun r : ℝ => γ c (t₀ + r)) ⁻¹' φ.source ∈ 𝓝 (0 : ℝ) :=
      ((φ.open_source.preimage (hγ.continuous.comp (by fun_prop)))).mem_nhds (by
        simpa using hpφ)
    obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.1 hmem
    exact ⟨δ, hδ, fun r hr => hδs (by simpa using hr)⟩
  let δ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  have haxis : ∀ r : ℝ, |r| < δ → γ c (t₀ + r) ∈ φ.source ∧
      φ (γ c (t₀ + r)) = EuclideanSpace.single 0 r := fun r hr => by
    have h1 := hsrc r (hr.trans_le (min_le_right _ _))
    refine ⟨h1, ?_⟩
    rw [hu _ h1, (hline r (hr.trans_le (min_le_left _ _))).2]
    ext k
    fin_cases k <;> simp [signAct]
  -- a neighbourhood that meets the link only in the short arc
  obtain ⟨W₀, hW₀, hW₀V⟩ := (he c).isEmbedding.isInducing.isOpen_iff.1
    (isLocalHomeomorph_circleExp.isOpenMap _ (isOpen_Ioo (a := t₀ - δ) (b := t₀ + δ)))
  let others : Set Y := ⋃ c' : {c' : Fin n // c' ≠ c}, range (e c'.1)
  have hoc : IsClosed others := isClosed_iUnion_of_finite fun c' =>
    (isCompact_range (he c'.1).isEmbedding.continuous).isClosed
  let S : Set Y := φ.source ∩ (W₀ \ others) ∩ (φ.source ∩ φ ⁻¹' {r : Coord 3 | |r 0| < δ})
  have hS : IsOpen S := (φ.open_source.inter (hW₀.sdiff hoc)).inter
    (φ.isOpen_inter_preimage
      (isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (0 : Fin 3)).continuous)
        continuous_const))
  let φ₁ := φ.restrOpen S hS
  let P : Coord 3 → Coord 3 := fun r => EuclideanSpace.single 0 (r 0)
  have hP : Continuous P := by
    have : P = fun r : Coord 3 => r 0 • EuclideanSpace.single 0 1 := by
      funext r
      ext k
      simp [P]
    rw [this]
    fun_prop
  let S' : Set Y := φ₁.source ∩ φ₁ ⁻¹' (P ⁻¹' φ₁.target)
  have hS' : IsOpen S' := φ₁.isOpen_inter_preimage (φ₁.open_target.preimage hP)
  have key : ∀ y ∈ φ₁.source, ∀ c' s, γ c' s = y →
      ∃ k : ℤ, c' = c ∧ |s - t₀ - k * (2 * Real.pi)| < δ := by
    intro y hy c' s hs
    have hc : c' = c := by
      by_contra hne
      exact hy.2.1.2.2 (mem_iUnion.2 ⟨⟨c', hne⟩, Circle.exp s, hs⟩)
    subst hc
    have hz : Circle.exp s ∈ Circle.exp '' Ioo (t₀ - δ) (t₀ + δ) := by
      rw [← hW₀V]
      show e c' (Circle.exp s) ∈ W₀
      rw [show e c' (Circle.exp s) = y from hs]
      exact hy.2.1.2.1
    obtain ⟨r, hr, hrs⟩ := hz
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 hrs.symm
    refine ⟨k, rfl, ?_⟩
    rw [abs_lt]
    constructor <;> linarith [hr.1, hr.2]
  have hper : ∀ (k : ℤ) s, γ c s = γ c (t₀ + (s - t₀ - k * (2 * Real.pi))) := fun k s =>
    congrArg (e c) (Circle.exp_eq_exp.2 ⟨k, by ring⟩)
  have hp1 : γ c t₀ ∈ φ₁.source := by
    have h0 := (haxis 0 (by simpa using hδ))
    rw [add_zero] at h0
    refine ⟨h0.1, ⟨h0.1, ?_, ?_⟩, h0.1, ?_⟩
    · show Circle.exp t₀ ∈ e c ⁻¹' W₀
      rw [hW₀V]
      exact mem_image_of_mem _ ⟨by linarith, by linarith⟩
    · intro ho
      obtain ⟨c', hc'⟩ := mem_iUnion.1 ho
      exact disjoint_left.1 (hd c'.2) hc' ⟨Circle.exp t₀, rfl⟩
    · show |φ (γ c t₀) 0| < δ
      rw [h0.2]
      simpa using hδ
  refine ⟨φ₁.restrOpen S' hS', ⟨(hφ.restr hS).restr hS', fun y hy => ?_, fun r hr => ?_,
    fun c' s hs => ?_⟩, hp1, hp1, ?_⟩
  · show y ∈ K ↔ φ y 1 = 0 ∧ φ y 2 = 0
    constructor
    · intro hyK
      obtain ⟨c', s, hs⟩ := hcov y hyK
      obtain ⟨k, rfl, hk⟩ := key y hy.1 c' s hs
      rw [← hs, hper k s, (haxis _ hk).2]
      simp
    · rintro ⟨h1, h2⟩
      have h0 : |φ y 0| < δ := hy.1.2.2.2
      have heq : φ (γ c (t₀ + φ y 0)) = φ y := by
        rw [(haxis _ h0).2]
        ext k
        fin_cases k <;> simp [h1, h2]
      rw [← φ.injOn (haxis _ h0).1 hy.1.1 heq, ← hU]
      exact mem_iUnion.2 ⟨c, Circle.exp _, rfl⟩
  · have hr1 : r ∈ φ₁.target := hr.1
    have hP1 : P r ∈ φ₁.target := by
      have h2 : φ₁ (φ₁.symm r) ∈ P ⁻¹' φ₁.target := hr.2.2
      rwa [φ₁.right_inv hr1] at h2
    refine ⟨hP1, φ₁.map_target hP1, ?_⟩
    show φ₁ (φ₁.symm (P r)) ∈ P ⁻¹' φ₁.target
    rw [φ₁.right_inv hP1]
    simpa [P] using hP1
  · obtain ⟨k, rfl, hk⟩ := key _ hs.1 c' s rfl
    refine ⟨-t₀ - k * (2 * Real.pi), ?_⟩
    have hcont : ContinuousAt (fun s' => s' - t₀ - (k : ℝ) * (2 * Real.pi)) s := by fun_prop
    filter_upwards [((φ₁.restrOpen S' hS').open_source.preimage hγ.continuous).mem_nhds hs,
      (continuous_abs.continuousAt.comp hcont).eventually_lt continuousAt_const hk] with s' h1 h2
    refine ⟨h1, ?_⟩
    show φ (γ c' s') = _
    rw [hper k s', (haxis _ h2).2]
    congr 1
    ring
  · show φ₁ (γ c t₀) ∈ P ⁻¹' φ₁.target
    have h0 := (haxis 0 (by simpa using hδ))
    rw [add_zero] at h0
    have e0 : P (φ₁ (γ c t₀)) = φ₁ (γ c t₀) := by
      show P (φ (γ c t₀)) = φ (γ c t₀)
      rw [h0.2]
      simp [P]
    rw [mem_preimage, e0]
    exact φ₁.map_source hp1

end GaugeAnalysis.TwistedLinkAtlas

end
