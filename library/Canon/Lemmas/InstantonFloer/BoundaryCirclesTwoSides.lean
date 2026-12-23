/-
The circles along which a surface with boundary meets a surface have two sides in it.
-/
import Canon.InstantonFloer.OmegaOne
import Canon.Lemmas.InstantonFloer.HemisphereRegluedCover
import Canon.Lemmas.Manifold.ImmersionCriterion
import Mathlib.Analysis.Convex.Topology
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# The circles `∂ω` have two sides in `Σ`

For a compact surface with boundary `ω` and a surface `Σ` embedded in a 4-manifold, with `∂ω` on
`Σ`, the circles `∂ω` are near each of their points the first axis in a chart of `Σ`: in a chart of
`ω` the boundary is a line, read in a chart of `Σ` it is a curve with velocity not zero, since
`ω` is immersed, and such a curve is straightened by the inverse function theorem.  So the cut of
the cover of sheet labellings has two sides.

## Main results

* `SingularInstanton.MeetsAlongBoundary.hasTwoSides`: the circles `∂ω` have two sides in `Σ`.
-/

open Filter Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace SingularInstanton

/-- Near a point at which a chart carries a subset onto the first axis, the subset has two
sides. -/
theorem exists_sides_of_chart {S : Type} [TopologicalSpace S] {C : Set S}
    (Θ : OpenPartialHomeomorph S (ℝ × ℝ)) {c : S} (hc : c ∈ Θ.source)
    (hC : ∀ᶠ z in 𝓝 c, z ∈ C ↔ (Θ z).2 = 0) {N : Set S} (hN : N ∈ 𝓝 c) :
    ∃ U ⊆ N, IsOpen U ∧ c ∈ U ∧ ∃ A B : Set S, IsOpen A ∧ IsOpen B ∧ IsPreconnected A ∧
      IsPreconnected B ∧ Disjoint A B ∧ U \ C = A ∪ B ∧ U ∩ C ⊆ closure A ∩ closure B := by
  have hn : Θ.symm ⁻¹' (N ∩ {z | z ∈ C ↔ (Θ z).2 = 0}) ∈ 𝓝 (Θ c) :=
    (Θ.symm.continuousAt (Θ.map_source hc)).preimage_mem_nhds
      (by rw [Θ.left_inv hc]; exact inter_mem hN hC)
  obtain ⟨ε, hε, hball⟩ :=
    Metric.mem_nhds_iff.1 (inter_mem hn (Θ.open_target.mem_nhds (Θ.map_source hc)))
  set P := Metric.ball (Θ c) ε with hP
  have hPT : P ⊆ Θ.target := fun p hp => (hball hp).2
  have hiff : ∀ p ∈ P, (Θ.symm p ∈ C ↔ p.2 = 0) := fun p hp => by
    have h : Θ.symm p ∈ C ↔ (Θ (Θ.symm p)).2 = 0 := (hball hp).1.2
    rwa [Θ.right_inv (hPT hp)] at h
  set A := P ∩ {p : ℝ × ℝ | 0 < p.2} with hA
  set B := P ∩ {p : ℝ × ℝ | p.2 < 0} with hB
  have hopen : ∀ {Q : Set (ℝ × ℝ)}, IsOpen Q → Q ⊆ P → IsOpen (Θ.symm '' Q) := fun hQ hQP =>
    Θ.isOpen_image_symm_of_subset_target hQ (hQP.trans hPT)
  have hAo : IsOpen A := Metric.isOpen_ball.inter (isOpen_lt continuous_const continuous_snd)
  have hBo : IsOpen B := Metric.isOpen_ball.inter (isOpen_lt continuous_snd continuous_const)
  have hAc : IsPreconnected A :=
    ((convex_ball _ ε).inter
      (convex_halfSpace_gt (LinearMap.snd ℝ ℝ ℝ).isLinear 0)).isPreconnected
  have hBc : IsPreconnected B :=
    ((convex_ball _ ε).inter
      (convex_halfSpace_lt (LinearMap.snd ℝ ℝ ℝ).isLinear 0)).isPreconnected
  refine ⟨Θ.symm '' P, image_subset_iff.2 fun p hp => (hball hp).1.1,
    hopen Metric.isOpen_ball Subset.rfl, ⟨Θ c, Metric.mem_ball_self hε, Θ.left_inv hc⟩,
    Θ.symm '' A, Θ.symm '' B, hopen hAo inter_subset_left, hopen hBo inter_subset_left,
    hAc.image _ (Θ.continuousOn_symm.mono (inter_subset_left.trans hPT)),
    hBc.image _ (Θ.continuousOn_symm.mono (inter_subset_left.trans hPT)), ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
    have h : q = p := Θ.symm.injOn (hPT hq.1) (hPT hp.1) hqp
    subst h
    exact lt_asymm (show 0 < q.2 from hp.2) (show q.2 < 0 from hq.2)
  · ext z
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hz⟩
      rcases lt_or_gt_of_ne (fun h => hz ((hiff p hp).2 h)) with h | h
      · exact Or.inr ⟨p, ⟨hp, h⟩, rfl⟩
      · exact Or.inl ⟨p, ⟨hp, h⟩, rfl⟩
    · rintro (⟨p, ⟨hp, h⟩, rfl⟩ | ⟨p, ⟨hp, h⟩, rfl⟩)
      · exact ⟨⟨p, hp, rfl⟩, fun hz => (show 0 < p.2 from h).ne' ((hiff p hp).1 hz)⟩
      · exact ⟨⟨p, hp, rfl⟩, fun hz => (show p.2 < 0 from h).ne ((hiff p hp).1 hz)⟩
  · rintro _ ⟨⟨p, hp, rfl⟩, hz⟩
    have hp0 : p.2 = 0 := (hiff p hp).1 hz
    have hcl : ∀ (T : Set ℝ), (0 : ℝ) ∈ closure T →
        p ∈ closure (P ∩ {q : ℝ × ℝ | q.2 ∈ T}) := fun T hT => by
      refine Metric.isOpen_ball.inter_closure ⟨hp, ?_⟩
      have : {q : ℝ × ℝ | q.2 ∈ T} = univ ×ˢ T := by ext q; simp
      rw [this, closure_prod_eq, closure_univ]
      exact ⟨mem_univ _, hp0 ▸ hT⟩
    have hcont : ∀ Q ⊆ P, p ∈ closure Q → Θ.symm p ∈ closure (Θ.symm '' Q) := fun Q hQ h =>
      ((Θ.continuousOn_symm p (hPT hp)).mono (hQ.trans hPT)).mem_closure_image h
    exact ⟨hcont A inter_subset_left (hcl (Ioi 0) (by simp)),
      hcont B inter_subset_left (hcl (Iio 0) (by simp))⟩

variable {X F W : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [IsManifold (𝓡 4) ∞ X] [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 2) W]
  [IsManifold (𝓡∂ 2) ∞ W] [CompactSpace W] {j : F → X} {e : W → X}

/-- The point `(0, t)` of the edge of the half plane. -/
def edgePoint (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  t • EuclideanSpace.single 1 1

/-- The coordinates of a point of the edge. -/
theorem edgePoint_apply (t : ℝ) : edgePoint t 0 = 0 ∧ edgePoint t 1 = t := by
  simp [edgePoint]

/-- A point of the plane with first coordinate zero is a point of the edge. -/
theorem edgePoint_eq {u : EuclideanSpace ℝ (Fin 2)} (hu : u 0 = 0) : edgePoint (u 1) = u := by
  ext i
  fin_cases i <;> simp [edgePoint, hu]

omit [CompactSpace W] in
/-- In the chart at `x` of the surface with boundary, the boundary is the edge. -/
theorem mem_boundary_iff_extChartAt {x w : W} (hw : w ∈ (extChartAt (𝓡∂ 2) x).source) :
    w ∈ (𝓡∂ 2).boundary W ↔ extChartAt (𝓡∂ 2) x w 0 = 0 := by
  have hsrc : w ∈ (chartAt (EuclideanHalfSpace 2) x).source := by
    rwa [extChartAt_source] at hw
  have hmem : extChartAt (𝓡∂ 2) x w ∈ range (𝓡∂ 2) :=
    extChartAt_target_subset_range x ((extChartAt (𝓡∂ 2) x).map_source hw)
  rw [range_modelWithCornersEuclideanHalfSpace] at hmem
  have hiff : (𝓡∂ 2).IsInteriorPoint w ↔
      extChartAt (𝓡∂ 2) x w ∈ interior (extChartAt (𝓡∂ 2) x).target :=
    (𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas (EuclideanHalfSpace 2) x) hsrc
  constructor
  · intro hb
    by_contra h0
    have hpos : extChartAt (𝓡∂ 2) x w ∈ interior (range (𝓡∂ 2)) := by
      rw [interior_range_modelWithCornersEuclideanHalfSpace]
      exact lt_of_le_of_ne hmem (Ne.symm h0)
    have hint : (𝓡∂ 2).IsInteriorPoint w := hiff.2
      ((chartAt (EuclideanHalfSpace 2) x).mem_interior_extend_target
        ((chartAt (EuclideanHalfSpace 2) x).map_source hsrc) hpos)
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint w).1 hint hb
  · intro h0
    by_contra hb
    have hint := hiff.1 (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint w).2 hb)
    have hpos : extChartAt (𝓡∂ 2) x w ∈ interior (range (𝓡∂ 2)) :=
      interior_mono (extChartAt_target_subset_range x) hint
    rw [interior_range_modelWithCornersEuclideanHalfSpace] at hpos
    exact (show 0 < extChartAt (𝓡∂ 2) x w 0 from hpos).ne' h0

omit [CompactSpace W] in
/-- The edge of the chart at a boundary point parametrises the boundary near it. -/
theorem eventually_edgePoint_mem {x : W} (hx : x ∈ (𝓡∂ 2).boundary W) :
    edgePoint (extChartAt (𝓡∂ 2) x x 1) = extChartAt (𝓡∂ 2) x x ∧
      ∀ᶠ t in 𝓝 (extChartAt (𝓡∂ 2) x x 1), edgePoint t ∈ (extChartAt (𝓡∂ 2) x).target := by
  have h0 := edgePoint_eq ((mem_boundary_iff_extChartAt (mem_extChartAt_source x)).1 hx)
  refine ⟨h0, ?_⟩
  have hline : Continuous edgePoint := continuous_id.smul continuous_const
  have hto : Tendsto edgePoint (𝓝 (extChartAt (𝓡∂ 2) x x 1))
      (𝓝[range (𝓡∂ 2)] extChartAt (𝓡∂ 2) x x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => ?_⟩
    · have h := hline.tendsto (extChartAt (𝓡∂ 2) x x 1)
      rwa [h0] at h
    · rw [range_modelWithCornersEuclideanHalfSpace]
      exact (edgePoint_apply t).1.ge
  exact hto (extChartAt_target_mem_nhdsWithin x)

namespace MeetsAlongBoundary

/-- Near a point of `∂ω` a chart of `Σ` carries `∂ω` onto the first axis. -/
theorem exists_chart (hω : MeetsAlongBoundary j e) {x : W} (hx : x ∈ (𝓡∂ 2).boundary W) {y : F}
    (hy : j y = e x) :
    ∃ Θ : OpenPartialHomeomorph F (ℝ × ℝ), y ∈ Θ.source ∧ (Θ y).2 = 0 ∧
      ∀ᶠ z in 𝓝 y, j z ∈ e '' (𝓡∂ 2).boundary W ↔ (Θ z).2 = 0 := by
  set φ := extChartAt (𝓡∂ 2) x with hφ
  set a := φ x 1 with ha
  obtain ⟨hline0, hT⟩ := eventually_edgePoint_mem hx
  obtain ⟨T, hTsub, hTo, haT⟩ := mem_nhds_iff.1 hT
  have hba : φ.symm (edgePoint a) = x := by rw [hline0]; exact extChartAt_to_inv x
  set b : ℝ → W := fun t => φ.symm (edgePoint t) with hb
  have hbb : ∀ t ∈ T, b t ∈ (𝓡∂ 2).boundary W := fun t ht => by
    rw [mem_boundary_iff_extChartAt (φ.map_target (hTsub ht)), φ.right_inv (hTsub ht)]
    exact (edgePoint_apply t).1
  have hbsm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ b T :=
    (contMDiffOn_extChartAt_symm x).comp
      (contDiff_id.smul contDiff_const).contMDiff.contMDiffOn fun t ht => hTsub ht
  have heb : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 4) ∞ (e ∘ b) T :=
    hω.embedding.contMDiff.comp_contMDiffOn hbsm
  -- the chart of `Σ` at `y` in which `j` is linear, and the curve read in it
  have hj := hω.surface.isImmersion.isImmersionAt y
  set σ := hj.domChart with hσ
  set ψ := hj.codChart with hψ
  set γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => (hj.equiv.symm (ψ (e (b t)))).1 with hγ
  have hψy : e x ∈ ψ.source := hy ▸ hj.mem_codChart_source
  obtain ⟨V, hVo, hV⟩ := hω.surface.isEmbedding.isInducing.isOpen_iff.1 σ.open_source
  have hyV : e x ∈ V := by
    have : y ∈ j ⁻¹' V := hV ▸ hj.mem_domChart_source
    exact hy ▸ this
  have hebc : ContinuousAt (e ∘ b) a := (heb.contMDiffAt (hTo.mem_nhds haT)).continuousAt
  have hU' : T ∩ (e ∘ b) ⁻¹' (ψ.source ∩ V) ∈ 𝓝 a := inter_mem (hTo.mem_nhds haT)
    (hebc.preimage_mem_nhds (by
      show ψ.source ∩ V ∈ 𝓝 (e (φ.symm (edgePoint a)))
      rw [hba]
      exact (ψ.open_source.inter hVo).mem_nhds ⟨hψy, hyV⟩))
  obtain ⟨U, hUsub, hUo, haU⟩ := mem_nhds_iff.1 hU'
  -- on `U` the boundary point lies on `Σ`, over the point `γ t` of the chart
  have hγU : ∀ t ∈ U, ∃ z ∈ σ.source, j z = e (b t) ∧ σ z = γ t ∧
      ψ (e (b t)) = hj.equiv (γ t, 0) := fun t ht => by
    obtain ⟨z, hz⟩ := hω.boundary_subset ⟨b t, hbb t (hUsub ht).1, rfl⟩
    have hzs : z ∈ σ.source := by
      rw [← hV]
      show j z ∈ V
      rw [hz]
      exact (hUsub ht).2.2
    have hw : ψ (j z) = hj.equiv (σ z, 0) := by
      have h := hj.writtenInCharts ((σ.extend (𝓡 2)).map_source (by
        rw [σ.extend_source]; exact hzs))
      simp only [Function.comp_apply] at h
      rw [← hσ, ← hψ, (σ.extend (𝓡 2)).left_inv (by rw [σ.extend_source]; exact hzs)] at h
      simpa using h
    have hγt : σ z = γ t := by
      show _ = (hj.equiv.symm (ψ (e (b t)))).1
      rw [← hz, hw, ContinuousLinearEquiv.symm_apply_apply]
    exact ⟨z, hzs, hz, hγt, by rw [← hz, hw, hγt]⟩
  have hγsm : ContDiffOn ℝ ∞ γ U := by
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 4) ∞ (ψ ∘ e ∘ b) U :=
      (contMDiffOn_of_mem_maximalAtlas hj.codChart_mem_maximalAtlas).comp
        (heb.mono fun t ht => (hUsub ht).1) fun t ht => (hUsub ht).2.1
    exact contDiff_fst.comp_contDiffOn
      (hj.equiv.symm.contDiff.comp_contDiffOn (contMDiffOn_iff_contDiffOn.1 h1))
  -- the velocity is not zero: the parameter is recovered from the point of `X`
  have hγd : fderiv ℝ γ a (1 : ℝ) ≠ 0 := by
    intro h0
    have hd : HasDerivAt γ 0 a := by
      have := ((hγsm.contDiffAt (hUo.mem_nhds haU)).differentiableAt (by simp)).hasFDerivAt
        |>.hasDerivAt
      rwa [h0] at this
    have he := hω.embedding.isImmersion.isImmersionAt x
    set σ' := he.domChart.extend (𝓡∂ 2) with hσ'
    set ψ' := he.codChart with hψ'
    set p₀ : EuclideanSpace ℝ (Fin 4) := ψ (e x) with hp₀
    set G : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 2) :=
      fun p => (he.equiv.symm (ψ' (ψ.symm p))).1 with hG
    have hp₀' : hj.equiv (γ a, 0) = p₀ := by
      obtain ⟨z, -, -, -, h⟩ := hγU a haU
      rw [← h]
      show ψ (e (φ.symm (edgePoint a))) = _
      rw [hba]
    have hGd : DifferentiableAt ℝ G p₀ := by
      have h1 : ContMDiffAt (𝓡 4) (𝓡 4) ∞ ψ.symm p₀ :=
        (contMDiffOn_symm_of_mem_maximalAtlas hj.codChart_mem_maximalAtlas).contMDiffAt
          (ψ.open_target.mem_nhds (ψ.map_source hψy))
      have h2 : ContMDiffAt (𝓡 4) (𝓡 4) ∞ ψ' (ψ.symm p₀) := by
        rw [hp₀, ψ.left_inv hψy]
        exact contMDiffAt_of_mem_maximalAtlas he.codChart_mem_maximalAtlas
          he.mem_codChart_source
      exact (contDiff_fst.contDiffAt.comp p₀ (he.equiv.symm.contDiff.contDiffAt.comp p₀
        (contMDiffAt_iff_contDiffAt.1 (h2.comp p₀ h1)))).differentiableAt (by simp)
    set q : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => G (hj.equiv (γ t, 0)) with hq
    have hqd : HasDerivAt q 0 a := by
      have h1 : HasDerivAt (fun t => hj.equiv (γ t, (0 : hj.complement))) 0 a := by
        have h0' : HasDerivAt (fun t => (γ t, (0 : hj.complement))) ((0, 0) : _ × _) a :=
          hd.prodMk (hasDerivAt_const a (0 : hj.complement))
        have := hj.equiv.hasFDerivAt.comp_hasDerivAt a h0'
        exact this.congr_deriv (map_zero hj.equiv)
      have h2 := (hp₀'.symm ▸ hGd).hasFDerivAt.comp_hasDerivAt a h1
      exact h2.congr_deriv (map_zero _)
    -- `q t` is the point `b t` in the chart of the immersion `e`
    have hev : ∀ᶠ t in 𝓝 a, q t = σ' (b t) ∧ b t ∈ he.domChart.source := by
      have hbc : ContinuousAt b a := (hbsm.contMDiffAt (hTo.mem_nhds haT)).continuousAt
      filter_upwards [hUo.mem_nhds haU, hbc.preimage_mem_nhds
        (show he.domChart.source ∈ 𝓝 (φ.symm (edgePoint a)) by
          rw [hba]; exact he.domChart.open_source.mem_nhds he.mem_domChart_source)] with t ht hs
      refine ⟨?_, hs⟩
      obtain ⟨z, -, -, -, h⟩ := hγU t ht
      show (he.equiv.symm (ψ' (ψ.symm (hj.equiv (γ t, 0))))).1 = _
      rw [← h, ψ.left_inv (show e (b t) ∈ ψ.source from (hUsub ht).2.1)]
      have hw := he.writtenInCharts ((he.domChart.extend (𝓡∂ 2)).map_source (by
        rw [he.domChart.extend_source]; exact hs))
      have hw' : ψ' (e (b t)) = he.equiv (σ' (b t), 0) := by
        simp only [Function.comp_apply] at hw
        rw [(he.domChart.extend (𝓡∂ 2)).left_inv
          (by rw [he.domChart.extend_source]; exact hs)] at hw
        exact hw
      rw [hw', ContinuousLinearEquiv.symm_apply_apply]
    set r := (𝓡∂ 2).extendCoordChange he.domChart (chartAt (EuclideanHalfSpace 2) x) with hr
    have hxs : x ∈ he.domChart.source := he.mem_domChart_source
    have hqa : q a = σ' x := by
      rw [hev.self_of_nhds.1]
      show σ' (φ.symm (edgePoint a)) = _
      rw [hba]
    have hrd : DifferentiableWithinAt ℝ r (range (𝓡∂ 2)) (q a) := hqa ▸
      (((𝓡∂ 2).contDiffWithinAt_extendCoordChange' (n := ∞) he.domChart_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas x) hxs
        (mem_chart_source _ x)).differentiableWithinAt (by simp))
    have hrange : ∀ᶠ t in 𝓝 a, q t ∈ range (𝓡∂ 2) := hev.mono fun t ht => by
      rw [ht.1]
      exact mem_range_self _
    have hcomp : HasDerivAt (fun t => r (q t) 1) 0 a := by
      have h1 := hrd.hasFDerivWithinAt.comp_hasDerivWithinAt a
        (hqd.hasDerivWithinAt (s := q ⁻¹' range (𝓡∂ 2))) fun t ht => ht
      have h2 : HasDerivAt (r ∘ q) 0 a := by
        simpa using h1.hasDerivAt hrange
      exact ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
        |>.comp_hasDerivAt a h2).congr_deriv (map_zero _)
    have hid : (fun t => r (q t) 1) =ᶠ[𝓝 a] fun t => t := by
      filter_upwards [hev, hTo.mem_nhds haT] with t ht htT
      show r (q t) 1 = t
      rw [ht.1]
      show φ (σ'.symm (σ' (b t))) 1 = t
      rw [σ'.left_inv (by rw [he.domChart.extend_source]; exact ht.2)]
      show φ (φ.symm (edgePoint t)) 1 = t
      rw [φ.right_inv (hTsub htT)]
      exact (edgePoint_apply t).2
    exact one_ne_zero ((hid.hasDerivAt_iff.2 (hasDerivAt_id a)).unique hcomp)
  -- straightening
  have hinj : Function.Injective (fderiv ℝ γ a) := by
    intro s t hst
    by_contra hne
    refine hγd ?_
    have h : (s - t) • fderiv ℝ γ a 1 = 0 := by
      rw [← map_smul, smul_eq_mul, mul_one, map_sub, hst, sub_self]
    exact (smul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hne)
  obtain ⟨q, hq, L, Θ₀, V₁, hV₁o, haV₁, hV₁U, -, -, hΘ₀⟩ :=
    Manifold.exists_straightening (n := ∞) (by simp) hUo haU hγsm hinj
  have hrank : Module.finrank ℝ q = Module.finrank ℝ ℝ := by
    have h := LinearEquiv.finrank_eq L.toLinearEquiv
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self] at h
    rw [Module.finrank_self]
    omega
  let K : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
    L.symm.trans ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
      (ContinuousLinearEquiv.ofFinrankEq hrank))
  let Θ : OpenPartialHomeomorph F (ℝ × ℝ) :=
    (σ.trans Θ₀).trans K.toHomeomorph.toOpenPartialHomeomorph
  have hΘ : ∀ z, Θ z = K (Θ₀ (σ z)) := fun z => rfl
  have hsrc : ∀ z, z ∈ Θ.source ↔ z ∈ σ.source ∧ σ z ∈ Θ₀.source := fun z => by simp [Θ]
  have hK : ∀ t, K (L (t, 0)) = (t, 0) := fun t => by simp [K]
  have hcurve : ∀ t ∈ V₁, ∀ z ∈ σ.source, σ z = γ t → z ∈ Θ.source ∧ Θ z = (t, 0) :=
    fun t ht z hz hzt => ⟨(hsrc z).2 ⟨hz, hzt ▸ (hΘ₀ t ht).1⟩,
      by rw [hΘ, hzt, (hΘ₀ t ht).2, hK]⟩
  have hya : y ∈ Θ.source ∧ Θ y = (a, 0) := by
    obtain ⟨z, hzs, hz, hzt, -⟩ := hγU a haU
    have hzy : z = y := hω.surface.isEmbedding.injective (by
      rw [hz, hy]
      show e (φ.symm (edgePoint a)) = e x
      rw [hba])
    exact hcurve a haV₁ y (hzy ▸ hzs) (hzy ▸ hzt)
  refine ⟨Θ, hya.1, by rw [hya.2], ?_⟩
  -- boundary points near `x` have their parameter in `V₁`
  obtain ⟨V', hV'o, hV'⟩ := hω.embedding.isEmbedding.isInducing.isOpen_iff.1
    (isOpen_extChartAt_preimage (I := 𝓡∂ 2) x
      (hV₁o.preimage ((continuous_apply (1 : Fin 2)).comp
        (PiLp.continuous_ofLp 2 fun _ : Fin 2 => ℝ))))
  have hxV' : j y ∈ V' := by
    have : x ∈ e ⁻¹' V' := by
      rw [hV']
      exact ⟨mem_chart_source _ x, haV₁⟩
    exact hy ▸ this
  filter_upwards [Θ.open_source.mem_nhds hya.1,
    hω.surface.contMDiff.continuous.continuousAt.preimage_mem_nhds (hV'o.mem_nhds hxV'),
    (continuous_fst.continuousAt.comp (Θ.continuousAt hya.1)).preimage_mem_nhds
      (show V₁ ∈ 𝓝 (Θ y).1 by rw [hya.2]; exact hV₁o.mem_nhds haV₁)] with z hzΘ hzV' hz1
  constructor
  · rintro ⟨w, hwb, hwz⟩
    have hw : w ∈ e ⁻¹' V' := by
      show e w ∈ V'
      rw [hwz]
      exact hzV'
    rw [hV'] at hw
    set t := φ w 1 with ht
    have hbt : b t = w := by
      show φ.symm (edgePoint (φ w 1)) = w
      have hws : w ∈ φ.source := by rw [extChartAt_source]; exact hw.1
      rw [edgePoint_eq ((mem_boundary_iff_extChartAt hws).1 hwb), φ.left_inv hws]
    have htV : t ∈ V₁ := hw.2
    obtain ⟨z', hz's, hz', hz't, -⟩ := hγU t (hV₁U htV)
    have hzz : z' = z := hω.surface.isEmbedding.injective (by rw [hz', hbt, hwz])
    rw [(hcurve t htV z (hzz ▸ hz's) (hzz ▸ hz't)).2]
  · intro h0
    set t := (Θ z).1 with ht
    have htV : t ∈ V₁ := hz1
    obtain ⟨z', hz's, hz', hz't, -⟩ := hγU t (hV₁U htV)
    obtain ⟨hz'Θ, hz'eq⟩ := hcurve t htV z' hz's hz't
    have hzz : z' = z := Θ.injOn hz'Θ hzΘ (hz'eq.trans (Prod.ext rfl h0.symm))
    exact ⟨b t, hbb t (hUsub (hV₁U htV)).1, by rw [← hz', hzz]⟩

/-- The circles `∂ω` have two sides in `Σ`. -/
theorem hasTwoSides (hω : MeetsAlongBoundary j e) : HasTwoSides (boundaryCircles j e) := by
  set φ := hω.surface.isEmbedding.toHomeomorph with hφ
  have hD : HasTwoSides (j ⁻¹' (e '' (𝓡∂ 2).boundary W)) := by
    intro c hc N hN
    obtain ⟨x, hx, hxc⟩ := hc
    obtain ⟨Θ, h1, -, h3⟩ := hω.exists_chart hx hxc.symm
    exact exists_sides_of_chart Θ h1 h3 hN
  have heq : boundaryCircles j e = φ.symm ⁻¹' (j ⁻¹' (e '' (𝓡∂ 2).boundary W)) := by
    ext s
    have hs : (φ (φ.symm s) : X) = s := congrArg Subtype.val (φ.apply_symm_apply s)
    show (s : X) ∈ e '' (𝓡∂ 2).boundary W ↔ j (φ.symm s) ∈ e '' (𝓡∂ 2).boundary W
    rw [show j (φ.symm s) = (s : X) from hs]
  rw [heq]
  exact hD.preimage φ.symm

end MeetsAlongBoundary

end SingularInstanton
