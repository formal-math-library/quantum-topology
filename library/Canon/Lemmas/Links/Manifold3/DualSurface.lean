/-
A criterion for dual surfaces: labellings of the universal cover by vertices.
-/
import Canon.Lemmas.Covering.UniversalCoverPaths
import Canon.Lemmas.Geometry.Hyperbolic.Graph.MetricGraphGeodesic
import Canon.Lemmas.TopManifold.LocalConnectivity
import Canon.Manifold3.TreeAction
import Canon.Published.Manifold3.DualSurface
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Dual surfaces and labellings by vertices

A surface in a 3-manifold is dual to an action of the fundamental group on a graph when an
equivariant map from the universal cover to the graph crosses the midpoints of the edges exactly
over the surface. Such a map can be replaced by the vertex nearest to the image of a point: a
labelling of the points off the preimage of the surface by vertices.

## Main results

* `Published.Manifold3.IsDualLabelling T ρ S f`: `f` labels the points off the preimage of `S` by
  vertices, equivariantly and locally constantly, and the two sides of `S` by the ends of an edge.
* `Published.Manifold3.isDualSurface_iff_exists_isDualLabelling`: a properly embedded two-sided
  surface in a connected 3-manifold is dual to the action exactly when there is such a labelling.
-/

namespace Published.Manifold3

open Filter Topology UniversalCover Set
open scoped unitInterval Manifold

variable {M V : Type*} [TopologicalSpace M] {x₀ : M}

/-- A labelling `f` of the universal cover of `M` by vertices of the graph `T` is *dual* to the
subset `S` of `M`, for an action `ρ` of the fundamental group of `M` on `T`, when it is
equivariant and locally constant off the preimage of `S`, and when the labels near every point
over `S` are the two ends of an edge, each of which occurs in every neighbourhood.  The labels of
the points over `S` are not used. -/
structure IsDualLabelling (T : SimpleGraph V) (ρ : FundamentalGroup.Concat M x₀ →* (T ≃g T))
    (S : Set M) (f : UniversalCover M x₀ → V) : Prop where
  /-- A loop put in front of a path moves the label. -/
  map_loopTrans : ∀ (g : FundamentalGroup.Concat M x₀) (z : UniversalCover M x₀), z.proj ∉ S →
    f (z.loopTrans g) = ρ g (f z)
  /-- The label is locally constant off the preimage of the surface. -/
  eventually_eq : ∀ z, z.proj ∉ S → ∀ᶠ y in 𝓝 z, f y = f z
  /-- The two sides of the surface are labelled by the two ends of an edge. -/
  exists_edge : ∀ z, z.proj ∈ S → ∃ e ∈ T.edgeSet,
    (∀ᶠ y in 𝓝 z, y.proj ∉ S → f y ∈ e) ∧ ∀ v ∈ e, ∃ᶠ y in 𝓝 z, y.proj ∉ S ∧ f y = v

section Cover

/-- A path in a connected 3-manifold lifts to the universal cover, from every point over its
start; the lift ends at the class of the path put behind the class that it starts from. -/
theorem exists_lift [ConnectedSpace M] (hM : TopManifold.IsTopologicalManifold 3 M) {a b : M}
    (c : Path.Homotopic.Quotient x₀ a) (γ : Path a b) :
    ∃ Γ : C(I, UniversalCover M x₀), (∀ t, (Γ t).proj = γ t) ∧ Γ 0 = ⟨a, c⟩ ∧
      Γ 1 = ⟨b, c.trans (Path.Homotopic.Quotient.mk γ)⟩ := by
  have := hM.pathConnectedSpace
  have := hM.locallyPathConnectedSpace
  have hX := hM.semilocallySimplyConnected
  have cov := UniversalCover.isCoveringMap_proj (x₀ := x₀) hX
  exact ⟨cov.liftPath γ ⟨a, c⟩ γ.source,
    fun t => congr_fun (cov.liftPath_lifts γ ⟨a, c⟩ γ.source) t,
    cov.liftPath_zero γ ⟨a, c⟩ γ.source,
    UniversalCover.monodromy_proj hX c (Path.Homotopic.Quotient.mk γ)⟩

/-- Putting a loop in front is a continuous map of the universal cover of a connected 3-manifold.
-/
theorem continuous_loopTrans [ConnectedSpace M] (hM : TopManifold.IsTopologicalManifold 3 M)
    (g : FundamentalGroup.Concat M x₀) :
    Continuous (loopTrans g : UniversalCover M x₀ → UniversalCover M x₀) := by
  have := hM.pathConnectedSpace
  have := hM.locallyPathConnectedSpace
  let _ := UniversalCover.mulAction x₀
  exact (isQuotientCoveringMap_proj (x₀ := x₀)
    hM.semilocallySimplyConnected).continuous_const_smul g

/-- The inverse loop undoes a loop. -/
theorem loopTrans_inv_loopTrans (g : FundamentalGroup.Concat M x₀) (z : UniversalCover M x₀) :
    (z.loopTrans g).loopTrans g⁻¹ = z := by
  let _ := UniversalCover.mulAction x₀
  exact inv_smul_smul g z

/-- A loop at the end of a path, put behind it, has the effect of the conjugate loop at the base
point put in front of it. -/
theorem trans_eq_loopTrans {a : M} (p : Path x₀ a) (ℓ : Path a a) :
    (⟨a, (Path.Homotopic.Quotient.mk p).trans (Path.Homotopic.Quotient.mk ℓ)⟩ :
      UniversalCover M x₀) =
      loopTrans (MulOpposite.op (_root_.Manifold3.conjLoop p ℓ))
        ⟨a, Path.Homotopic.Quotient.mk p⟩ := by
  refine congrArg (Sigma.mk a) ?_
  change _ = (Path.Homotopic.Quotient.mk ((p.trans ℓ).trans p.symm)).trans
    (Path.Homotopic.Quotient.mk p)
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

end Cover

section Labelling

variable {T : SimpleGraph V} {ρ : FundamentalGroup.Concat M x₀ →* (T ≃g T)} {S : Set M}
  {f : UniversalCover M x₀ → V}

/-- The label does not change along a path that avoids the surface. -/
theorem label_eq_of_path (h : IsDualLabelling T ρ S f) (Γ : C(I, UniversalCover M x₀))
    (hΓ : ∀ t, (Γ t).proj ∉ S) : f (Γ 1) = f (Γ 0) := by
  have h1 : IsLocallyConstant fun t => f (Γ t) := IsLocallyConstant.iff_eventually_eq _ |>.2
    fun t => (Γ.continuous.tendsto t).eventually (h.eventually_eq _ (hΓ t))
  exact h1.apply_eq_of_preconnectedSpace 1 0

/-- The edge `e` labels the point `z`: the labels near `z` off the surface are the ends of `e`,
and both occur. -/
def IsEdgeAt (S : Set M) (f : UniversalCover M x₀ → V) (z : UniversalCover M x₀) (e : Sym2 V) :
    Prop :=
  (∀ᶠ y in 𝓝 z, y.proj ∉ S → f y ∈ e) ∧ ∀ v ∈ e, ∃ᶠ y in 𝓝 z, y.proj ∉ S ∧ f y = v

/-- Nearby points of the surface have the same edge. -/
theorem eventually_isEdgeAt_eq {z : UniversalCover M x₀} {e : Sym2 V} (he : IsEdgeAt S f z e) :
    ∀ᶠ y in 𝓝 z, ∀ e' : Sym2 V, ¬ e'.IsDiag → IsEdgeAt S f y e' → e' = e := by
  filter_upwards [eventually_eventually_nhds.2 he.1] with y hy e' hd he'
  have h1 : ∀ v ∈ e', v ∈ e := by
    intro v hv
    obtain ⟨w, hw, hwS, rfl⟩ := (hy.and_frequently (he'.2 v hv)).exists
    exact hw hwS
  induction e' using Sym2.ind with
  | _ v w =>
    exact Sym2.eq_of_ne_mem hd (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
      (h1 _ (Sym2.mem_mk_left _ _)) (h1 _ (Sym2.mem_mk_right _ _))

end Labelling

section Edges

variable {T : SimpleGraph V} {ρ : FundamentalGroup.Concat M x₀ →* (T ≃g T)} {S : Set M}
  {f : UniversalCover M x₀ → V}

/-- The edges of the surface are equivariant. -/
theorem IsEdgeAt.loopTrans [ConnectedSpace M] (hM : TopManifold.IsTopologicalManifold 3 M)
    (h : IsDualLabelling T ρ S f) {z : UniversalCover M x₀} {e : Sym2 V} (he : IsEdgeAt S f z e)
    (g : FundamentalGroup.Concat M x₀) : IsEdgeAt S f (z.loopTrans g) (e.map (ρ g)) := by
  have hc : Tendsto (UniversalCover.loopTrans g⁻¹) (𝓝 (z.loopTrans g)) (𝓝 z) := by
    have h1 := (continuous_loopTrans hM g⁻¹).tendsto (z.loopTrans g)
    rwa [loopTrans_inv_loopTrans] at h1
  have hc' := (continuous_loopTrans hM g).tendsto z
  have hinv : ∀ y : UniversalCover M x₀, (y.loopTrans g⁻¹).loopTrans g = y := fun y => by
    have h1 := loopTrans_inv_loopTrans g⁻¹ y
    rwa [inv_inv] at h1
  refine ⟨?_, fun v hv => ?_⟩
  · filter_upwards [hc.eventually he.1] with y hy hyS
    rw [← hinv y, h.map_loopTrans g (y.loopTrans g⁻¹) hyS]
    exact Sym2.mem_map.2 ⟨_, hy hyS, rfl⟩
  · obtain ⟨w, hw, rfl⟩ := Sym2.mem_map.1 hv
    refine hc'.frequently ((he.2 w hw).mono fun y hy => ⟨hy.1, ?_⟩)
    rw [h.map_loopTrans _ _ hy.1, hy.2]

/-- Along a path in the surface the edge does not change. -/
theorem edge_eq_of_path (h : IsDualLabelling T ρ S f) (Γ : C(I, UniversalCover M x₀))
    (hΓ : ∀ t, (Γ t).proj ∈ S) {e₀ e₁ : Sym2 V} (h₀ : IsEdgeAt S f (Γ 0) e₀)
    (h₁ : IsEdgeAt S f (Γ 1) e₁) (he₀ : e₀ ∈ T.edgeSet) (he₁ : e₁ ∈ T.edgeSet) : e₁ = e₀ := by
  choose E hE hE' using fun t => h.exists_edge (Γ t) (hΓ t)
  have hd : ∀ {e : Sym2 V}, e ∈ T.edgeSet → ¬ e.IsDiag := fun he => T.not_isDiag_of_mem_edgeSet he
  have h1 : IsLocallyConstant E := IsLocallyConstant.iff_eventually_eq _ |>.2 fun t => by
    filter_upwards [(Γ.continuous.tendsto t).eventually (eventually_isEdgeAt_eq (hE' t))] with s hs
    exact hs _ (hd (hE s)) (hE' s)
  have h2 := h1.apply_eq_of_preconnectedSpace 1 0
  rw [(eventually_isEdgeAt_eq (hE' 0)).self_of_nhds _ (hd he₀) h₀,
    (eventually_isEdgeAt_eq (hE' 1)).self_of_nhds _ (hd he₁) h₁, h2]

end Edges

section EquivariantMap

open SimpleGraph.MetricGraph

variable {T : SimpleGraph V}

/-- Each barycentric coordinate is a continuous function on the metric graph. -/
theorem continuous_coordinate (v : V) : Continuous fun p : T.MetricGraph => p.1 v := by
  refine LipschitzWith.continuous (K := 2) fun p q => ?_
  have h1 : halfTotal p q ≤ edist p q := by
    refine le_iInf fun n => le_iInf fun x => le_iInf fun ⟨h0, hn, _⟩ => ?_
    simpa [h0, hn] using halfTotal_le_brokenLength x n
  have h2 : |p.1 v - q.1 v| ≤ (p.1 - q.1).sum fun _ r => |r| := by
    by_cases hv : v ∈ (p.1 - q.1).support
    · exact Finset.single_le_sum (f := fun i => |(p.1 - q.1) i|) (fun _ _ => abs_nonneg _) hv
    · rw [← Finsupp.sub_apply, Finsupp.notMem_support_iff.1 hv, abs_zero]
      exact sum_abs_nonneg _
  calc edist (p.1 v) (q.1 v) = ENNReal.ofReal |p.1 v - q.1 v| := by
        rw [edist_dist, Real.dist_eq]
    _ ≤ ENNReal.ofReal (2 * (((p.1 - q.1).sum fun _ r => |r|) / 2)) :=
        ENNReal.ofReal_le_ofReal (by linarith)
    _ = 2 * halfTotal p q := by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
        rfl
    _ ≤ 2 * edist p q := mul_le_mul_right h1 2

/-- The coordinates of a point of the metric graph at different vertices add up to at most one. -/
theorem sum_coordinate_le (p : T.MetricGraph) (s : Finset V) : ∑ v ∈ s, p.1 v ≤ 1 := by
  classical
  obtain ⟨a, b, -, ⟨t, ⟨h0, h1⟩, hp⟩, -⟩ := p.2
  simp only [← hp, Finsupp.add_apply, Finsupp.single_apply, Finset.sum_add_distrib,
    Finset.sum_ite_eq]
  split_ifs <;> linarith

/-- Two different coordinates of a point of the metric graph add up to at most one. -/
theorem coordinate_add_le (p : T.MetricGraph) {v w : V} (h : v ≠ w) : p.1 v + p.1 w ≤ 1 := by
  classical
  have h1 := sum_coordinate_le p {v, w}
  rwa [Finset.sum_pair h] at h1

/-- A point of the metric graph is a midpoint or is nearer to one vertex. -/
theorem exists_half_lt (p : T.MetricGraph) (h : ¬ ∃ v, p.1 v = 1 / 2) : ∃ v, 1 / 2 < p.1 v := by
  classical
  obtain ⟨a, b, -, ⟨t, ⟨h0, h1⟩, hp⟩, -⟩ := p.2
  by_contra! hc
  refine h ⟨a, le_antisymm (hc a) ?_⟩
  have ha := hc a
  have hb := hc b
  rw [← hp] at ha hb ⊢
  simp only [Finsupp.add_apply, Finsupp.single_apply, if_true] at ha hb ⊢
  split_ifs at ha hb ⊢ <;> linarith

/-- A point with a coordinate `1 / 2` is the midpoint of an edge. -/
theorem exists_adj_of_eq_half {p : T.MetricGraph} {v : V} (h : p.1 v = 1 / 2) :
    ∃ w, T.Adj v w ∧ p.1 w = 1 / 2 ∧ ∀ u, p.1 u ≠ 0 → u = v ∨ u = w := by
  classical
  obtain ⟨a, b, hab, ⟨t, ⟨h0, h1⟩, hp⟩, -⟩ := p.2
  have key : ∀ u, p.1 u = (if a = u then 1 - t else 0) + if b = u then t else 0 := fun u => by
    rw [← hp, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
  rcases hab with rfl | hab
  · rw [key] at h
    split_ifs at h <;> linarith
  · have hne := hab.ne
    rw [key] at h
    split_ifs at h with h2 h3 h3
    · exact absurd (h2.trans h3.symm) hne
    · subst h2
      refine ⟨b, hab, ?_, fun u hu => ?_⟩
      · rw [key, if_neg hne, if_pos rfl]
        linarith
      · by_contra! hc
        rw [key, if_neg hc.1.symm, if_neg hc.2.symm, add_zero] at hu
        exact hu rfl
    · subst h3
      refine ⟨a, hab.symm, ?_, fun u hu => ?_⟩
      · rw [key, if_neg hne.symm, if_pos rfl]
        linarith
      · by_contra! hc
        rw [key, if_neg hc.1.symm, if_neg hc.2.symm, add_zero] at hu
        exact hu rfl
    · norm_num at h

/-- **The surfaces of the sources are dual.**  Let `F` be a continuous equivariant map from the
universal cover to the graph that passes through the midpoint of an edge exactly at the points
over `S`.  The vertex nearest to the image of a point is then a labelling dual to `S`. -/
theorem IsDualMap.isDualLabelling {ρ : FundamentalGroup.Concat M x₀ →* (T ≃g T)} {S : Set M}
    {F : UniversalCover M x₀ → T.MetricGraph} (h : IsDualMap T ρ S F)
    {f : UniversalCover M x₀ → V} (hf : ∀ z, z.proj ∉ S → 1 / 2 < (F z).1 (f z)) :
    IsDualLabelling T ρ S f := by
  -- the nearest vertex is unique
  have huniq : ∀ {p : T.MetricGraph} {v w : V}, 1 / 2 < p.1 v → 1 / 2 < p.1 w → v = w := by
    intro p v w hv hw
    by_contra hne
    linarith [coordinate_add_le p hne]
  have hcont : ∀ v, Continuous fun z => (F z).1 v := fun v =>
    (continuous_coordinate v).comp h.continuous
  -- a point whose image is near a vertex does not lie over the surface
  have hoff : ∀ {z : UniversalCover M x₀} {v : V}, 1 / 2 < (F z).1 v → z.proj ∉ S := by
    intro z v hv hz
    obtain ⟨w, hw⟩ := (h.proj_mem_iff z).1 hz
    obtain ⟨u, huw, hu, -⟩ := exists_adj_of_eq_half hw
    rcases eq_or_ne v w with rfl | hne
    · linarith
    · linarith [coordinate_add_le (F z) hne]
  refine ⟨fun g z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · refine huniq (hf _ hz) ?_
    rw [h.map_loopTrans]
    exact hf z hz
  · filter_upwards [(hcont (f z)).continuousAt.eventually_const_lt (hf z hz)] with y hy
    exact huniq (hf y (hoff hy)) hy
  · obtain ⟨v, hv⟩ := (h.proj_mem_iff z).1 hz
    obtain ⟨w, hvw, hw, -⟩ := exists_adj_of_eq_half hv
    refine ⟨s(v, w), hvw, ?_, fun u hu => ?_⟩
    · have hv' : (1 / 4 : ℝ) < (F z).1 v := by rw [hv]; norm_num
      have hw' : (1 / 4 : ℝ) < (F z).1 w := by rw [hw]; norm_num
      filter_upwards [(hcont v).continuousAt.eventually_const_lt hv',
        (hcont w).continuousAt.eventually_const_lt hw'] with y hy hy' hyS
      classical
      by_contra hc
      rw [Sym2.mem_iff, not_or] at hc
      have h1 := sum_coordinate_le (F y) {f y, v, w}
      rw [Finset.sum_insert (by simpa using hc), Finset.sum_pair hvw.ne] at h1
      linarith [hf y hyS]
    · have hu' : (F z).1 u = 1 / 2 := by
        rcases Sym2.mem_iff.1 hu with rfl | rfl
        exacts [hv, hw]
      have h1 : ∃ᶠ y in 𝓝 z, 1 / 2 < (F y).1 u := fun h1 => h.not_isLocalMax z u hu' <|
        h1.mono fun y hy => (not_lt.1 hy).trans hu'.ge
      exact h1.mono fun y hy => ⟨hoff hy, huniq (hf y (hoff hy)) hy⟩

end EquivariantMap

section Collar

/-- A closed subset of a 3-manifold with a neighbourhood `N` is the zero set of a continuous
function with values in `[0, 1]` that is `1` outside the interior of `N`. -/
theorem exists_level_function (hM : TopManifold.IsTopologicalManifold 3 M) {S N : Set M}
    (hS : IsClosed S) (hN : N ∈ 𝓝ˢ S) : ∃ u : C(M, ℝ), (∀ x, 0 ≤ u x ∧ u x ≤ 1) ∧
      (∀ x, u x = 0 ↔ x ∈ S) ∧ ∀ x, u x < 1 → N ∈ 𝓝 x := by
  obtain ⟨hsc, hT2, ⟨_⟩⟩ := TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.1 hM
  have := (𝓡∂ 3).locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 3) M
  have := TopologicalSpace.metrizableSpace_of_t3_secondCountable M
  let _ := TopologicalSpace.metrizableSpaceMetric M
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨ContinuousMap.const M 1, by simp, by simp, by simp⟩
  obtain ⟨w, hw0, hw1, hw⟩ := exists_continuous_zero_one_of_isClosed hS
    (isOpen_interior (s := N)).isClosed_compl
    (disjoint_compl_right_iff_subset.2 (subset_interior_iff_mem_nhdsSet.2 hN))
  refine ⟨⟨fun x => max (w x) (min 1 (Metric.infDist x S)), by fun_prop⟩, fun x => ⟨?_, ?_⟩,
    fun x => ?_, fun x hx => ?_⟩
  · exact (hw x).1.trans (le_max_left _ _)
  · exact max_le (hw x).2 (min_le_left _ _)
  · show max (w x) (min 1 (Metric.infDist x S)) = 0 ↔ x ∈ S
    constructor
    · intro h
      have h1 : min 1 (Metric.infDist x S) ≤ 0 := h ▸ le_max_right _ _
      rw [hS.mem_iff_infDist_zero hne]
      refine le_antisymm ?_ Metric.infDist_nonneg
      rcases min_le_iff.1 h1 with h2 | h2
      · norm_num at h2
      · exact h2
    · intro h
      rw [hw0 h, (hS.mem_iff_infDist_zero hne).1 h]
      simp
  · have h1 : w x < 1 := (le_max_left _ _).trans_lt hx
    rw [mem_interior_iff_mem_nhds.symm]
    by_contra h
    exact h1.ne (hw1 h)

/-- A bicollar of a surface retracts the part of the universal cover over it onto the preimage of
the surface, along lifts of the lines of the bicollar. -/
theorem exists_retraction [ConnectedSpace M] (hM : TopManifold.IsTopologicalManifold 3 M)
    {S : Set M} (hS : _root_.Manifold3.IsTwoSided S) :
    ∃ (N : Set M) (r : UniversalCover M x₀ → UniversalCover M x₀), N ∈ 𝓝ˢ S ∧
      (∀ z, z.proj ∈ N → (r z).proj ∈ S) ∧ (∀ z, N ∈ 𝓝 z.proj → ContinuousAt r z) ∧
      (∀ z, z.proj ∉ N → r z = z) ∧ (∀ z, z.proj ∈ S → r z = z) ∧
      (∀ g z, r (loopTrans g z) = loopTrans g (r z)) ∧
      ∀ z, z.proj ∈ N → z.proj ∉ S → ∃ Γ : C(I, UniversalCover M x₀), Γ 0 = z ∧ Γ 1 = r z ∧
        ∀ t, t ≠ 1 → (Γ t).proj ∉ S := by
  classical
  obtain ⟨h, he, h0, hN, -⟩ := hS
  have := hM.pathConnectedSpace
  have := hM.locallyPathConnectedSpace
  have cov := UniversalCover.isCoveringMap_proj (x₀ := x₀) hM.semilocallySimplyConnected
  have hzero : ∀ (x : S) (t : Icc (-1 : ℝ) 1), h (x, t) ∈ S → (t : ℝ) = 0 := by
    intro x t ht
    have h1 : h (⟨h (x, t), ht⟩, ⟨0, by norm_num⟩) = h (x, t) := h0 _ _ rfl
    exact (congrArg (fun p : S × Icc (-1 : ℝ) 1 => (p.2 : ℝ)) (he.injective h1)).symm
  let A := {z : UniversalCover M x₀ // z.proj ∈ range h}
  let q : A → S × Icc (-1 : ℝ) 1 := fun a => he.toHomeomorph.symm ⟨a.1.proj, a.2⟩
  have hq : Continuous q := he.toHomeomorph.symm.continuous.comp
    ((cov.continuous.comp continuous_subtype_val).subtype_mk _)
  have hhq : ∀ a : A, h (q a) = a.1.proj := fun a =>
    congrArg Subtype.val (he.toHomeomorph.apply_symm_apply ⟨a.1.proj, a.2⟩)
  let scale : I × Icc (-1 : ℝ) 1 → Icc (-1 : ℝ) 1 := fun p => ⟨(1 - p.1) * p.2, by
    have h1 := p.1.2.1
    have h2 := p.1.2.2
    have h3 := p.2.2.1
    have h4 := p.2.2.2
    constructor <;> nlinarith⟩
  have hscale : Continuous scale := by fun_prop
  let H : C(I × A, M) := ⟨fun p => h ((q p.2).1, scale (p.1, (q p.2).2)), by fun_prop⟩
  have hscale0 : ∀ t, scale (0, t) = t := fun t => Subtype.ext (by simp [scale])
  have H0 : ∀ a : A, H (0, a) = proj (a : UniversalCover M x₀) := fun a => by
    show h ((q a).1, scale (0, (q a).2)) = _
    rw [hscale0]
    exact hhq a
  let L : C(I × A, UniversalCover M x₀) :=
    cov.liftHomotopy H ⟨Subtype.val, continuous_subtype_val⟩ H0
  have hL : ∀ p, (L p).proj = H p := congrFun (cov.liftHomotopy_lifts H _ H0)
  have hL0 : ∀ a, L (0, a) = a := cov.liftHomotopy_zero H _ H0
  have hL1 : ∀ a, (L (1, a)).proj ∈ S := fun a => by
    rw [hL]
    show h ((q a).1, scale (1, (q a).2)) ∈ S
    rw [h0 _ _ (by simp [scale])]
    exact (q a).1.2
  have hLS : ∀ (a : A) (t : I), a.1.proj ∉ S → t ≠ 1 → (L (t, a)).proj ∉ S := by
    intro a t ha ht h1
    rw [hL] at h1
    have h2 : (1 - (t : ℝ)) * (q a).2 = 0 := hzero _ _ h1
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact ht (Subtype.ext (by linarith : (t : ℝ) = 1))
    · refine ha ?_
      rw [← hhq, ← Prod.mk.eta (p := q a), h0 _ _ h3]
      exact (q a).1.2
  have hLc : ∀ (a : A), a.1.proj ∈ S → ∀ t, L (t, a) = a := by
    intro a ha t
    have h1 : (proj : UniversalCover M x₀ → M) ∘ (fun t => L (t, a)) = proj ∘ fun _ : I => a.1 := by
      funext t
      show (L (t, a)).proj = a.1.proj
      have h2 : ((q a).2 : ℝ) = 0 := hzero (q a).1 (q a).2 (by rw [Prod.mk.eta, hhq]; exact ha)
      rw [hL, ← hhq, ← Prod.mk.eta (p := q a), h0 _ _ h2]
      exact h0 _ _ (by simp [scale, h2])
    exact congrFun (cov.eq_of_comp_eq (by fun_prop) continuous_const h1 0 (hL0 a)) t
  have hLg : ∀ (g : FundamentalGroup.Concat M x₀) (a : A) (t : I),
      L (t, ⟨loopTrans g a.1, a.2⟩) = loopTrans g (L (t, a)) := by
    intro g a t
    have h1 : (proj : UniversalCover M x₀ → M) ∘ (fun t => L (t, ⟨loopTrans g a.1, a.2⟩)) =
        proj ∘ fun t => loopTrans g (L (t, a)) := by
      funext t
      exact (hL _).trans (hL (t, a)).symm
    refine congrFun (cov.eq_of_comp_eq (by fun_prop)
      ((continuous_loopTrans hM g).comp (by fun_prop)) h1 0 ?_) t
    show L (0, _) = loopTrans g (L (0, a))
    rw [hL0, hL0]
  refine ⟨range h, fun z => if hz : z.proj ∈ range h then L (1, ⟨z, hz⟩) else z, hN, fun z hz => ?_,
    fun z hz => ?_, fun z hz => dif_neg hz, fun z hz => ?_, fun g z => ?_, fun z hz hzS => ?_⟩
  · simp only [dif_pos hz]
    exact hL1 _
  · have hz' : proj ⁻¹' range h ∈ 𝓝 z := cov.continuous.continuousAt.preimage_mem_nhds hz
    refine ContinuousOn.continuousAt ?_ hz'
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : (proj ⁻¹' range h).domRestrict (fun z : UniversalCover M x₀ =>
        if hz : z.proj ∈ range h then L (1, ⟨z, hz⟩) else z) = fun a : A => L (1, a) := by
      funext a
      exact dif_pos a.2
    rw [h1]
    fun_prop
  · have hz' : z.proj ∈ range h := subset_of_mem_nhdsSet hN hz
    simp only [dif_pos hz']
    exact hLc ⟨z, hz'⟩ hz 1
  · by_cases hz : z.proj ∈ range h
    · simp only [dif_pos hz]
      exact (dif_pos hz).trans (hLg g ⟨z, hz⟩ 1)
    · simp only [dif_neg hz]
      exact dif_neg hz
  · simp only [dif_pos hz]
    exact ⟨L.comp (ContinuousMap.prodMk (ContinuousMap.id I) (ContinuousMap.const I ⟨z, hz⟩)),
      hL0 _, rfl, fun t ht => hLS ⟨z, hz⟩ t hzS ht⟩

end Collar

section Converse

open SimpleGraph.MetricGraph

variable {T : SimpleGraph V}

/-- The midpoint of a pair of vertices, in barycentric coordinates. -/
noncomputable def edgeMidpoint : Sym2 V → V →₀ ℝ :=
  Sym2.lift ⟨fun a b => Finsupp.single a (1 / 2) + Finsupp.single b (1 / 2),
    fun _ _ => add_comm _ _⟩

/-- Two points of one edge are at most as far apart as their parameters. -/
theorem edist_le_of_parameters {p q : T.MetricGraph} {a b : V} (hab : a = b ∨ T.Adj a b) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hp : p.1 = Finsupp.single a (1 - s) + Finsupp.single b s)
    (hq : q.1 = Finsupp.single a (1 - t) + Finsupp.single b t) :
    edist p q ≤ ENNReal.ofReal |s - t| := by
  rcases eq_or_ne a b with rfl | hne
  · have hpq : p = q := Subtype.ext (by simp [hp, hq])
    simp [hpq]
  refine (pathEDist_le (n := 1) (x := fun i => if i = 0 then p else q) ⟨rfl, rfl, ?_⟩).trans ?_
  · intro i hi
    obtain rfl : i = 0 := by omega
    exact ⟨a, b, hab, ⟨s, hs, hp.symm⟩, ⟨t, ht, hq.symm⟩⟩
  · rw [← edgeGap_eq_abs hne hp.symm hq.symm, brokenLength, Finset.sum_range_one]
    exact le_rfl

/-- **Every dual labelling comes from an equivariant map.**  For a two-sided closed surface `S` in
a connected 3-manifold and a labelling of the universal cover dual to `S`, there is a continuous
equivariant map to the graph that passes through the midpoint of an edge exactly at the points
over `S`. -/
theorem exists_isDualMap [ConnectedSpace M] (hM : TopManifold.IsTopologicalManifold 3 M)
    {ρ : FundamentalGroup.Concat M x₀ →* (T ≃g T)} {S : Set M} (hSc : IsClosed S)
    (hS : _root_.Manifold3.IsTwoSided S) {f : UniversalCover M x₀ → V}
    (hf : IsDualLabelling T ρ S f) : ∃ F, IsDualMap T ρ S F := by
  classical
  have := hM.pathConnectedSpace
  have := hM.locallyPathConnectedSpace
  have cov := UniversalCover.isCoveringMap_proj (x₀ := x₀) hM.semilocallySimplyConnected
  obtain ⟨N, r, hN, hrS, hrc, hrN, hrfix, hrg, hpath⟩ := exists_retraction (x₀ := x₀) hM hS
  obtain ⟨u, hu, hu0, huN⟩ := exists_level_function hM hSc hN
  have hSN : S ⊆ N := subset_of_mem_nhdsSet hN
  have hd : ∀ {e : Sym2 V}, e ∈ T.edgeSet → ¬ e.IsDiag := fun he => T.not_isDiag_of_mem_edgeSet he
  -- the edge crossed by the collar line through a point
  let E : UniversalCover M x₀ → Sym2 V := fun z =>
    if hz : (r z).proj ∈ S then (hf.exists_edge (r z) hz).choose else s(f z, f z)
  have hE : ∀ z (hz : (r z).proj ∈ S), E z ∈ T.edgeSet ∧ IsEdgeAt S f (r z) (E z) := fun z hz => by
    simp only [E, dif_pos hz]
    exact (hf.exists_edge (r z) hz).choose_spec
  have hE' : ∀ z, z.proj ∉ N → E z = s(f z, f z) := fun z hz => by
    have h1 : (r z).proj ∉ S := by
      rw [hrN z hz]
      exact fun h => hz (hSN h)
    simp only [E, dif_neg h1]
  have hEpair : ∀ z, ∃ a b, E z = s(a, b) ∧ (a = b ∨ T.Adj a b) := fun z => by
    by_cases hz : z.proj ∈ N
    · have h1 := (hE z (hrS z hz)).1
      induction h2 : E z using Sym2.ind with
      | _ a b =>
        rw [h2] at h1
        exact ⟨a, b, rfl, Or.inr h1⟩
    · exact ⟨f z, f z, hE' z hz, Or.inl rfl⟩
  -- the label of a point is an end of its edge
  have hfE : ∀ z, z.proj ∉ S → f z ∈ E z := fun z hzS => by
    by_cases hz : z.proj ∈ N
    · obtain ⟨Γ, h0, h1, hΓ⟩ := hpath z hz hzS
      have h2 : ∀ t < 1, f (Γ t) = f z := by
        intro t ht
        let _ : TopologicalSpace V := ⊥
        have : DiscreteTopology V := ⟨rfl⟩
        rw [← h0]
        refine isPreconnected_Iio.constant (s := Iio (1 : I)) (f := fun t => f (Γ t))
          (fun t ht => ?_) ht (show (0 : I) < 1 from zero_lt_one)
        refine ContinuousAt.continuousWithinAt ?_
        rw [ContinuousAt, nhds_discrete V, tendsto_pure]
        exact (Γ.continuous.tendsto t).eventually (hf.eventually_eq _ (hΓ t (ne_of_lt ht)))
      have h3 := (hE z (hrS z hz)).2.1
      rw [← h1] at h3
      have h4 : (𝓝[<] (1 : I)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
      obtain ⟨t, ht, ht1⟩ := ((((Γ.continuous.tendsto 1).eventually h3).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio (1 : I)))).exists
      rw [← h2 t ht1]
      exact ht (hΓ t (ne_of_lt ht1))
    · rw [hE' z hz]
      exact Sym2.mem_mk_left _ _
  have hEf : ∀ z, z.proj ∉ S → ∃ b, E z = s(f z, b) ∧ (f z = b ∨ T.Adj (f z) b) := fun z hzS => by
    obtain ⟨a, b, hab, h⟩ := hEpair z
    have h1 := hfE z hzS
    rw [hab] at h1 ⊢
    rcases Sym2.mem_iff.1 h1 with h2 | h2
    · exact ⟨b, by rw [h2], h2 ▸ h⟩
    · exact ⟨a, by rw [h2, Sym2.eq_swap], h2 ▸ h.imp Eq.symm SimpleGraph.Adj.symm⟩
  have hEloc : ∀ z, N ∈ 𝓝 z.proj → ∀ᶠ y in 𝓝 z, E y = E z := fun z hz => by
    filter_upwards [(hrc z hz).eventually
        (eventually_isEdgeAt_eq (hE z (hrS z (mem_of_mem_nhds hz))).2),
      cov.continuous.continuousAt.preimage_mem_nhds hz] with y hy hyN
    exact hy _ (hd (hE y (hrS y hyN)).1) (hE y (hrS y hyN)).2
  have hEg : ∀ g z, E (loopTrans g z) = (E z).map (ρ g) := fun g z => by
    by_cases hz : z.proj ∈ N
    · have h1 := IsEdgeAt.loopTrans hM hf (hE z (hrS z hz)).2 g
      rw [← hrg] at h1
      exact (eventually_isEdgeAt_eq h1).self_of_nhds _ (hd (hE (loopTrans g z) (hrS _ hz)).1)
        (hE (loopTrans g z) (hrS _ hz)).2
    · rw [hE' z hz, hE' (loopTrans g z) hz, hf.map_loopTrans g z fun h => hz (hSN h), Sym2.map_mk]
  -- the image of a point, in barycentric coordinates
  let φ : UniversalCover M x₀ → V →₀ ℝ := fun z =>
    Finsupp.single (f z) (u z.proj) + (1 - u z.proj) • edgeMidpoint (E z)
  have hmid : ∀ (a b : V) (c : ℝ), c • edgeMidpoint s(a, b) =
      Finsupp.single a (c / 2) + Finsupp.single b (c / 2) := fun a b c => by
    show c • (Finsupp.single a (1 / 2 : ℝ) + Finsupp.single b (1 / 2 : ℝ)) = _
    rw [smul_add, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, mul_one_div]
  have hφ : ∀ z b, E z = s(f z, b) → φ z = Finsupp.single (f z) (1 - (1 - u z.proj) / 2) +
      Finsupp.single b ((1 - u z.proj) / 2) := fun z b hb => by
    simp only [φ]
    rw [hb, hmid, ← add_assoc, ← Finsupp.single_add]
    congr 2
    ring
  have hφS : ∀ z a b, z.proj ∈ S → E z = s(a, b) →
      φ z = Finsupp.single a (1 - 1 / 2) + Finsupp.single b (1 / 2) := fun z a b hz hab => by
    simp only [φ]
    rw [(hu0 _).2 hz, hab, hmid, Finsupp.single_zero, zero_add]
    norm_num
  have hpar : ∀ z : UniversalCover M x₀, (1 - u z.proj) / 2 ∈ Icc (0 : ℝ) 1 := fun z => by
    have := hu z.proj
    constructor <;> linarith [this.1, this.2]
  have hφT : ∀ z, T.InCommonEdge (φ z) (φ z) := fun z => by
    by_cases hz : z.proj ∈ S
    · obtain ⟨a, b, hab, h⟩ := hEpair z
      have h1 : φ z ∈ SimpleGraph.closedEdge a b :=
        ⟨1 / 2, by norm_num, (hφS z a b hz hab).symm⟩
      exact ⟨a, b, h, h1, h1⟩
    · obtain ⟨b, hb, h⟩ := hEf z hz
      have h1 : φ z ∈ SimpleGraph.closedEdge (f z) b := ⟨_, hpar z, (hφ z b hb).symm⟩
      exact ⟨f z, b, h, h1, h1⟩
  let F : UniversalCover M x₀ → T.MetricGraph := fun z => (⟨φ z, hφT z⟩ : T.RealisationPoint)
  have hrS' : ∀ z, z.proj ∈ S → (r z).proj ∈ S := fun z hz => hrS z (hSN hz)
  have hpos : ∀ z : UniversalCover M x₀, z.proj ∉ S → 0 < u z.proj := fun z hz =>
    lt_of_le_of_ne (hu _).1 fun h => hz ((hu0 _).1 h.symm)
  have hval : ∀ z b v, E z = s(f z, b) → (F z).1 v =
      (if f z = v then 1 - (1 - u z.proj) / 2 else 0) +
        if b = v then (1 - u z.proj) / 2 else 0 := fun z b v hb => by
    show φ z v = _
    rw [hφ z b hb, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
  have hiff : ∀ z, z.proj ∈ S ↔ ∃ v, (F z).1 v = 1 / 2 := fun z => by
    constructor
    · intro hz
      obtain ⟨a, b, hab, -⟩ := hEpair z
      have h1 : a ≠ b := by
        have h2 := hd (hE z (hrS' z hz)).1
        rwa [hab] at h2
      refine ⟨a, ?_⟩
      show φ z a = _
      rw [hφS z a b hz hab, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h1]
      norm_num
    · rintro ⟨v, hv⟩
      by_contra hz
      obtain ⟨b, hb, -⟩ := hEf z hz
      rw [hval z b v hb] at hv
      have h1 := hpos z hz
      split_ifs at hv <;> linarith
  refine ⟨F, ?_, fun g z v => ?_, hiff, fun z v hv => ?_⟩
  · rw [continuous_iff_continuousAt]
    intro z₀
    -- the distance is at most the change of the level function
    suffices h : ∀ᶠ z in 𝓝 z₀, edist (F z) (F z₀) ≤ ENNReal.ofReal |u z.proj - u z₀.proj| by
      rw [ContinuousAt, tendsto_iff_edist_tendsto_0]
      have h1 : Continuous fun z : UniversalCover M x₀ => ENNReal.ofReal |u z.proj - u z₀.proj| :=
        ENNReal.continuous_ofReal.comp
          (((u.continuous.comp cov.continuous).sub continuous_const).abs)
      have h2 := h1.tendsto z₀
      simp only [sub_self, abs_zero, ENNReal.ofReal_zero] at h2
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
        (Eventually.of_forall fun _ => zero_le) h
    have key : ∀ z b, E z = s(f z, b) → (f z = b ∨ T.Adj (f z) b) →
        φ z₀ = Finsupp.single (f z) (1 - (1 - u z₀.proj) / 2) +
          Finsupp.single b ((1 - u z₀.proj) / 2) →
        edist (F z) (F z₀) ≤ ENNReal.ofReal |u z.proj - u z₀.proj| := by
      intro z b hb hab h
      refine (edist_le_of_parameters hab (hpar z) (hpar z₀) (hφ z b hb) h).trans
        (ENNReal.ofReal_le_ofReal ?_)
      rw [show (1 - u z.proj) / 2 - (1 - u z₀.proj) / 2 = -(u z.proj - u z₀.proj) / 2 by ring,
        abs_div, abs_neg, abs_two]
      linarith [abs_nonneg (u z.proj - u z₀.proj)]
    by_cases hz₀ : z₀.proj ∈ S
    · have hN₀ : N ∈ 𝓝 z₀.proj := mem_nhdsSet_iff_forall.1 hN _ hz₀
      filter_upwards [hEloc z₀ hN₀] with z hz
      by_cases hzS : z.proj ∈ S
      · obtain ⟨a, b, hab, -⟩ := hEpair z₀
        have h1 : F z = F z₀ := Subtype.ext
          ((hφS z a b hzS (hz.trans hab)).trans (hφS z₀ a b hz₀ hab).symm)
        rw [h1, edist_self]
        exact zero_le
      · obtain ⟨b, hb, hab⟩ := hEf z hzS
        refine key z b hb hab ?_
        rw [(hu0 _).2 hz₀, sub_zero]
        exact hφS z₀ _ _ hz₀ (hz.symm.trans hb)
    · have h1 : ∀ᶠ z : UniversalCover M x₀ in 𝓝 z₀, z.proj ∉ S :=
        cov.continuous.continuousAt.preimage_mem_nhds (hSc.isOpen_compl.mem_nhds hz₀)
      by_cases hN₀ : N ∈ 𝓝 z₀.proj
      · filter_upwards [hEloc z₀ hN₀, hf.eventually_eq z₀ hz₀, h1] with z hz hz' hzS
        obtain ⟨b, hb, hab⟩ := hEf z hzS
        refine key z b hb hab ?_
        rw [hz'] at hb ⊢
        exact hφ z₀ b (hz.symm.trans hb)
      · have h2 : u z₀.proj = 1 := le_antisymm (hu _).2 (not_lt.1 fun h => hN₀ (huN _ h))
        filter_upwards [hf.eventually_eq z₀ hz₀, h1] with z hz' hzS
        obtain ⟨b, hb, hab⟩ := hEf z hzS
        refine key z b hb hab ?_
        obtain ⟨b₀, hb₀, -⟩ := hEf z₀ hz₀
        rw [hφ z₀ b₀ hb₀, hz', h2]
        simp
  · obtain ⟨a, b, hab, -⟩ := hEpair z
    have h1 : E (loopTrans g z) = s(ρ g a, ρ g b) := by rw [hEg, hab, Sym2.map_mk]
    have h2 : Finsupp.single (f (loopTrans g z)) (u z.proj) (ρ g v) =
        Finsupp.single (f z) (u z.proj) v := by
      by_cases hz : z.proj ∈ S
      · rw [(hu0 _).2 hz, Finsupp.single_zero, Finsupp.single_zero, Finsupp.zero_apply,
          Finsupp.zero_apply]
      · rw [hf.map_loopTrans g z hz, Finsupp.single_apply, Finsupp.single_apply,
          (ρ g).injective.eq_iff]
    show (Finsupp.single (f (loopTrans g z)) (u z.proj) +
      (1 - u z.proj) • edgeMidpoint (E (loopTrans g z))) (ρ g v) =
        (Finsupp.single (f z) (u z.proj) + (1 - u z.proj) • edgeMidpoint (E z)) v
    rw [h1, hab, hmid, hmid]
    simp only [Finsupp.add_apply, h2]
    simp only [Finsupp.single_apply, (ρ g).injective.eq_iff]
  · have hz := (hiff z).2 ⟨v, hv⟩
    have hvE : v ∈ E z := by
      obtain ⟨a, b, hab, -⟩ := hEpair z
      by_contra hc
      rw [hab, Sym2.mem_iff, not_or] at hc
      have h1 : φ z v = 1 / 2 := hv
      rw [hφS z a b hz hab, Finsupp.add_apply, Finsupp.single_eq_of_ne hc.1,
        Finsupp.single_eq_of_ne hc.2] at h1
      norm_num at h1
    have h2 := (hE z (hrS' z hz)).2.2 v hvE
    rw [hrfix z hz] at h2
    refine fun hmax => (h2.mono fun y ⟨hy, hyv⟩ => ?_ : ∃ᶠ y in 𝓝 z, 1 / 2 < (F y).1 v)
      (hmax.mono fun y hy => not_lt.2 (hy.trans hv.le))
    obtain ⟨b, hb, -⟩ := hEf y hy
    rw [hval y b v hb, if_pos hyv]
    have h3 := hpos y hy
    have h4 := (hu y.proj).2
    split_ifs <;> linarith

end Converse

section Criterion

variable {T : SimpleGraph V} {ρ : FundamentalGroup.Concat M x₀ →* (T ≃g T)} {S : Set M}

/-- An equivariant map that crosses the midpoints of the edges exactly over `S` gives a labelling
dual to `S`. -/
theorem IsDualMap.exists_isDualLabelling {F : UniversalCover M x₀ → T.MetricGraph}
    (h : IsDualMap T ρ S F) : ∃ f, IsDualLabelling T ρ S f := by
  classical
  have h1 : ∀ z, ∃ v, z.proj ∉ S → 1 / 2 < (F z).1 v := fun z => by
    by_cases hz : z.proj ∈ S
    · exact ⟨((h.proj_mem_iff z).1 hz).choose, fun h => (h hz).elim⟩
    · obtain ⟨v, hv⟩ := exists_half_lt (F z) fun h' => hz ((h.proj_mem_iff z).2 h')
      exact ⟨v, fun _ => hv⟩
  choose f hf using h1
  exact ⟨f, h.isDualLabelling hf⟩

/-- **Dual surfaces by labellings.**  A surface in a connected 3-manifold is dual to an action of
the fundamental group on a graph exactly when it is properly embedded and two-sided and the
universal cover has a labelling by vertices that is dual to it. -/
theorem isDualSurface_iff_exists_isDualLabelling [ConnectedSpace M] :
    IsDualSurface T ρ S ↔ TopManifold.IsTopologicalManifold 3 M ∧
      TopManifold.IsProperSubmanifold 3 2 S ∧ _root_.Manifold3.IsTwoSided S ∧
        ∃ f, IsDualLabelling T ρ S f :=
  ⟨fun ⟨hM, hS, h2, _, hF⟩ => ⟨hM, hS, h2, hF.exists_isDualLabelling⟩,
    fun ⟨hM, hS, h2, _, hf⟩ => ⟨hM, hS, h2, exists_isDualMap hM hS.2.1 h2 hf⟩⟩

end Criterion

end Published.Manifold3
