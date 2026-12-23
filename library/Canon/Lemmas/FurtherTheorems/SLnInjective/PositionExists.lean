/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.PlacedPoints
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionEnds
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionPlaced
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionVertex
import Canon.Lemmas.Skein.SLnSkein.StateWeight

/-!
# Webs of a triangulated surface have a standard position

A web is brought into standard position first at the interior edges, then at the boundary edges,
then at its vertices and at last over the faces.  Each change is away from the edges that are
already done, so that the web keeps its straight strands in smaller windows at the ports.

## Main results

* `FurtherTheorems.SLnInjective.HasInteriorPorts.eventually_congr`,
  `HasBoundaryPorts.eventually_congr`: standard position at the edges persists.
* `FurtherTheorems.SLnInjective.sidePoints_eq_of_isotopic`: the number of points on the sides.
* `FurtherTheorems.SLnInjective.exists_isPlaced_of_ports`: from the edges to the faces.
* `FurtherTheorems.SLnInjective.exists_isPlaced`: webs have a standard position.
-/

open scoped Manifold ContDiff Topology
open Set Skein Skein.WebPicture Skein.FramedWeb Manifold Function

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- Small windows at a port are near the line. -/
theorem eventually_portWindow_subset {k : Fin 3} {O : Set (EuclideanSpace ℝ (Fin 2))}
    (hO : IsOpen O) (h : ∀ s, |s - portPlace k| < 1 / 2 → !₂[0, s] ∈ O) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), portWindow k δ ⊆ O := by
  have hcurve : Continuous fun s : ℝ => (!₂[0, s] : EuclideanSpace ℝ (Fin 2)) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_const
    · exact continuous_id
  have hK := (isCompact_Icc (a := portPlace k - 3 / 8) (b := portPlace k + 3 / 8)).image hcurve
  obtain ⟨r, hr, hrO⟩ := hK.exists_thickening_subset_open hO (by
    rintro _ ⟨s, hs, rfl⟩
    exact h s (abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩))
  filter_upwards [Ioo_mem_nhdsGT hr] with δ hδ p hp
  have hp1 := abs_lt.1 hp.2
  refine hrO (Metric.mem_thickening_iff.2
    ⟨_, mem_image_of_mem _ (⟨by linarith, by linarith⟩ : p 1 ∈ Icc _ _), ?_⟩)
  rw [EuclideanSpace.dist_eq]
  simpa [Real.sqrt_sq_eq_abs] using hp.1.trans hδ.2

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {n : ℕ} {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : Surface.IdealTriangulation S F E} {κ : F → EuclideanSpace ℝ (Fin 2) → S}
  {ε : F → Fin 3 → ℝ} {w : F → Fin 3 → List Bool} {v : F → List Bool} {δ : ℝ}
  {W W' : FramedWeb (𝓡∂ 2) S n}

/-- Small windows at the port of an interior edge are near the edge. -/
theorem IsFaceCharts.eventually_apply_mem (hk : IsFaceCharts o lam κ) {f : F} {k : Fin 3}
    (hb : ¬ lam.IsBoundaryEdge (lam.side f k)) {M : Set S} (hM : IsOpen M)
    (hA : lam.interiorEdgeSet ⊆ M) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p ∈ portWindow k δ, κ f p ∈ M := by
  let Q : Set (EuclideanSpace ℝ (Fin 2)) := {p | |p 0| < 1 / 2 ∧ |p 1 - portPlace k| < 1 / 2}
  have hQ : IsOpen Q :=
    (isOpen_lt (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin 2) => |p 0|)
      continuous_const).inter (isOpen_lt (by fun_prop : Continuous fun p :
        EuclideanSpace ℝ (Fin 2) => |p 1 - portPlace k|) continuous_const)
  have hc : ContinuousOn (κ f) Q := fun p hp =>
    (hk.preservesAt_window hb (abs_lt.1 hp.1) (abs_lt.1 hp.2)).1.continuousAt.continuousWithinAt
  filter_upwards [eventually_portWindow_subset (hc.isOpen_inter_preimage hQ hM) fun s hs =>
    ⟨⟨by simp, hs⟩, hA (mem_iUnion.2 ⟨⟨_, hb⟩, hk.apply_mem_edgeSet_of_eq_zero f rfl hs⟩)⟩]
    with δ hδ p hp
  exact (hδ hp).2

/-- Small windows at the port of a boundary edge are near the edge. -/
theorem IsFaceCharts.eventually_apply_mem_of_boundary (hk : IsFaceCharts o lam κ) {f : F}
    {k : Fin 3} (hb : lam.IsBoundaryEdge (lam.side f k)) {M : Set S} (hM : IsOpen M)
    (hA : (𝓡∂ 2).boundary S ⊆ M) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ y : EuclideanHalfSpace 2, y.1 ∈ portWindow k δ → κ f y.1 ∈ M := by
  let Q : Set (EuclideanHalfSpace 2) := {y | |y.1 1 - portPlace k| < 1 / 2}
  have hQ : IsOpen Q :=
    isOpen_lt (by fun_prop : Continuous fun y : EuclideanHalfSpace 2 => |y.1 1 - portPlace k|)
      continuous_const
  have hc : ContinuousOn (fun y : EuclideanHalfSpace 2 => κ f y.1) Q := fun y hy => by
    refine ContinuousAt.continuousWithinAt ?_
    rcases (y.2 : 0 ≤ y.1 0).eq_or_lt with h | h
    · exact (hk.boundary_port f k hb y h.symm (abs_lt.1 hy)).1.continuousAt
    · exact (hk.contMDiffAt f _ h).continuousAt.comp continuous_subtype_val.continuousAt
  obtain ⟨O, hO, hOQ⟩ := isOpen_induced_iff.1 (hc.isOpen_inter_preimage hQ hM)
  have hline : ∀ s, |s - portPlace k| < 1 / 2 → !₂[0, s] ∈ O := fun s hs => by
    have h1 : κ f !₂[0, s] ∈ (𝓡∂ 2).boundary S := by
      rw [lam.boundary_eq_iUnion_edgeSet]
      exact mem_iUnion₂.2 ⟨_, hb, hk.apply_mem_edgeSet_of_eq_zero f rfl hs⟩
    have h2 : (⟨!₂[0, s], le_rfl⟩ : EuclideanHalfSpace 2) ∈
        Q ∩ (fun y : EuclideanHalfSpace 2 => κ f y.1) ⁻¹' M := ⟨hs, hA h1⟩
    rwa [← hOQ] at h2
  filter_upwards [eventually_portWindow_subset hO hline] with δ hδ y hy
  exact (hOQ.subset (hδ hy)).2

/-- The vertices of a web in standard position at the interior edges are not on these edges. -/
theorem HasInteriorPorts.notMem_vertices (h : HasInteriorPorts lam κ ε w δ W) (hδ : 0 < δ)
    {p : S × ℝ} (hp : p.1 ∈ lam.interiorEdgeSet) : p ∉ W.vertices := fun hpW => by
  obtain ⟨f, k, hfk, s, hs, hsp⟩ := h.crossings p (W.vertices_subset_carrier hpW) hp
  have h1 := thickChart_apply_sub (κ f) (ε f) !₂[0, portPlace k + s] p.2
  rw [← hsp] at h1
  have h2 : p ∈ thickChart (κ f) (ε f) '' {p | !₂[p 0, p 1] ∈ portWindow k δ} :=
    ⟨_, ⟨by simpa using hδ, by simpa using abs_lt.2 hs⟩, h1⟩
  obtain ⟨q, hq, -⟩ := (h.picture f k hfk).2.1.subset ⟨hpW, h2⟩
  exact hq.1

section Persistence

variable (hk : IsFaceCharts o lam κ) (hδ0 : 0 < δ) {M : Set S} (hM : IsOpen M)
  (hf : W'.frames ∩ pairsOver (Prod.fst ⁻¹' M) = W.frames ∩ pairsOver (Prod.fst ⁻¹' M))

include hf in
/-- Webs with the same framed points over a set have the same part over smaller sets. -/
theorem inter_pairsOver_eq_of_subset {B : Set (S × ℝ)} (hB : ∀ p ∈ B, p.1 ∈ M) :
    W'.frames ∩ pairsOver B = W.frames ∩ pairsOver B :=
  ext fun _ => ⟨fun hx => ⟨(hf.subset ⟨hx.1, hB _ hx.2⟩).1, hx.2⟩,
    fun hx => ⟨(hf.symm.subset ⟨hx.1, hB _ hx.2⟩).1, hx.2⟩⟩

include hf in
/-- Webs with the same framed points over a set have the same points there. -/
theorem mem_carrier_of_mem {p : S × ℝ} (hp : p ∈ W'.carrier) (hpM : p.1 ∈ M) : p ∈ W.carrier := by
  obtain ⟨x, hx, rfl⟩ := hp
  exact mem_image_of_mem _ (hf.subset ⟨hx, hpM⟩).1

include hk hδ0 hM hf in
/-- Standard position at the interior edges persists when the web is changed away from them. -/
theorem HasInteriorPorts.eventually_congr (h : HasInteriorPorts lam κ ε w δ W) (hδ : δ ≤ 1 / 2)
    (hA : lam.interiorEdgeSet ⊆ M) (hv : W'.vertices = W.vertices) :
    ∀ᶠ δ' in 𝓝[>] (0 : ℝ), HasInteriorPorts lam κ ε w δ' W' := by
  have := lam.finite_faces
  have hev : ∀ᶠ δ' in 𝓝[>] (0 : ℝ), ∀ f k, ¬ lam.IsBoundaryEdge (lam.side f k) →
      ∀ p ∈ portWindow k δ', κ f p ∈ M := by
    refine Filter.eventually_all.2 fun f => Filter.eventually_all.2 fun k => ?_
    by_cases hb : lam.IsBoundaryEdge (lam.side f k)
    · exact Filter.Eventually.of_forall fun _ h => absurd hb h
    · exact (hk.eventually_apply_mem hb hM hA).mono fun _ h _ => h
  filter_upwards [hev, Ioo_mem_nhdsGT hδ0] with δ' hδ' hlt
  refine ⟨fun f k hb => ?_, fun p hp hpA => h.crossings p (mem_carrier_of_mem hf hp (hA hpA)) hpA⟩
  have hsub : portWindow k δ ⊆ {p | |p 0| < 1 / 2 ∧ |p 1 - portPlace k| < 1 / 2} := fun p hp =>
    ⟨hp.1.trans_le hδ, hp.2.trans (by norm_num)⟩
  have h1 := (h.picture f k hb).mono (injOn_thickChart ((hk.injOn_window hb).mono hsub) (ε f))
    (B' := {p | !₂[p 0, p 1] ∈ portWindow k δ'}) fun p hp => ⟨hp.1.trans hlt.2, hp.2⟩
  refine ⟨(inter_pairsOver_eq_of_subset hf ?_).trans h1.1, hv ▸ h1.2.1, fun j => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hδ' f k hb _ hp
  · rw [empty_inter, image_empty, eq_empty_iff_forall_notMem]
    rintro _ ⟨hj, p, hp, rfl⟩
    exact disjoint_left.1 ((𝓡∂ 2).disjoint_interior_boundary (M := S))
      ((hk.isOrientedChart_port hb (ε f)).fst_mem_interior
        ⟨hp.1.trans (hlt.2.trans_le hδ), hp.2.trans (by norm_num)⟩) (W'.states_subset hj).2

include hk hδ0 hM hf in
/-- Standard position at the boundary edges persists when the web is changed away from them. -/
theorem HasBoundaryPorts.eventually_congr (h : HasBoundaryPorts lam κ ε w δ W)
    (hA : (𝓡∂ 2).boundary S ⊆ M) : ∀ᶠ δ' in 𝓝[>] (0 : ℝ), HasBoundaryPorts lam κ ε w δ' W' := by
  have := lam.finite_faces
  have hev : ∀ᶠ δ' in 𝓝[>] (0 : ℝ), ∀ f k, lam.IsBoundaryEdge (lam.side f k) →
      ∀ y : EuclideanHalfSpace 2, y.1 ∈ portWindow k δ' → κ f y.1 ∈ M := by
    refine Filter.eventually_all.2 fun f => Filter.eventually_all.2 fun k => ?_
    by_cases hb : lam.IsBoundaryEdge (lam.side f k)
    · exact (hk.eventually_apply_mem_of_boundary hb hM hA).mono fun _ h _ => h
    · exact Filter.Eventually.of_forall fun _ h => absurd h hb
  filter_upwards [hev, Ioo_mem_nhdsGT hδ0] with δ' hδ' hlt
  refine ⟨fun f k hb => ?_, fun p hp hpA => h.ends p (mem_carrier_of_mem hf hp (hA hpA)) hpA⟩
  refine (inter_pairsOver_eq_of_subset hf ?_).trans (inter_pairsOver_mono ?_ (fun p hp => ?_)
    (h.picture f k hb))
  · rintro _ ⟨p, hp, rfl⟩
    exact hδ' f k hb _ hp
  · rw [halfThickChart_eq]
    exact (injOn_thickChart (hk.injOn_port f k) (ε f)).comp injective_toSpace.injOn
      fun p hp => ⟨p.1.2, hp.2.trans (by norm_num)⟩
  · exact ⟨hp.1.trans hlt.2, hp.2⟩

end Persistence

/-- Every end of a web has one state. -/
theorem ncard_boundary_eq_sum (W : FramedWeb (𝓡∂ 2) S n) :
    {z ∈ W.carrier | z.1 ∈ (𝓡∂ 2).boundary S}.ncard = ∑ k, (W.states k).ncard := by
  have h : {z ∈ W.carrier | z.1 ∈ (𝓡∂ 2).boundary S} = ⋃ k, W.states k := by
    refine Subset.antisymm (fun z hz => ?_) (iUnion_subset fun k z hz => W.states_subset hz)
    obtain ⟨k, hk, -⟩ := W.existsUnique_states hz.1 hz.2
    exact mem_iUnion.2 ⟨k, hk⟩
  rw [h, ncard_iUnion_of_finite W.finite_states fun k l hkl => disjoint_left.2 fun z hz hz' =>
    hkl ((W.existsUnique_states (W.states_subset hz).1 (W.states_subset hz).2).unique hz hz'),
    finsum_eq_sum_of_fintype]

/-- The ends of a web are on the boundary sides. -/
theorem sum_boundary_sides [Fintype F] [DecidablePred fun p : F × Fin 3 =>
    lam.IsBoundaryEdge (lam.side p.1 p.2)] (W : FramedWeb (𝓡∂ 2) S n) :
    ∑ p : {p : F × Fin 3 // lam.IsBoundaryEdge (lam.side p.1 p.2)},
      {z ∈ W.carrier | z.1 ∈ lam.edgeSet (lam.side p.1.1 p.1.2)}.ncard =
        {z ∈ W.carrier | z.1 ∈ (𝓡∂ 2).boundary S}.ncard := by
  have h : {z ∈ W.carrier | z.1 ∈ (𝓡∂ 2).boundary S} =
      ⋃ p : {p : F × Fin 3 // lam.IsBoundaryEdge (lam.side p.1 p.2)},
        {z ∈ W.carrier | z.1 ∈ lam.edgeSet (lam.side p.1.1 p.1.2)} := by
    rw [lam.boundary_eq_iUnion_edgeSet]
    ext z
    simp only [mem_iUnion]
    constructor
    · rintro ⟨hz, hzb⟩
      obtain ⟨e, he, hze⟩ := hzb
      obtain ⟨f, k, rfl⟩ := lam.side_surjective e
      exact ⟨⟨(f, k), he⟩, hz, hze⟩
    · rintro ⟨p, hz, hze⟩
      exact ⟨hz, _, p.2, hze⟩
  have hsub : ∀ p : {p : F × Fin 3 // lam.IsBoundaryEdge (lam.side p.1 p.2)},
      {z ∈ W.carrier | z.1 ∈ lam.edgeSet (lam.side p.1.1 p.1.2)}.Finite := fun p =>
    W.finite_carrier_boundary.subset (h ▸ subset_iUnion (fun p : {p : F × Fin 3 //
      lam.IsBoundaryEdge (lam.side p.1 p.2)} => {z ∈ W.carrier |
        z.1 ∈ lam.edgeSet (lam.side p.1.1 p.1.2)}) p)
  rw [h, ncard_iUnion_of_finite hsub fun p q hpq => disjoint_left.2 fun z hz hz' => ?_,
    finsum_eq_sum_of_fintype]
  have hne : lam.side p.1.1 p.1.2 ≠ lam.side q.1.1 q.1.2 := fun h =>
    hpq (Subtype.ext (q.2.unique (y₁ := p.1) (y₂ := q.1) h rfl))
  exact disjoint_left.1 (lam.edgeSet_disjoint hne) hz.2 hz'.2

/-- **Isotopic webs with as many crossings with the interior edges** have as many points on the
sides of the faces. -/
theorem sidePoints_eq_of_isotopic [T2Space S] [Fintype F] (hn : 2 ≤ n) (hW : W.Isotopic W')
    (h : ∀ f k, ¬ lam.IsBoundaryEdge (lam.side f k) →
      {z ∈ W'.carrier | z.1 ∈ lam.edgeSet (lam.side f k)}.ncard =
        {z ∈ W.carrier | z.1 ∈ lam.edgeSet (lam.side f k)}.ncard) :
    sidePoints lam W' = sidePoints lam W := by
  classical
  have key : ∀ V : FramedWeb (𝓡∂ 2) S n, sidePoints lam V =
      ∑ k, (V.states k).ncard + ∑ p : {p : F × Fin 3 // ¬ lam.IsBoundaryEdge (lam.side p.1 p.2)},
        {z ∈ V.carrier | z.1 ∈ lam.edgeSet (lam.side p.1.1 p.1.2)}.ncard := fun V => by
    rw [← ncard_boundary_eq_sum, ← sum_boundary_sides (lam := lam),
      Fintype.sum_subtype_add_sum_subtype (fun p : F × Fin 3 =>
        lam.IsBoundaryEdge (lam.side p.1 p.2)) fun p : F × Fin 3 =>
          {z ∈ V.carrier | z.1 ∈ lam.edgeSet (lam.side p.1 p.2)}.ncard, Fintype.sum_prod_type]
    rfl
  have hbc : IsClosed ((𝓡∂ 2).boundary S) := by
    have := lam.finite_edges
    rw [lam.boundary_eq_iUnion_edgeSet]
    exact (toFinite _).isClosed_biUnion fun e _ => lam.isClosed_edgeSet e
  rw [key, key]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => (hW.ncard_states_eq hn hbc k).symm
  · exact Finset.sum_congr rfl fun p _ => h _ _ p.2

/-- **From the edges to the faces.**  A web in standard position at the edges is isotopic to one in
standard position with the same strands at the ports. -/
theorem exists_isPlaced_of_ports [Fintype F] (hk : IsFaceCharts o lam κ)
    (hε : ∀ f k g l, (f, k) ≠ (g, l) → lam.side f k = lam.side g l → ε f k = -ε g l)
    (hw : ∀ f k g l, (f, k) ≠ (g, l) → lam.side f k = lam.side g l →
      w g l = ((w f k).map not).reverse) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    (hB : HasBoundaryPorts lam κ ε w δ W) (hI : HasInteriorPorts lam κ ε w δ W) :
    ∃ (v : F → List Bool) (W' : FramedWeb (𝓡∂ 2) S n), W.Isotopic W' ∧ IsPlaced lam κ ε w v W' ∧
      ∀ f, W'.HasPicture (thickChart (κ f) (ε f)) {p | p 0 ∈ Ioo (0 : ℝ) (1 / 4)}
        (bottomPicture n (w f) (v f)) (bottomVertices (v f)) fun _ => ∅ := by
  classical
  have := lam.t2Space
  have := lam.secondCountableTopology
  have := Manifold.locallyCompact_of_finiteDimensional (M := S) (𝓡∂ 2)
  have := lam.finite_edges
  have hbc : IsClosed ((𝓡∂ 2).boundary S) := by
    rw [lam.boundary_eq_iUnion_edgeSet]
    exact (toFinite _).isClosed_biUnion fun e _ => lam.isClosed_edgeSet e
  have hic : IsClosed lam.interiorEdgeSet := isClosed_iUnion_of_finite fun e =>
    lam.isClosed_edgeSet e
  -- the vertices
  have hvd : Disjoint (Prod.fst '' W.vertices) ((𝓡∂ 2).boundary S ∪ lam.interiorEdgeSet) := by
    rw [disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ (hpb | hpi)
    · obtain ⟨nC, nE, c, e, s, -, -, hv', -⟩ := W.exists_param
      rw [hv'] at hp
      exact disjoint_left.1 ((𝓡∂ 2).disjoint_interior_boundary (M := S)) hp.1 hpb
    · exact hI.notMem_vertices hδ0 hpi hp
  obtain ⟨U, M, hU, hM, hvU, hbM, hUM⟩ := normal_separation
    (W.finite_vertices.image Prod.fst).isClosed (hbc.union hic) hvd
  obtain ⟨W₁, hW₁, hlin, hv₁, -, hf₁⟩ := exists_isotopic_hasLinearVertices o W
    (hU.preimage continuous_fst) (image_subset_iff.1 hvU)
  have hf₁' : W₁.frames ∩ pairsOver (Prod.fst ⁻¹' M) = W.frames ∩ pairsOver (Prod.fst ⁻¹' M) :=
    inter_eq_of_sdiff_eq hf₁ ((hUM.symm.preimage Prod.fst).preimage Sigma.fst)
  have hev := (hI.eventually_congr hk hδ0 hM hf₁' hδ (subset_union_right.trans hbM) hv₁).and
    (hB.eventually_congr hk hδ0 hM hf₁' (subset_union_left.trans hbM))
  obtain ⟨r, ⟨hI₁, hB₁⟩, hr0, hr⟩ :=
    (hev.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  obtain ⟨W₂, hW₂, hag, hpic⟩ :=
    exists_isotopic_forall_hasBottom hk hB₁ hI₁ hr0 hr.le hlin Finset.univ
  choose v hv using fun f => hpic f (Finset.mem_univ f)
  simp only [Finset.mem_univ, iUnion_true] at hag
  exact ⟨v, W₂, .trans _ _ _ hW₁ hW₂, isPlaced_of_forall hk hε hw hag hB₁ hI₁ hr0 hr.le hv⟩

/-- **Webs of a triangulated surface have a standard position.**  A web that is transverse to the
interior edges is isotopic to one in standard position with as many points on the sides of the
faces, on every interior side first the strands that enter the face there. -/
theorem exists_isPlaced [Fintype F] (hn : 2 ≤ n) (hlam : lam.IsSmooth (𝓡∂ 2) o)
    (hk : IsFaceCharts o lam κ)
    (hε : ∀ f k g l, (f, k) ≠ (g, l) → lam.side f k = lam.side g l → ε f k = -ε g l)
    (hε' : ∀ f k, ε f k = 1 ∨ ε f k = -1) (W : FramedWeb (𝓡∂ 2) S n)
    (hW : W.IsTransverse lam.interiorEdgeSet) :
    ∃ (w : F → Fin 3 → List Bool) (v : F → List Bool) (W' : FramedWeb (𝓡∂ 2) S n),
      W.Isotopic W' ∧ IsPlaced lam κ ε w v W' ∧
      (∀ f, W'.HasPicture (thickChart (κ f) (ε f)) {p | p 0 ∈ Ioo (0 : ℝ) (1 / 4)}
        (bottomPicture n (w f) (v f)) (bottomVertices (v f)) fun _ => ∅) ∧
      sidePoints lam W' = sidePoints lam W ∧
      (∀ f k g l, (f, k) ≠ (g, l) → lam.side f k = lam.side g l →
        w g l = ((w f k).map not).reverse) ∧
      ∀ f k, ¬ lam.IsBoundaryEdge (lam.side f k) →
        ∃ a b, w f k = List.replicate a true ++ List.replicate b false := by
  classical
  have := lam.t2Space
  have := lam.secondCountableTopology
  have := Manifold.locallyCompact_of_finiteDimensional (M := S) (𝓡∂ 2)
  have := lam.finite_edges
  have hbc : IsClosed ((𝓡∂ 2).boundary S) := by
    rw [lam.boundary_eq_iUnion_edgeSet]
    exact (toFinite _).isClosed_biUnion fun e _ => lam.isClosed_edgeSet e
  have hic : IsClosed lam.interiorEdgeSet := isClosed_iUnion_of_finite fun e =>
    lam.isClosed_edgeSet e
  have hbi : Disjoint ((𝓡∂ 2).boundary S) lam.interiorEdgeSet := by
    rw [lam.boundary_eq_iUnion_edgeSet]
    simp only [disjoint_iUnion_left]
    exact fun e he => disjoint_iUnion_right.2 fun e' => lam.edgeSet_disjoint fun h => e'.2 (h ▸ he)
  -- the edges
  obtain ⟨wi, δ₁, W₁, hδ₁, hδ₁', hW₁, hI, hlen, hsort, hword⟩ :=
    exists_isotopic_hasInteriorPorts hlam hk hε W hW
  obtain ⟨N, M, hN, hM, hbN, hiM, hNM⟩ := normal_separation hbc hic hbi
  obtain ⟨wb, δ₂, W₂, hδ₂, hW₂, hB, hv₂, hf₂⟩ :=
    exists_isotopic_hasBoundaryPorts hk (fun f k _ => hε' f k) W₁ hN hbN
  have hf₂' : W₂.frames ∩ pairsOver (Prod.fst ⁻¹' M) = W₁.frames ∩ pairsOver (Prod.fst ⁻¹' M) :=
    inter_eq_of_sdiff_eq hf₂ ((hNM.symm.preimage Prod.fst).preimage Sigma.fst)
  obtain ⟨δ, ⟨hI₂, hB₂⟩, hδ0, hδ⟩ := (((hI.eventually_congr hk hδ₁ hM hf₂' hδ₁'.le hiM hv₂).and
    (hB.eventually_congr hk hδ₂ isOpen_univ rfl (subset_univ _))).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  let w : F → Fin 3 → List Bool := fun f k =>
    if lam.IsBoundaryEdge (lam.side f k) then wb f k else wi f k
  have hwi : ∀ f k, ¬ lam.IsBoundaryEdge (lam.side f k) → w f k = wi f k := fun f k h => if_neg h
  have hwb : ∀ f k, lam.IsBoundaryEdge (lam.side f k) → w f k = wb f k := fun f k h => if_pos h
  have hw : ∀ f k g l, (f, k) ≠ (g, l) → lam.side f k = lam.side g l →
      w g l = ((w f k).map not).reverse := fun f k g l hne hs => by
    have hb : ¬ lam.IsBoundaryEdge (lam.side f k) := fun h =>
      hne (h.unique (y₁ := (f, k)) (y₂ := (g, l)) rfl hs.symm)
    rw [hwi f k hb, hwi g l (hs ▸ hb), hword f k g l hne hs]
  obtain ⟨v, W₃, hW₃, h1, h2⟩ := exists_isPlaced_of_ports (w := w) hk hε hw hδ0 hδ.le
    ⟨fun f k hb => (hwb f k hb).symm ▸ hB₂.picture f k hb, hB₂.ends⟩
    ⟨fun f k hb => (hwi f k hb).symm ▸ hI₂.picture f k hb, hI₂.crossings⟩
  have hiso : W.Isotopic W₃ := .trans _ _ _ hW₁ (.trans _ _ _ hW₂ hW₃)
  exact ⟨w, v, W₃, hiso, h1, h2, sidePoints_eq_of_isotopic hn hiso fun f k hb =>
    (h1.ncard_side hk f k).trans (hwi f k hb ▸ hlen f k hb), hw,
    fun f k hb => hwi f k hb ▸ hsort f k hb⟩

end FurtherTheorems.SLnInjective
