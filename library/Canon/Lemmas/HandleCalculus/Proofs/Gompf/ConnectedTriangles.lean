/-
Maps close to a homeomorphism with connected fibres over the triangles.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.ConnectedCells
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.DisjointTubes
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.Edges
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.JoinedTriangles
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.SkeletonGraph
import Canon.Lemmas.Topology.ConnectedNeighbourhood

/-!
# Connected fibres over the triangles

A homeomorphism of closed four-manifolds that preserves the orientations is homotopic, by a small
homotopy, to a map which is standard over the edges of a given triangulation and regular over its
triangles, and for which the part over each triangle is connected.

## Main result

* `HandleCalculus.Gompf.exists_isConnected_triangles`
-/

open Set Function Filter Topology Metric
open HandleCalculus.Wall (ClosedFour)
open EulerVect (coords carrier continuous_coords coords_injective mem_simplex_iff_carrier_subset)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {M N : ClosedFour} {T : TriangulationB N.carrier}

variable (T) in
/-- Points with close barycentric coordinates are close. -/
theorem exists_forall_dist_coords_lt (h : C(M.carrier, N.carrier))
    {O : Set (M.carrier × N.carrier)} (hO : IsOpen O) (hhO : ∀ x, (x, h x) ∈ O) :
    ∃ δ > 0, ∀ x q, dist (coords T q) (coords T (h x)) < δ → (x, q) ∈ O := by
  have hc := continuous_coords (T := T)
  rcases Oᶜ.eq_empty_or_nonempty with h0 | h0
  · exact ⟨1, one_pos, fun x q _ => compl_empty_iff.1 h0 ▸ mem_univ _⟩
  · obtain ⟨p, hp, hmin⟩ := hO.isClosed_compl.isCompact.exists_isMinOn h0
      (f := fun p => dist (coords T p.2) (coords T (h p.1))) (by fun_prop)
    refine ⟨_, dist_pos.2 fun he => hp ?_, fun x q hq => by_contra fun hn => (hmin hn).not_gt hq⟩
    have := hhO p.1
    rwa [← coords_injective he] at this

/-- **Connected fibres over the triangles.**  A homeomorphism that preserves the orientations is
homotopic to a map with its graph in a given neighbourhood of that of the homeomorphism, which is
standard over the edges and regular over the triangles, and for which the part over each triangle is
connected. -/
theorem exists_isConnected_triangles (hT : T.IsOfClass (𝓡∂ 4) ∞) {h : M.carrier ≃ₜ N.carrier}
    (hh : M.orientation.HomeomorphPreserves N.orientation h) {O : Set (M.carrier × N.carrier)}
    (hO : IsOpen O) (hhO : ∀ x, (x, h x) ∈ O) :
    ∃ G : C(M.carrier, N.carrier), (h : C(M.carrier, N.carrier)).Homotopic G ∧
      (∀ x, (x, G x) ∈ O) ∧ IsStandardOver G (skeleton T 2) ∧ ∀ s : T.Simplex 2,
        (∀ y, G y ∈ T.simplex s.1 → IsStandardAt G (G y) ∨ IsRegularOver G (T.simplex s.1) y) ∧
        IsConnected (G ⁻¹' T.simplex s.1) := by
  have hc := continuous_coords (T := T)
  obtain ⟨δ, hδ, hδO⟩ := exists_forall_dist_coords_lt T (h : C(M.carrier, N.carrier)) hO hhO
  set O' : Set (M.carrier × N.carrier) := {p | dist (coords T p.2) (coords T (h p.1)) < δ / 2}
  have hO' : IsOpen O' := isOpen_lt (by fun_prop) continuous_const
  obtain ⟨S, O₁, hS, hO₁, hhO₁, -, hjoin⟩ := exists_joined_triangles_of_homeomorph hT h hO'
    fun x => by simpa [O'] using hδ
  -- standard over the edges
  have hgraph := (isGraph_skeleton hT).union_of_finite (hS.sdiff (t := skeleton T 2)) fun s w hw =>
    hw.2 (graph_skeleton T ▸ .inr (mem_iUnion.2 ⟨s, mem_range_self w⟩))
  obtain ⟨G₀, hG₀, hG₀O, hG₀s⟩ := hgraph.exists_isStandardOver hh hO₁ hhO₁
  have hG₀S : IsStandardOver G₀ (skeleton T 2 ∪ S) := hG₀s.mono fun q hq => by
    by_cases hq2 : q ∈ skeleton T 2
    · exact (graph_skeleton T ▸ hq2 : q ∈ graph _ _).imp_left .inl
    · exact .inl (.inr ⟨hq.resolve_left hq2, hq2⟩)
  -- regular over the triangles
  obtain ⟨U, hU, hSU, hUG⟩ := normal_exists_closure_subset
    ((isClosed_skeleton T 2).union hS.isClosed) (isOpen_setOf_isStandardAt G₀.continuous) hG₀S
  obtain ⟨φ, hφ, hφd, hφU, hφe, hφW⟩ := exists_simplexTubes hT (k := 2) (l := 2) rfl hU
    (subset_union_left.trans hSU) (W := {p | dist (coords T p.2) (coords T p.1) < δ / 2})
    (isOpen_lt (by fun_prop) continuous_const) fun q => by simpa using hδ
  obtain ⟨G₁, hG₁, hG₁s, hG₁O, hG₁U, hG₁r⟩ := exists_regular_cells (fun s => (hφ s).toIsCellTube)
    isClosed_closure (fun s x hx => subset_closure (hφe s ⟨(x, 0), ⟨hx.ge, rfl⟩, rfl⟩))
    (fun s t x x' hst _ _ he => disjoint_left.1 (hφd hst) (mem_range_self (x, 0))
      (he ▸ mem_range_self (x', 0))) (f := G₀) hUG hO₁ hG₀O
  have hr₁ : ∀ s y, G₁ y ∈ φ s '' {p | p.2 = 0} →
      Surjective (mfderiv (𝓡∂ 4) (𝓡 2) (fun y => (invFun (φ s) (G₁ y)).2) y) := by
    rintro s y ⟨⟨x, v⟩, hv, hy⟩
    obtain rfl : v = 0 := hv
    rcases le_total ‖x‖ 1 with hx | hx
    · exact hG₁r s y x hx hy.symm
    · exact (hφ s).surjective_mfderiv (hG₁U.isLocalDiffeomorphAt
        (subset_closure (hφe s ⟨(x, 0), ⟨hx, rfl⟩, hy⟩))) ⟨_, hy⟩
  -- the parts over the triangles are joined
  have hUS : skeleton T 2 ∪ S ⊆ closure U := hSU.trans subset_closure
  obtain ⟨G₂, hG₂, hG₂O, hG₂₁, hG₂D⟩ := hjoin G₁ (hG₀.trans hG₁).symm hG₁O
    (hG₁U.mono (subset_union_left.trans hUS)) (hG₁U.mono (subset_union_right.trans hUS))
    (fun s y hy => (hφU s hy).imp (fun h1 => hG₁U _ (subset_closure h1)) fun ⟨p, hp, hpy⟩ =>
      ⟨φ s, (hφ s).toIsCellTube, (hφ s).mem_simplex_iff, ⟨p, hpy⟩, .of_forall fun z => hG₁s z,
        hr₁ s y ⟨p, hp.2, hpy⟩⟩) φ hφ
  have hφT : ∀ s, φ s '' {p | p.2 = 0} ⊆ T.simplex s.1 := by
    rintro s _ ⟨p, hp, rfl⟩
    exact ((hφ s).mem_simplex_iff p).2 hp
  have hT3 : ∀ s : T.Simplex 2, T.simplex s.1 ⊆ skeleton T 3 := fun s q hq =>
    (Finset.card_le_card (mem_simplex_iff_carrier_subset.1 hq)).trans s.2.2.le
  have hφ3 : ∀ s, φ s '' {p | p.2 = 0} ⊆ skeleton T 3 := fun s => (hφT s).trans (hT3 s)
  have : LocallyConnectedSpace M.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 4) M.carrier
  have hD : ∀ s, ∃ C, IsCompact C ∧ IsPreconnected C ∧
      G₂ ⁻¹' (φ s '' (closedBall 0 1 ×ˢ {0})) ⊆ C ∧ MapsTo G₂ C (range (φ s)) := fun s => by
    obtain ⟨D, hD, hDG, hDφ⟩ := hG₂D s
    rcases (G₂ ⁻¹' (φ s '' (closedBall 0 1 ×ˢ {0}))).eq_empty_or_nonempty with h0 | ⟨a, ha⟩
    · exact ⟨∅, isCompact_empty, isPreconnected_empty, h0.subset, mapsTo_empty _ _⟩
    · have hQ : IsClosed (φ s '' (closedBall 0 1 ×ˢ {0})) :=
        (((isCompact_closedBall _ _).prod isCompact_singleton).image
          (hφ s).isLocalDiffeomorph.contMDiff.continuous).isClosed
      have haD : a ∈ G₂ ⁻¹' range (φ s) := hDφ (hDG ha)
      obtain ⟨W, -, hW, hGW, hWc, hWD⟩ :=
        Manifold.exists_isCompact_isPreconnected_superset_of_isOpen
          ((hφ s).isOpen_range.preimage G₂.continuous).connectedComponentIn
          isPreconnected_connectedComponentIn (hQ.preimage G₂.continuous).isCompact
          (hDG.trans (hD.subset_connectedComponentIn (hDG ha) hDφ)) (mem_connectedComponentIn haD)
      exact ⟨closure W, hWc, hW.closure, hGW.trans subset_closure,
        fun x hx => connectedComponentIn_subset (G₂ ⁻¹' range (φ s)) a (hWD hx)⟩
  choose C hC hCc hCG hCφ using hD
  -- the map is made smooth
  obtain ⟨G₃, hG₃, hG₃s, hG₃O, hG₃₂⟩ := exists_contMDiff_eventuallyEq (isClosed_skeleton T 3)
    (f := G₂) (fun y hy => (hG₂₁ y (.inr hy)).eventuallyEq_nhds.mono fun z hz =>
      (hG₁s z).congr_of_eventuallyEq hz) (P := O' ∩ ⋂ s, (C s ×ˢ (range (φ s))ᶜ)ᶜ)
    (hO'.inter (isOpen_iInter_of_finite fun s =>
      ((hC s).isClosed.prod (hφ s).isOpen_range.isClosed_compl).isOpen_compl))
    fun y => ⟨hG₂O y, mem_iInter.2 fun s hs => hs.2 (hCφ s hs.1)⟩
  have hG₃₁ : ∀ y, G₁ y ∈ skeleton T 3 ∨ G₃ y ∈ skeleton T 3 → G₃ =ᶠ[𝓝 y] G₁ := by
    rintro y (hy | hy)
    · have h1 := hG₂₁ y (.inl hy)
      exact (hG₃₂ y (.inl (h1.eq_of_nhds ▸ hy))).trans h1
    · have h1 := hG₃₂ y (.inr hy)
      exact h1.trans (hG₂₁ y (.inr (h1.eq_of_nhds ▸ hy)))
  -- the parts over the triangles are made connected
  obtain ⟨G, hG, hGφ, hGx, hGc⟩ := exists_isPreconnected_cells (fun s => (hφ s).toIsCellTube) hφd
    one_lt_two two_ne_zero (f := G₃) (fun s => ⟨fun y _ => hG₃s y, fun y hy => by
      have h1 := hG₃₁ y (.inr (hφ3 s hy))
      have h2 : (fun y => (invFun (φ s) (G₃ y)).2) =ᶠ[𝓝 y] fun y => (invFun (φ s) (G₁ y)).2 :=
        h1.fun_comp fun q => (invFun (φ s) q).2
      rw [h2.mfderiv_eq]
      exact hr₁ s y (h1.eq_of_nhds ▸ hy)⟩)
    (fun s => (hG₁U.mono ((hφe s).trans subset_closure)).of_eventuallyEq fun y hy =>
      hG₃₁ y (hy.imp (fun h => hφ3 s (image_mono (fun p hp => hp.2) h))
        fun h => hφ3 s (image_mono (fun p hp => hp.2) h)))
    (fun s => ⟨C s, hCc s, fun y hy => hCG s (by
      rw [mem_preimage, ← (hG₃₂ y (.inr (hφ3 s (image_mono (fun p hp => hp.2) hy)))).eq_of_nhds]
      exact hy), fun y hy => by_contra fun h => mem_iInter.1 (hG₃O y).2 s ⟨hy, h⟩⟩)
  have hGB : IsStandardOver G (skeleton T 3 ∩ closure U ∩ {q | ∀ s, q ∉ range (φ s)}) := by
    refine (hG₁U.mono fun q hq => hq.1.2).of_eventuallyEq fun y hy => ?_
    rcases hy with hy | hy
    · have h1 := hG₃₁ y (.inl hy.1.1)
      exact (hGφ y (.inl fun s => h1.eq_of_nhds ▸ hy.2 s)).trans h1
    · have h1 := hGφ y (.inr hy.2)
      exact h1.trans (hG₃₁ y (.inr (h1.eq_of_nhds ▸ hy.1.1)))
  have hGh : (h : C(M.carrier, N.carrier)).Homotopic G :=
    hG₀.trans (hG₁.trans (hG₂.trans (hG₃.trans hG)))
  refine ⟨G, hGh, fun x => hδO x _ ?_, hGB.mono fun q hq => ?_, fun s => ?_⟩
  · have h1 : dist (coords T (G₃ x)) (coords T (h x)) < δ / 2 := (hG₃O x).1
    rcases hGx x with h2 | ⟨s, u, v, v', h2, h3⟩
    · rw [h2]
      exact h1.trans (half_lt_self hδ)
    · have h4 : dist (coords T (φ s (u, v'))) (coords T (φ s (u, v))) < δ / 2 := hφW s u v v'
      rw [← h2, ← h3] at h4
      exact (dist_triangle _ _ _).trans_lt ((add_lt_add h4 h1).trans_eq (add_halves δ))
  · exact ⟨⟨Nat.le_succ_of_le hq, hUS (.inl hq)⟩,
      fun s => disjoint_left.1 (hφ s).disjoint_skeleton hq⟩
  have hGs : IsStandardOver G (T.simplex s.1 \ range (φ s)) := hGB.mono fun q hq => by
    refine ⟨⟨hT3 s hq.1, (hφU s hq.1).elim (fun h => subset_closure h)
      fun ⟨p, _, hp⟩ => (hq.2 ⟨p, hp⟩).elim⟩, ?_⟩
    rintro t ⟨p, rfl⟩
    obtain rfl : t = s := Subtype.ext (Finset.eq_of_subset_of_card_le
      (((hφ t).subset_carrier p).trans (mem_simplex_iff_carrier_subset.1 hq.1))
      (by rw [s.2.2, t.2.2]))
    exact hq.2 ⟨p, rfl⟩
  have hsurj := surjective_of_homotopic_homeomorph h hGh.symm
  refine ⟨fun y hy => ?_, ?_, ?_⟩
  · by_cases hyφ : G y ∈ range (φ s)
    · obtain ⟨p, hp⟩ := id hyφ
      refine .inr ⟨φ s, (hφ s).toIsCellTube, (hφ s).mem_simplex_iff, hyφ, ?_,
        (hGc s).1.surjective_mfderiv y ⟨p, ((hφ s).mem_simplex_iff p).1 (hp ▸ hy), hp⟩⟩
      filter_upwards [((hφ s).isOpen_range.preimage G.continuous).mem_nhds hyφ] with z hz
      exact (hGc s).1.contMDiffAt z hz
    · exact .inl (hGs _ ⟨hy, hyφ⟩)
  · obtain ⟨y, hy⟩ := hsurj (φ s 0)
    exact ⟨y, hφT s ⟨0, rfl, hy.symm⟩⟩
  · have hTφ : T.simplex s.1 \ φ s '' {p | p.2 = 0} ⊆ T.simplex s.1 \ range (φ s) :=
      fun q hq => ⟨hq.1, fun ⟨p, hp⟩ => hq.2 ⟨p, ((hφ s).mem_simplex_iff p).1 (hp ▸ hq.1), hp⟩⟩
    have : Nonempty N.carrier := ⟨φ s 0⟩
    refine isPreconnected_preimage_of_subset G.continuous G.continuous.isClosedMap hsurj
      (isClosed_simplex s.1) ?_ (hφT s) ⟨φ s 0, mem_image_of_mem _ rfl⟩ (hGc s).2
      (hGs.injOn.mono (preimage_mono hTφ))
    convert EulerVect.isPreconnected_setOf_carrier_between (T := T) ∅ s.2.1 using 1
    ext q
    exact ⟨fun h => ⟨Finset.empty_subset _, mem_simplex_iff_carrier_subset.1 h⟩,
      fun h => mem_simplex_iff_carrier_subset.2 h.2⟩

end HandleCalculus.Gompf
