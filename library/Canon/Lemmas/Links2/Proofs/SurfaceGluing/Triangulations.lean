/-
Triangulations of a cut surface and of its pieces, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.IdealTriangulation.GluingMap
import Canon.Lemmas.Surface.Cut.Smooth
import Canon.Lemmas.Surface.IdealTriangulation.PositiveFace
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.EdgeInjective
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.Proper
import Canon.QuantumTrace.Gluing

/-!
# Triangulations of the pieces of a cut surface

Let a triangulated surface with marked points be cut along some edges of its triangulation. In the
proofs the pieces carry triangulations whose edges map to edges of the surface. Officially a
triangulation glues ideal triangles along their sides. An official triangulation of the surface
with the given edges lifts to official triangulations of the pieces, again with the given edges. If
the surface is cut along one edge, it is glued from its one or two pieces in the official sense.

## Main results

* `Published2.Links.SurfaceGluing.exists_edges_over_cut`: the two edges over a cut.
* `Published2.Links.SurfaceGluing.exists_triangulations`: triangulations lift to the pieces.
* `Published2.Links.SurfaceGluing.exists_selfGluing`: the surface is glued from one piece.
* `Published2.Links.SurfaceGluing.exists_gluing`: the surface is glued from two pieces.
-/

open Set Filter Function Topology Surface Module
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.SurfaceGluing

/-- A continuous map of the ideal triangle is a smooth positive face if it is one after a smooth map
of surfaces that preserves the orientations. -/
theorem isPositiveFace_of_comp {S₁ S : Type*} [TopologicalSpace S₁]
    [ChartedSpace (EuclideanHalfSpace 2) S₁] [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o₁ : Manifold.Orientation (𝓡∂ 2) S₁} {o : Manifold.Orientation (𝓡∂ 2) S} {j : S₁ → S}
    (hj : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ j) (hp : o₁.Preserves o j)
    {hdim : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2} {φ : idealTriangle → S₁}
    (hφc : Continuous φ) (hφ : IsPositiveFace o hdim (j ∘ φ)) : IsPositiveFace o₁ hdim φ := by
  classical
  have hbij (x) : Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) j x) := by
    obtain ⟨A, hA, -⟩ := hp x
    exact (funext hA : ⇑A = mfderiv (𝓡∂ 2) (𝓡∂ 2) j x) ▸ A.bijective
  have ho := Manifold.Orientation.eq_comap_of_preserves (hj.of_le (by simp)) hbij hp
  obtain ⟨g, hg, hsm, hb⟩ := hφ
  let g₁ : EuclideanSpace ℝ (Fin 2) → S₁ := fun p =>
    if hp : planeToTriangle p ∈ idealTriangle then φ ⟨planeToTriangle p, hp⟩
    else φ IdealRealization.centre
  have hg₁ (p) (hp : planeToTriangle p ∈ idealTriangle) : g₁ p = φ ⟨planeToTriangle p, hp⟩ :=
    dif_pos hp
  have hproj : ∀ p ∈ planeToTriangle ⁻¹' idealTriangle, g p = (j ∘ g₁) p := fun p hp => by
    rw [comp_apply, hg₁ p hp, hg p hp]
    rfl
  have hg₁c : ContinuousOn g₁ (planeToTriangle ⁻¹' idealTriangle) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hφc.comp ((continuous_planeToTriangle.comp continuous_subtype_val).subtype_mk
      fun p => p.2)).congr fun p => (hg₁ p p.2).symm
  have hsm₁ := Canon.contMDiffOn_of_comp_eq uniqueDiffOn_planeTriangle hj hbij hsm hg₁c
    fun p hp => (hproj p hp).symm
  refine ⟨g₁, hg₁, hsm₁, fun p hp => ?_⟩
  obtain ⟨b, hb1, hb2⟩ := hb p hp
  have hchain : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) g
      (planeToTriangle ⁻¹' idealTriangle) p =
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) j (g₁ p)).comp
        (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) g₁
          (planeToTriangle ⁻¹' idealTriangle) p) := by
    rw [mfderivWithin_congr hproj (hproj p hp)]
    exact mfderiv_comp_mfderivWithin p (hj.mdifferentiableAt (by simp))
      ((hsm₁ p hp).mdifferentiableWithinAt (by simp))
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_planeTriangle p hp))
  let A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearEquiv.ofBijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) j (g₁ p)).toLinearMap (hbij (g₁ p))
  let b' : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := b
  refine ⟨b'.map A.symm, fun i => ?_, ?_⟩
  · have hA : b' i = A (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) g₁
        (planeToTriangle ⁻¹' idealTriangle) p (EuclideanSpace.single i (1 : ℝ))) := by
      change b i = mfderiv (𝓡∂ 2) (𝓡∂ 2) j (g₁ p)
        (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) g₁
          (planeToTriangle ⁻¹' idealTriangle) p (EuclideanSpace.single i (1 : ℝ)))
      rw [hb1 i, hchain]
      rfl
    exact (Basis.map_apply b' A.symm i).trans (A.symm_apply_eq.2 hA)
  · have e1 : o₁.toFun (g₁ p) = (Orientation.congr A).symm (o.toFun (j (g₁ p))) := by
      rw [ho]
      rfl
    have e2 : j (g₁ p) = g p := (hproj p hp).symm
    rw [e1, e2, ← hb2]
    exact (Orientation.congr_symm_reindex_orientation A hdim hdim b').symm

/-- A connected surface stays connected without its marked points. -/
theorem connectedSpace_punctured (S : Canon.MarkedSurface) [ConnectedSpace S.carrier] :
    ConnectedSpace S.punctured := by
  have hF (x : S.carrier) : ∀ᶠ z in 𝓝[≠] x, z ∈ (S.punctured : Set S.carrier) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((S.marked.finite_toSet.sdiff
      (t := {x})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl), self_mem_nhdsWithin]
      with z hz hzx h
    exact hz ⟨h, hzx⟩
  have hbot (x : S.carrier) := Canon.MarkedSurface.neBot_nhdsWithin_compl x
  refine isConnected_iff_connectedSpace.1 ⟨(hF (Classical.arbitrary _)).exists,
    isPreconnected_iff_subset_of_disjoint.2 fun U V hU hV hUV hd => ?_⟩
  have hne (x : S.carrier) : ¬ ((∀ᶠ z in 𝓝[≠] x, z ∈ U) ∧ ∀ᶠ z in 𝓝[≠] x, z ∈ V) := fun h => by
    obtain ⟨z, ⟨hz, hzU⟩, hzV⟩ := (((hF x).and h.1).and h.2).exists
    exact hd.subset ⟨hz, hzU, hzV⟩
  have hcov (x : S.carrier) : (∀ᶠ z in 𝓝[≠] x, z ∈ U) ∨ ∀ᶠ z in 𝓝[≠] x, z ∈ V := by
    obtain ⟨W, hW, hWF, hc⟩ := Canon.MarkedSurface.exists_nhds_preconnected_diff x
      (eventually_nhdsWithin_iff.1 (hF x))
    have hsub : W \ {x} ⊆ (S.punctured : Set S.carrier) := fun z hz => hWF hz.1 hz.2
    exact (isPreconnected_iff_subset_of_disjoint.1 hc U V hU hV (hsub.trans hUV)
      (subset_empty_iff.1 fun z hz => hd.subset ⟨hsub hz.1, hz.2⟩)).imp
        (mem_of_superset (sdiff_mem_nhdsWithin_compl hW _))
        (mem_of_superset (sdiff_mem_nhdsWithin_compl hW _))
  refine (isPreconnected_iff_subset_of_disjoint.1 isPreconnected_univ _ _
    (isOpen_setOfPred_eventually_nhdsWithin (p := (· ∈ U)))
    (isOpen_setOfPred_eventually_nhdsWithin (p := (· ∈ V))) (fun x _ => hcov x)
    (subset_empty_iff.1 fun x hx => hne x hx.2)).imp (fun h x hx => ?_) fun h x hx => ?_
  · exact (hUV hx).resolve_right fun hxV =>
      hne x ⟨h trivial, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hxV)⟩
  · exact (hUV hx).resolve_left fun hxU =>
      hne x ⟨mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hxU), h trivial⟩

variable {S : Canon.MarkedSurface} {G : Canon.SurfaceGluing S} {T : Canon.IdealTriangulation S}
  {Tp : ∀ k, Canon.IdealTriangulation (G.piece k)}
  {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}

/-- A boundary point of a triangulated surface lies on an edge. -/
theorem exists_mem_edge_of_mem_boundary {M : Canon.MarkedSurface} (T : Canon.IdealTriangulation M)
    {x : M.punctured} (hx : (x : M.carrier) ∈ M.boundary) :
    ∃ e, (x : M.carrier) ∈ (T.edge e).inner := by
  rcases T.cover x with hm | he | ⟨f, v, hv, hvz⟩
  · exact absurd hm x.2
  · exact he
  · exact absurd hx (disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary
      (hvz ▸ T.face_mem_interior f hv))

/-- The points of the pieces over an edge lie on the edges over it. -/
theorem exists_mem_edge (h : G.IsCompatible T Tp π) {k : Fin G.numPieces}
    {x : (G.piece k).punctured} {i : Fin T.numEdges}
    (hx : (G.proj k x : S.carrier) ∈ (T.edge i).inner) :
    ∃ e, (x : (G.piece k).carrier) ∈ ((Tp k).edge e).inner ∧ π k e = i := by
  obtain ⟨himg, hsurj, -⟩ := h
  have key (e) (he : (x : (G.piece k).carrier) ∈ ((Tp k).edge e).inner) : π k e = i := by
    by_contra hne
    exact (T.edge_disjoint hne).notMem_of_mem_left ((himg k e).subset ⟨x, he, rfl⟩) hx
  by_cases hoff : G.proj k x ∈ G.offCut
  · obtain ⟨k', e, rfl⟩ := hsurj i
    obtain ⟨z, hz, hzx⟩ := (himg k' e).symm.subset hx
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj (G.eq_of_proj_eq (x := ⟨k, x⟩) (y := ⟨k', z⟩)
      (Subtype.ext hzx.symm) hoff)
    obtain rfl := eq_of_heq h2
    exact ⟨e, hz, rfl⟩
  · simp only [Canon.SurfaceGluing.offCut, mem_ofPred_eq, not_forall, not_not] at hoff
    obtain ⟨e, he⟩ := exists_mem_edge_of_mem_boundary (Tp k) ((G.fibre_cut _ hoff).2 ⟨k, x⟩ rfl)
    exact ⟨e, he, key e he⟩

/-- The projection is injective on each edge of a piece. -/
theorem eq_of_mem_edge (h : G.IsCompatible T Tp π) {k : Fin G.numPieces}
    {x y : (G.piece k).punctured} {e : Fin (Tp k).numEdges}
    (hx : (x : (G.piece k).carrier) ∈ ((Tp k).edge e).inner)
    (hy : (y : (G.piece k).carrier) ∈ ((Tp k).edge e).inner) (hxy : G.proj k x = G.proj k y) :
    x = y := by
  by_cases hoff : G.proj k x ∈ G.offCut
  · exact Canon.SurfaceGluing.eq_of_proj_eq_same hxy hoff
  have hb : ((Tp k).edge e).IsBoundary := by
    simp only [Canon.SurfaceGluing.offCut, mem_ofPred_eq, not_forall, not_not] at hoff
    exact ((Tp k).edge e).isInterior_or_isBoundary.resolve_left fun hint =>
      disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary (hint hx)
        ((G.fibre_cut _ hoff).2 ⟨k, x⟩ rfl)
  refine h.eq_of_sameBoundaryEdge ?_ hxy hoff
  have hpc : IsPreconnected
      ((↑) ⁻¹' ((Tp k).edge e).inner : Set (G.piece k).punctured) := by
    refine IsInducing.subtypeVal.isPreconnected_image.1 ((image_preimage_eq_of_subset ?_).symm ▸
      isPreconnected_Ioo.image _ (((Tp k).edge e).continuousOn.mono Ioo_subset_Icc_self))
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨⟨_, ((Tp k).edge e).notMem_marked t ht⟩, rfl⟩
  exact hpc.subset_connectedComponentIn (F := (𝓡∂ 2).boundary (G.piece k).punctured) hx
    (fun z hz => (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2 (hb hz)) hy

/-- **The two edges over a cut.** When a triangulated surface is cut along one of its edges, two
edges of the pieces lie over it, both on the boundary, and one edge lies over every other. -/
theorem exists_edges_over_cut (h : G.IsCompatible T Tp π) (hG : G.numCuts = 1) :
    ∃ p q : Σ k, Fin (Tp k).numEdges, p ≠ q ∧ ((Tp p.1).edge p.2).IsBoundary ∧
      ((Tp q.1).edge q.2).IsBoundary ∧
      ∀ a b : Σ k, Fin (Tp k).numEdges, π a.1 a.2 = π b.1 b.2 ↔
        a = b ∨ (a = p ∧ b = q) ∨ (a = q ∧ b = p) := by
  let On (a : Σ k, Fin (Tp k).numEdges) (x : Σ k, (G.piece k).punctured) : Prop :=
    ∃ z, x = ⟨a.1, z⟩ ∧ (z : (G.piece a.1).carrier) ∈ ((Tp a.1).edge a.2).inner
  have huniq {a b x} (ha : On a x) (hb : On b x) : a = b := by
    obtain ⟨k, a⟩ := a
    obtain ⟨l, b⟩ := b
    obtain ⟨z, rfl, hz⟩ := ha
    obtain ⟨w, hzw, hw⟩ := hb
    obtain ⟨rfl, hzw⟩ := Sigma.mk.inj hzw
    obtain rfl := eq_of_heq hzw
    by_contra hne
    exact disjoint_left.1 ((Tp k).edge_disjoint fun h => hne (congrArg (Sigma.mk k) h)) hz hw
  have hover (a : Σ k, Fin (Tp k).numEdges) {y : S.punctured}
      (hy : (y : S.carrier) ∈ (T.edge (π a.1 a.2)).inner) :
      ∃ x, On a x ∧ G.proj x.1 x.2 = y := by
    obtain ⟨z, hz, hzy⟩ := (h.1 a.1 a.2).symm.subset hy
    exact ⟨_, ⟨z, rfl, hz⟩, Subtype.ext hzy⟩
  let c : Fin G.numCuts := ⟨0, hG ▸ Nat.one_pos⟩
  have hc (c') : c' = c := Fin.ext (by have := c'.isLt; show c'.val = 0; omega)
  obtain ⟨i, hi⟩ := h.2.2 c
  obtain ⟨y, hy⟩ := (T.edge i).inner_nonempty
  have hyS : y ∈ S.punctured := by
    obtain ⟨t, ht, rfl⟩ := hy
    exact (T.edge i).notMem_marked t ht
  lift y to S.punctured using hyS
  obtain ⟨hcard, hbd⟩ := G.fibre_cut y ⟨c, hi ▸ hy⟩
  obtain ⟨x, x', hne, he⟩ := ncard_eq_two.1 hcard
  have hx : G.proj x.1 x.2 = y := he.symm.subset (mem_insert x {x'})
  have hx' : G.proj x'.1 x'.2 = y := he.symm.subset (mem_insert_of_mem x rfl)
  have hfib (u : Σ k, (G.piece k).punctured) (hu : G.proj u.1 u.2 = y) : u = x ∨ u = x' :=
    he.subset hu
  have hedge (x : Σ k, (G.piece k).punctured) (hx : G.proj x.1 x.2 = y) :
      ∃ p : Σ k, Fin (Tp k).numEdges, On p x ∧ π p.1 p.2 = i ∧ ((Tp p.1).edge p.2).IsBoundary := by
    obtain ⟨e, he, hπ⟩ := exists_mem_edge h (x := x.2) (hx ▸ hy)
    exact ⟨⟨x.1, e⟩, ⟨x.2, rfl, he⟩, hπ, ((Tp x.1).edge e).isInterior_or_isBoundary.resolve_left
      fun hint => disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary (hint he) (hbd x hx)⟩
  obtain ⟨p, hp, hpi, hpb⟩ := hedge x hx
  obtain ⟨q, hq, hqi, hqb⟩ := hedge x' hx'
  refine ⟨p, q, ?_, hpb, hqb, fun a b => ⟨fun hab => ?_, ?_⟩⟩
  · rintro rfl
    obtain ⟨z, rfl, hz⟩ := hp
    obtain ⟨w, rfl, hw⟩ := hq
    exact hne (congrArg _ (eq_of_mem_edge h hz hw (hx.trans hx'.symm)))
  · by_cases hai : π a.1 a.2 = i
    · obtain ⟨u, hu, huy⟩ := hover a (hai ▸ hy)
      obtain ⟨v, hv, hvy⟩ := hover b (hab ▸ hai ▸ hy)
      rcases hfib u huy with rfl | rfl <;> rcases hfib v hvy with rfl | rfl
      · exact Or.inl (huniq hu hv)
      · exact Or.inr (Or.inl ⟨huniq hu hp, huniq hv hq⟩)
      · exact Or.inr (Or.inr ⟨huniq hu hq, huniq hv hp⟩)
      · exact Or.inl (huniq hu hv)
    · obtain ⟨w, hw⟩ := (T.edge (π a.1 a.2)).inner_nonempty
      have hwS : w ∈ S.punctured := by
        obtain ⟨t, ht, rfl⟩ := hw
        exact (T.edge _).notMem_marked t ht
      lift w to S.punctured using hwS
      obtain ⟨u, hu, huw⟩ := hover a hw
      obtain ⟨v, hv, hvw⟩ := hover b (hab ▸ hw)
      refine Or.inl (huniq hu (G.eq_of_proj_eq (huw.trans hvw.symm) (fun c' hc' => ?_) ▸ hv))
      rw [hc c', hi, huw] at hc'
      exact disjoint_left.1 (T.edge_disjoint hai) hw hc'
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [rfl, hpi.trans hqi.symm, hqi.trans hpi.symm]

variable {F : Type} {lam : Surface.IdealTriangulation S.punctured F (Fin T.numEdges)}

/-- Every face of an official triangulation with the given edges lifts to a piece. -/
theorem exists_lift_face (h : G.IsCompatible T Tp π)
    (hE : ∀ i, Subtype.val '' lam.edgeSet i = (T.edge i).inner) (f : F) :
    ∃ k, ∃ g : idealTriangle → (G.piece k).punctured, Continuous g ∧
      ∀ x, G.proj k (g x) = lam.faceMap f x := by
  let O : Set idealTriangle := {x | ∀ i, 0 < (x : Fin 3 → ℝ) i}
  have hmem {x a : idealTriangle} (ha : a ∈ O) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t)
      (hst : s + t = 1) : ∃ z ∈ O, (z : Fin 3 → ℝ) = s • (x : Fin 3 → ℝ) + t • (a : Fin 3 → ℝ) :=
    ⟨⟨_, convex_idealTriangle x.2 a.2 hs ht.le hst⟩, fun i => add_pos_of_nonneg_of_pos
      (mul_nonneg hs (idealTriangle_nonneg x.2 i)) (mul_pos ht (ha i)), rfl⟩
  have hne : O.Nonempty := ⟨⟨fun _ => 1 / 3, ⟨fun _ => by norm_num, by simp⟩, fun _ => by norm_num⟩,
    fun _ => by norm_num⟩
  have hthick := IdealTriangulation.isThick_of_openSegment_subset (A := O)
    (i := ((↑) : idealTriangle → Fin 3 → ℝ)) .subtypeVal hne (by
      rintro x a ha _ ⟨s, t, hs, ht, hst, rfl⟩
      exact hmem ha hs.le ht hst)
  have hO : IsPreconnected O := by
    refine IsInducing.subtypeVal.isPreconnected_image.1 (Convex.isPreconnected ?_)
    rintro _ ⟨x, hx, rfl⟩ _ ⟨a, ha, rfl⟩ s t hs ht hst
    rcases ht.eq_or_lt with rfl | ht
    · exact ⟨x, hx, by simp [show s = 1 by linarith]⟩
    · exact hmem ha hs ht hst
  have hoff (x) (hx : x ∈ O) : lam.faceMap f x ∈ G.offCut := fun c hc => by
    obtain ⟨i, hi⟩ := h.2.2 c
    rw [hi, ← hE] at hc
    obtain ⟨y, hy, hyx⟩ := hc
    exact lam.faceMap_notMem_edgeSet_of_pos hx i (Subtype.val_injective hyx ▸ hy)
  obtain ⟨k, g, hg, hgf⟩ := G.exists_lift_extend (K := univ) (subset_univ _)
    hthick.dense.closure_eq.ge hO hne
    (fun x _ U hU => by
      obtain ⟨W, hW, hWU, hc⟩ := hthick x U hU
      exact ⟨W, hW, hWU, hc.isPreconnected⟩) (lam.continuous_faceMap f).continuousOn hoff
  exact ⟨k, g, continuousOn_univ.1 hg, fun x => hgf x trivial⟩

/-- **Triangulations lift to the pieces.** Let a triangulated surface be cut along edges, and let
`lam` be an official triangulation of it with the same edges. The faces of `lam` lift to the pieces
and triangulate them officially, with the edges that the pieces have in the proofs. -/
theorem exists_triangulations (h : G.IsCompatible T Tp π)
    (hlam : lam.IsSmooth (𝓡∂ 2) (Manifold.Orientation.ofOther S.puncturedOrientation))
    (hE : ∀ i, Subtype.val '' lam.edgeSet i = (T.edge i).inner) :
    ∃ (κ : F → Fin G.numPieces) (lamp : ∀ k, Surface.IdealTriangulation (G.piece k).punctured
        {f // κ f = k} (Fin (Tp k).numEdges)),
      (∀ k, (lamp k).IsSmooth (𝓡∂ 2)
        (Manifold.Orientation.ofOther (G.piece k).puncturedOrientation)) ∧
      (∀ k i, Subtype.val '' (lamp k).edgeSet i = ((Tp k).edge i).inner) ∧
      (∀ k (f : {f // κ f = k}) i, lam.side f i = π k ((lamp k).side f i)) ∧
      ∀ k (f : {f // κ f = k}) x, lam.faceMap f x = G.proj k ((lamp k).faceMap f x) := by
  choose κ l hl hlf using exists_lift_face h hE
  have hex (k) (f : {f // κ f = k}) : ∃ m : idealTriangle → (G.piece k).punctured, Continuous m ∧
      ∀ x, G.proj k (m x) = lam.faceMap f x := by
    obtain ⟨f, rfl⟩ := f
    exact ⟨l f, hl f, hlf f⟩
  choose m hmc hmf using hex
  have := lam.finite_faces
  -- the faces cover the pieces
  have hproper (k f) : IsProperMap (m k f) := by
    refine isProperMap_of_comp_of_t2 (hmc k f) (G.proj_contMDiff k).continuous ?_
    rw [show G.proj k ∘ m k f = lam.faceMap f from funext (hmf k f)]
    exact isProperMap_iff_isClosedMap_and_compact_fibers.2 ⟨lam.continuous_faceMap f,
      lam.isClosedMap_faceMap f, fun y => (lam.finite_preimage_faceMap f y).isCompact⟩
  have hcover (k) (z : (G.piece k).punctured) : ∃ f x, m k f x = z := by
    have hc : IsClosed (⋃ f, range (m k f)) :=
      isClosed_iUnion_of_finite fun f => (hproper k f).isClosedMap.isClosed_range
    have hz : z ∈ ⋃ f, range (m k f) := by
      refine closure_minimal (fun z hz => ?_) hc (Canon.mem_closure_interior (J := 𝓡∂ 2) z)
      have hoff := G.proj_mem_offCut_of_isInteriorPoint hz
      obtain ⟨f, x, hx⟩ := lam.exists_faceMap_eq (G.proj k z)
      obtain ⟨hf, -⟩ := Sigma.mk.inj (G.eq_of_proj_eq (x := ⟨k, z⟩) (y := ⟨κ f, l f x⟩)
        (hx.symm.trans (hlf f x).symm) hoff)
      exact mem_iUnion.2 ⟨⟨f, hf.symm⟩, x,
        (Canon.SurfaceGluing.eq_of_proj_eq_same
          (hx.symm.trans (hmf k ⟨f, hf.symm⟩ x).symm) hoff).symm⟩
    obtain ⟨f, x, hx⟩ := mem_iUnion.1 hz
    exact ⟨f, x, hx⟩
  -- the edges on the sides
  have hmE (k) (f : {f // κ f = k}) {i : Fin 3} {x : idealTriangle}
      (hx : (x : Fin 3 → ℝ) (i + 2) = 0) :
      (G.proj k (m k f x) : S.carrier) ∈ (T.edge (lam.side f i)).inner := by
    rw [hmf, ← hE]
    exact mem_image_of_mem _ (lam.faceMap_mem_edgeSet hx)
  have hside (k f) (i : Fin 3) : ∃ e, ∀ x : idealTriangle, (x : Fin 3 → ℝ) (i + 2) = 0 →
      (m k f x : (G.piece k).carrier) ∈ ((Tp k).edge e).inner := by
    have hpre : IsPreconnected {x : idealTriangle | (x : Fin 3 → ℝ) (i + 2) = 0} := by
      refine IsInducing.subtypeVal.isPreconnected_image.1 (Convex.isPreconnected ?_)
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ s t hs ht hst
      exact ⟨⟨_, convex_idealTriangle x.2 y.2 hs ht hst⟩, by simp_all, rfl⟩
    have h0 : (0 : ℝ) < 1 / 2 := by norm_num
    have h1 : (1 / 2 : ℝ) < 1 := by norm_num
    have hx₀ := sideAt_add_two i (1 / 2)
    obtain ⟨e, he, -⟩ := exists_mem_edge h (hmE k f (x := ⟨_, sideAt_mem i h0 h1⟩) hx₀)
    refine ⟨e, fun x hx => ?_⟩
    by_contra hne
    obtain ⟨e', he', -⟩ := exists_mem_edge h (hmE k f hx)
    obtain ⟨w, -, hw, hw'⟩ := isPreconnected_closed_iff.1 hpre
      (m k f ⁻¹' ((↑) ⁻¹' ((Tp k).edge e).inner))
      (⋃ j : {j // j ≠ e}, m k f ⁻¹' ((↑) ⁻¹' ((Tp k).edge j).inner))
      (((Tp k).edge e).isClosed_preimage_inner.preimage (hmc k f))
      (isClosed_iUnion_of_finite fun j =>
        ((Tp k).edge j.1).isClosed_preimage_inner.preimage (hmc k f))
      (fun w hw => by
        obtain ⟨j, hj, -⟩ := exists_mem_edge h (hmE k f hw)
        rcases eq_or_ne j e with rfl | hje
        exacts [.inl hj, .inr (mem_iUnion.2 ⟨⟨j, hje⟩, hj⟩)])
      ⟨_, hx₀, he⟩ ⟨x, hx, mem_iUnion.2 ⟨⟨e', fun h' => hne (h' ▸ he')⟩, he'⟩⟩
    obtain ⟨⟨j, hj⟩, hwj⟩ := mem_iUnion.1 hw'
    exact ((Tp k).edge_disjoint hj).notMem_of_mem_left hwj hw
  choose side hs using hside
  have hlabel (k f) {i : Fin 3} {x : idealTriangle} (hx : (x : Fin 3 → ℝ) (i + 2) = 0)
      {e : Fin (Tp k).numEdges} (he : (m k f x : (G.piece k).carrier) ∈ ((Tp k).edge e).inner) :
      side k f i = e := by
    by_contra hne
    exact ((Tp k).edge_disjoint hne).notMem_of_mem_left (hs k f i x hx) he
  have hπ (k) (f : {f // κ f = k}) (i) : lam.side f i = π k (side k f i) := by
    have hx := sideAt_add_two i (1 / 2)
    obtain ⟨e, he, h'⟩ := exists_mem_edge h
      (hmE k f (x := ⟨_, sideAt_mem i (by norm_num) (by norm_num)⟩) hx)
    rw [← h', hlabel k f hx he]
  have hon (k) {z : (G.piece k).punctured} {e} (hz : (z : (G.piece k).carrier) ∈
      ((Tp k).edge e).inner) : ∃ (f : _) (i : Fin 3) (x : idealTriangle), side k f i = e ∧
        (x : Fin 3 → ℝ) (i + 2) = 0 ∧ m k f x = z := by
    obtain ⟨f, x, rfl⟩ := hcover k z
    have hx : ¬ ∀ i, 0 < (x : Fin 3 → ℝ) i := fun hx => by
      have h' : (G.proj k (m k f x) : S.carrier) ∈ _ := (h.1 k e).subset ⟨_, hz, rfl⟩
      rw [hmf, ← hE] at h'
      obtain ⟨y, hy, hyx⟩ := h'
      exact lam.faceMap_notMem_edgeSet_of_pos hx _ (Subtype.val_injective hyx ▸ hy)
    push Not at hx
    obtain ⟨i, hi⟩ := hx
    obtain ⟨i, hi⟩ := exists_side_of_eq_zero (le_antisymm hi (idealTriangle_nonneg x.2 i))
    exact ⟨f, i, x, hlabel k f hi hz, hi, rfl⟩
  have hker (k) (p q : (_ : {f // κ f = k}) × idealTriangle) :
      m k p.1 p.2 = m k q.1 q.2 ↔ p = q ∨ SideGlued (side k) p q := by
    constructor
    · intro hpq
      rcases lam.faceMap_eq_faceMap_iff.1 ((hmf k _ _).symm.trans
        ((congrArg _ hpq).trans (hmf k _ _))) with ⟨h1, h2⟩ | ⟨i, j, hne, -, hx, hy, h1, h2⟩
      · exact Or.inl (Sigma.ext (Subtype.ext h1) (heq_of_eq h2))
      · refine Or.inr ⟨i, j, fun h' => hne (by rw [(Prod.mk.inj h').1, (Prod.mk.inj h').2]),
          hlabel k _ hx (hpq ▸ hs k _ _ _ hy), hx, hy, h1, h2⟩
    · rintro (rfl | ⟨i, j, hne, hij, hx, hy, h1, h2⟩)
      · rfl
      · refine eq_of_mem_edge h (hs k _ _ _ hx) (hij ▸ hs k _ _ _ hy) ?_
        rw [hmf, hmf]
        exact lam.faceMap_eq_faceMap_iff.2 (Or.inr ⟨i, j, fun h' => hne (Prod.ext (Subtype.ext
          (Prod.mk.inj h').1) (Prod.mk.inj h').2), by rw [hπ, hπ, hij], hx, hy, h1, h2⟩)
  have hquot (k) : IsQuotientMap fun p : (_ : {f // κ f = k}) × idealTriangle => m k p.1 p.2 := by
    refine IsClosedMap.isQuotientMap (fun C hC => ?_) (continuous_sigma (hmc k)) fun z => ?_
    · have e : (fun p : (_ : {f // κ f = k}) × idealTriangle => m k p.1 p.2) '' C =
          ⋃ f, m k f '' ((fun x => ⟨f, x⟩) ⁻¹' C) := by
        ext z
        simp only [mem_image, mem_iUnion, mem_preimage, Sigma.exists]
      rw [e]
      exact isClosed_iUnion_of_finite fun f =>
        (hproper k f).isClosedMap _ (hC.preimage continuous_sigmaMk)
    · obtain ⟨f, x, hx⟩ := hcover k z
      exact ⟨⟨f, x⟩, hx⟩
  refine ⟨κ, fun k => {
    side := side k
    finite_faces := inferInstance
    side_surjective := fun e => ?_
    side_le_two := fun p q r hpq hqr => ?_
    toHomeomorph := IdealRealization.homeomorphOfIsQuotientMap _ (hquot k) (hker k) }, ?_, ?_, hπ,
      fun k f x => (hmf k f x).symm⟩
  · obtain ⟨z, t, ht, rfl⟩ := ((Tp k).edge e).inner_nonempty
    obtain ⟨f, i, x, hf, -⟩ := hon k (z := ⟨_, ((Tp k).edge e).notMem_marked t ht⟩) ⟨t, ht, rfl⟩
    exact ⟨f, i, hf⟩
  · have key (p q : {f // κ f = k} × Fin 3) (h' : ((p.1 : F), p.2) = ((q.1 : F), q.2)) : p = q :=
      Prod.ext (Subtype.ext (Prod.mk.inj h').1) (Prod.mk.inj h').2
    exact (lam.side_le_two (p.1, p.2) (q.1, q.2) (r.1, r.2)
      ((hπ k _ _).trans ((congrArg _ hpq).trans (hπ k _ _).symm))
      ((hπ k _ _).trans ((congrArg _ hqr).trans (hπ k _ _).symm))).imp (key _ _)
        (Or.imp (key _ _) (key _ _))
  · obtain ⟨hdim, hg⟩ := hlam
    refine fun k => ⟨hdim, fun f => isPositiveFace_of_comp (hdim := hdim) (φ := m k f)
      (G.proj_contMDiff k)
      ((Manifold.Orientation.preserves_ofOther_iff _ _ _).2 (G.proj_orientation k)) (hmc k f) ?_⟩
    exact (funext (hmf k f) : G.proj k ∘ m k f = lam.faceMap f) ▸ hg f
  · intro k e
    refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨_, ⟨f, i, x, rfl, hx, rfl⟩, rfl⟩
      exact hs k f i x hx
    · obtain ⟨t, ht, rfl⟩ := id hz
      obtain ⟨f, i, x, hf, hx, e⟩ := hon k (z := ⟨_, ((Tp k).edge e).notMem_marked t ht⟩) hz
      exact ⟨_, ⟨f, i, x, hf, hx, e⟩, rfl⟩

/-- If there are two pieces, one edge over the cut lies on each. -/
theorem fst_ne_fst (h : G.IsCompatible T Tp π) [ConnectedSpace S.carrier]
    (hG : ∀ k, ConnectedSpace (G.piece k).carrier) {k₁ k₂ : Fin G.numPieces} (hne : k₁ ≠ k₂)
    (hk : ∀ k, k = k₁ ∨ k = k₂) {p q : Σ k, Fin (Tp k).numEdges}
    (hpq : ∀ a b : Σ k, Fin (Tp k).numEdges, π a.1 a.2 = π b.1 b.2 ↔
        a = b ∨ (a = p ∧ b = q) ∨ (a = q ∧ b = p)) : p.1 ≠ q.1 := by
  intro hpq'
  have := fun k => connectedSpace_punctured (G.piece k)
  have := connectedSpace_punctured S
  have hclosed (k) : IsClosed (range (G.proj k)) :=
    (G.isClosedMap_proj.comp IsClosedEmbedding.sigmaMk.isClosedMap).isClosed_range
  obtain ⟨y, -, ⟨x₁, hx₁⟩, x₂, hx₂⟩ := isPreconnected_closed_iff.1 isPreconnected_univ _ _
    (hclosed k₁) (hclosed k₂) (fun y _ => by
      obtain ⟨⟨k, x⟩, rfl⟩ := G.isQuotientMap.surjective y
      rcases hk k with rfl | rfl
      exacts [Or.inl ⟨x, rfl⟩, Or.inr ⟨x, rfl⟩])
    ⟨_, trivial, mem_range_self (Classical.arbitrary _)⟩
    ⟨_, trivial, mem_range_self (Classical.arbitrary _)⟩
  have hoff : G.proj k₁ x₁ ∉ G.offCut := fun hoff => hne (congrArg Sigma.fst
    (G.eq_of_proj_eq (x := ⟨k₁, x₁⟩) (y := ⟨k₂, x₂⟩) (hx₁.trans hx₂.symm) hoff))
  simp only [Canon.SurfaceGluing.offCut, mem_ofPred_eq, not_forall, not_not] at hoff
  obtain ⟨c, hc⟩ := hoff
  obtain ⟨i, hi⟩ := h.2.2 c
  rw [hi] at hc
  obtain ⟨e₁, -, h₁⟩ := exists_mem_edge h hc
  obtain ⟨e₂, -, h₂⟩ := exists_mem_edge h (x := x₂) ((hx₁.trans hx₂.symm) ▸ hc)
  rcases (hpq ⟨k₁, e₁⟩ ⟨k₂, e₂⟩).1 (h₁.trans h₂.symm) with h' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hne (congrArg Sigma.fst h'), hne hpq', hne hpq'.symm]

section Gluing

variable {κ : F → Fin G.numPieces} {lamp : ∀ k, Surface.IdealTriangulation (G.piece k).punctured
    {f // κ f = k} (Fin (Tp k).numEdges)}

/-- A boundary edge of a piece is one of its official triangulation. -/
private theorem isBoundaryEdge
    (hE : ∀ k i, Subtype.val '' (lamp k).edgeSet i = ((Tp k).edge i).inner) {k : Fin G.numPieces}
    {e : Fin (Tp k).numEdges} (he : ((Tp k).edge e).IsBoundary) : (lamp k).IsBoundaryEdge e :=
  ((lamp k).forall_coe_mem_boundary_iff e).1 fun _ hx =>
    he ((hE k e).subset (mem_image_of_mem _ hx))

/-- **One piece.** If a triangulated surface is cut along one edge into one piece, it is glued from
this piece in the official sense. -/
theorem exists_selfGluing (h : G.IsCompatible T Tp π) (hG : G.numCuts = 1)
    (hE : ∀ k i, Subtype.val '' (lamp k).edgeSet i = ((Tp k).edge i).inner)
    (hside : ∀ k (f : {f // κ f = k}) i, lam.side f i = π k ((lamp k).side f i))
    (hface : ∀ k (f : {f // κ f = k}) x, lam.faceMap f x = G.proj k ((lamp k).faceMap f x))
    {k₁ : Fin G.numPieces} (hk : ∀ k, k = k₁) :
    ∃ G' : (lamp k₁).SelfGluing lam, G'.map = G.proj k₁ ∧ G'.edgeMap = π k₁ := by
  obtain ⟨⟨k, e₁⟩, ⟨l, e₂⟩, hne, hb₁, hb₂, hpq⟩ := exists_edges_over_cut h hG
  obtain rfl := hk k
  obtain rfl := hk l
  exact ⟨{
    edge₁ := e₁
    edge₂ := e₂
    faceMap := Subtype.val
    edgeMap := π l
    map := G.proj l
    edge_ne := fun h' => hne (congrArg _ h')
    faceMap_bijective := ⟨Subtype.val_injective, fun f => ⟨⟨f, hk _⟩, rfl⟩⟩
    side_faceMap := hside l
    edgeMap_eq_iff := fun a b => by simpa using hpq ⟨l, a⟩ ⟨l, b⟩
    isBoundaryEdge₁ := isBoundaryEdge hE hb₁
    isBoundaryEdge₂ := isBoundaryEdge hE hb₂
    map_faceMap := fun f x => (hface l f x).symm }, rfl, rfl⟩

/-- **Two pieces.** If a connected triangulated surface is cut along one edge into two connected
pieces, it is glued from them in the official sense. -/
theorem exists_gluing (h : G.IsCompatible T Tp π) (hG : G.numCuts = 1) [ConnectedSpace S.carrier]
    (hc : ∀ k, ConnectedSpace (G.piece k).carrier)
    (hE : ∀ k i, Subtype.val '' (lamp k).edgeSet i = ((Tp k).edge i).inner)
    (hside : ∀ k (f : {f // κ f = k}) i, lam.side f i = π k ((lamp k).side f i))
    (hface : ∀ k (f : {f // κ f = k}) x, lam.faceMap f x = G.proj k ((lamp k).faceMap f x))
    {k₁ k₂ : Fin G.numPieces} (hne : k₁ ≠ k₂) (hk : ∀ k, k = k₁ ∨ k = k₂) :
    ∃ G' : Surface.IdealTriangulation.Gluing (lamp k₁) (lamp k₂) lam, G'.map₁ = G.proj k₁ ∧
      G'.map₂ = G.proj k₂ ∧ G'.edgeMap₁ = π k₁ ∧ G'.edgeMap₂ = π k₂ := by
  obtain ⟨p, q, -, hb₁, hb₂, hpq⟩ := exists_edges_over_cut h hG
  have hne' := fst_ne_fst h hc hne hk hpq
  wlog hp : p.1 = k₁ generalizing p q
  · refine this q p hb₂ hb₁ (fun a b => ?_) hne'.symm ?_
    · rw [hpq]
      tauto
    · exact (hk q.1).resolve_right fun h' =>
        hne' (((hk p.1).resolve_left hp).trans h'.symm)
  obtain ⟨k, e₁⟩ := p
  obtain ⟨l, e₂⟩ := q
  obtain rfl : k = k₁ := hp
  obtain rfl : l = k₂ := (hk l).resolve_left (Ne.symm hne')
  exact ⟨{
    edge₁ := e₁
    edge₂ := e₂
    faceMap₁ := Subtype.val
    faceMap₂ := Subtype.val
    edgeMap₁ := π k
    edgeMap₂ := π l
    map₁ := G.proj k
    map₂ := G.proj l
    faceMap_bijective := by
      refine ⟨?_, fun f => ?_⟩
      · rintro (⟨f, hf⟩ | ⟨f, hf⟩) (⟨g, hg⟩ | ⟨g, hg⟩) hfg <;> obtain rfl : f = g := hfg
        exacts [rfl, (hne (hf.symm.trans hg)).elim, (hne (hg.symm.trans hf)).elim, rfl]
      · rcases hk (κ f) with hf | hf
        exacts [⟨Sum.inl ⟨f, hf⟩, rfl⟩, ⟨Sum.inr ⟨f, hf⟩, rfl⟩]
    side_faceMap₁ := hside k
    side_faceMap₂ := hside l
    edgeMap₁_injective := fun a b hab => by
      simpa [hne] using (hpq ⟨k, a⟩ ⟨k, b⟩).1 hab
    edgeMap₂_injective := fun a b hab => by
      simpa [hne, Ne.symm hne] using (hpq ⟨l, a⟩ ⟨l, b⟩).1 hab
    edgeMap_eq_iff := fun a b => by
      simpa [hne, Ne.symm hne] using hpq ⟨k, a⟩ ⟨l, b⟩
    isBoundaryEdge₁ := isBoundaryEdge hE hb₁
    isBoundaryEdge₂ := isBoundaryEdge hE hb₂
    map₁_faceMap := fun f x => (hface k f x).symm
    map₂_faceMap := fun f x => (hface l f x).symm }, rfl, rfl, rfl, rfl⟩

end Gluing

end Published2.Links.SurfaceGluing
