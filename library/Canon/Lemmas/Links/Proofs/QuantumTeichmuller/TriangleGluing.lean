import Canon.Lemmas.FareySet.OfSurface
import Canon.Lemmas.FareySet.SurfaceLiftCorners
import Canon.Other.Proofs.Skein.ChekhovFock.Seed
import Canon.QuantumTeichmuller.InnerChekhovFock

/-!
# Gluings of triangles and ideal triangulations on a Farey set

An ideal triangulation of a surface is recorded in two ways.

* `Canon.TriangleGluing ι F` lists the edges on the sides of the faces.
* `FareySet.IdealTriangulation G p cusp ι` labels the pairs of cusps of the universal cover that are
  joined by a lift of an edge.

We say when the first is the table of sides of the triangulation that the second lifts. Every ideal
triangulation on a Farey set has such a table, and every table of a connected surface belongs to an
ideal triangulation on a Farey set. The table determines the inner edges and the adjacency matrix.

## Main definitions

* `Published.Links.TriangleGluing.IsTableOf`: the table of sides of an ideal triangulation on a
  Farey set.

## Main results

* `Published.Links.TriangleGluing.exists_isTableOf`: every ideal triangulation on a Farey set has a
  table.
* `Published.Links.TriangleGluing.exists_idealTriangulation`: every table of a connected surface is
  the table of an ideal triangulation on a Farey set.
* `Published.Links.TriangleGluing.IsTableOf.mem_interiorEdges_iff`: the interior edges are the inner
  edges.
* `Published.Links.TriangleGluing.IsTableOf.skewAdjacency_eq`: the adjacency matrices are equal.
-/

namespace Published.Links.TriangleGluing

open FareySet FareySet.IdealTriangulation

variable {S E G C ι F : Type*} [TopologicalSpace S] [TopologicalSpace E] [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E] {p : E → S}
  {cusp : C → Filter E}

/-- The gluing `A` is the table of sides of the ideal triangulation that `T` lifts: there is an
ideal triangulation `T₀` of the surface whose faces are those of `A`, with the same edges on their
sides, and the lifts of the faces of `T₀` to the universal cover run into the cusps that `T`
names. -/
def IsTableOf (A : Canon.TriangleGluing ι F) (T : IdealTriangulation G p cusp ι) : Prop :=
  ∃ (n : ℕ) (e : F ≃ Fin n) (T₀ : Surface.IdealTriangulation S (Fin n) ι)
    (π : C × C × C → Fin n × Fin 3), (∀ f k, T₀.side (e f) k = A.side f k) ∧
      IsCornerMap G T.label T₀.side π ∧ HasFaceLifts p cusp T.label T₀ π

/-- Every edge of an ideal triangulation is one or two sides of faces. -/
theorem ncard_sides {n : ℕ} (T₀ : Surface.IdealTriangulation S (Fin n) ι) (i : ι) :
    {c : Fin n × Fin 3 | T₀.side c.1 c.2 = i}.ncard = 1 ∨
      {c : Fin n × Fin 3 | T₀.side c.1 c.2 = i}.ncard = 2 := by
  obtain ⟨f, k, h⟩ := T₀.side_surjective i
  have h0 : 0 < {c : Fin n × Fin 3 | T₀.side c.1 c.2 = i}.ncard :=
    (Set.ncard_pos (Set.toFinite _)).2 ⟨(f, k), h⟩
  have h2 : {c : Fin n × Fin 3 | T₀.side c.1 c.2 = i}.ncard ≤ 2 := by
    by_contra! hlt
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := (Set.two_lt_ncard (Set.toFinite _)).1 hlt
    rcases T₀.side_le_two a b c (ha.trans hb.symm) (hb.trans hc.symm) with h | h | h
    exacts [hab h, hbc h, hac h]
  omega

/-- **Every ideal triangulation on a Farey set has a table of sides.** -/
theorem exists_isTableOf (T : IdealTriangulation G p cusp ι) :
    ∃ (n : ℕ) (A : Canon.TriangleGluing ι (Fin n)), IsTableOf A T := by
  obtain ⟨n, T₀, π, h1, h2, h3, h4, h5⟩ := T.exists_surface
  exact ⟨n, ⟨T₀.side, ncard_sides T₀⟩, n, Equiv.refl _, T₀, π, fun _ _ => rfl, ⟨h1, h2, h3, h4⟩, h5⟩

/-- **Every table of a connected surface is the table of an ideal triangulation on a Farey set.**
The surface is the one glued from the triangles of the table. -/
theorem exists_idealTriangulation [Finite ι] (A : Canon.TriangleGluing ι F)
    [ConnectedSpace (Surface.IdealRealization A.side)] :
    ∃ (G C : Type) (_ : Group G) (_ : CircularOrder C) (_ : MulAction G C) (E : Type)
      (_ : TopologicalSpace E) (_ : MulAction G E) (_ : SimplyConnectedSpace E)
      (p : E → Surface.IdealRealization A.side) (cusp : C → Filter E)
      (T : IdealTriangulation G p cusp ι), IsTableOf A T := by
  have hfin : ∀ i, {c : F × Fin 3 | A.side c.1 c.2 = i}.Finite := fun i =>
    Set.finite_of_ncard_ne_zero (by have := A.ncard_incidences i; omega)
  have : Finite (F × Fin 3) := Set.finite_univ_iff.1 <|
    (Set.finite_iUnion hfin).subset fun c _ => Set.mem_iUnion.2 ⟨A.side c.1 c.2, rfl⟩
  have : Finite F := Finite.of_injective (fun f : F => (f, (0 : Fin 3))) fun _ _ h =>
    (Prod.ext_iff.1 h).1
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin F
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, T, π, hπ, hL⟩ :=
    exists_lift_of_surface (S := Surface.IdealRealization A.side) (ι := ι)
      { side := fun f k => A.side (e.symm f) k
        finite_faces := inferInstance
        side_surjective := fun i => by
          have h : {c : F × Fin 3 | A.side c.1 c.2 = i}.Nonempty :=
            Set.nonempty_of_ncard_ne_zero (by have := A.ncard_incidences i; omega)
          obtain ⟨⟨f, k⟩, h⟩ := h
          exact ⟨e f, k, by rw [e.symm_apply_apply]; exact h⟩
        side_le_two := fun a b c hab hbc => by
          by_contra! hne
          have hlt : 2 < {d : F × Fin 3 | A.side d.1 d.2 = A.side (e.symm a.1) a.2}.ncard := by
            refine (Set.two_lt_ncard (hfin _)).2 ⟨(e.symm a.1, a.2), rfl, (e.symm b.1, b.2),
              hab.symm, (e.symm c.1, c.2), (hab.trans hbc).symm, ?_, ?_, ?_⟩
            · exact fun h => hne.1 (by simpa [Prod.ext_iff] using h)
            · exact fun h => hne.2.2 (by simpa [Prod.ext_iff] using h)
            · exact fun h => hne.2.1 (by simpa [Prod.ext_iff] using h)
          have := A.ncard_incidences (A.side (e.symm a.1) a.2)
          omega
        toHomeomorph := Surface.IdealRealization.mapHomeomorph e.symm (Equiv.refl ι)
          fun _ _ => rfl }
  exact ⟨G, C, inferInstance, inferInstance, inferInstance, E, inferInstance, inferInstance,
    inferInstance, p, cusp, T, n, e, _, π, fun f k => by simp, hπ, hL⟩

variable {A : Canon.TriangleGluing ι F} {T : IdealTriangulation G p cusp ι}

/-- The interior edges of the table are the inner edges of the triangulation. -/
theorem IsTableOf.mem_interiorEdges_iff [Fintype ι] (h : IsTableOf A T) (i : ι) :
    i ∈ A.interiorEdges ↔ T.IsInnerEdge i := by
  obtain ⟨n, e, T₀, π, hside, hπ, -⟩ := h
  rw [IsInnerEdge, T.forall_exists_sbtw_iff_not_isBoundaryEdge_of_corner_map T₀ π hπ.label_eq
    hπ.rotate hπ.surj hπ.eq_iff]
  have hcard : (A.incidences i).ncard = {c : Fin n × Fin 3 | T₀.side c.1 c.2 = i}.ncard := by
    refine Set.ncard_congr (fun c _ => (e c.1, c.2)) (fun c hc => (hside _ _).trans hc)
      (fun a b _ _ h => by simpa [Prod.ext_iff] using h) fun c hc => ⟨(e.symm c.1, c.2), ?_, by simp⟩
    exact ((hside _ _).symm.trans (by rw [e.apply_symm_apply])).trans hc
  have hone : T₀.IsBoundaryEdge i ↔ {c : Fin n × Fin 3 | T₀.side c.1 c.2 = i}.ncard = 1 := by
    rw [Set.ncard_eq_one]
    exact ⟨fun ⟨c, hc, hu⟩ => ⟨c, Set.ext fun d => ⟨hu d, fun h => h ▸ hc⟩⟩, fun ⟨c, hc⟩ =>
      ⟨c, (Set.ext_iff.1 hc c).2 rfl, fun d hd => (Set.ext_iff.1 hc d).1 hd⟩⟩
  have := ncard_sides T₀ i
  rw [Canon.TriangleGluing.interiorEdges, Set.Finite.mem_toFinset, hone]
  change (A.incidences i).ncard = 2 ↔ _
  omega

/-- The adjacency matrix of the table is that of the triangulation. -/
theorem IsTableOf.skewAdjacency_eq (h : IsTableOf A T) (i j : ι) :
    A.skewAdjacency i j = T.adjacency i j := by
  obtain ⟨n, e, T₀, π, hside, hπ, -⟩ := h
  have key : ∀ i j, A.cornerCount i j = T.cornerCount i j := fun i j => by
    rw [T.cornerCount_eq_ncard_of_corner_map T₀ π hπ.label_eq hπ.rotate hπ.surj hπ.eq_iff,
      Canon.TriangleGluing.cornerCount]
    have h3 : ∀ k : Fin 3, k + 1 + 2 = k := by decide
    have h3' : ∀ k : Fin 3, k + 2 + 1 = k := by decide
    refine Set.ncard_congr (fun c _ => (e c.1, c.2 + 1)) (fun c hc => ?_)
      (fun a b _ _ h => by simpa [Prod.ext_iff] using h) fun c hc =>
      ⟨(e.symm c.1, c.2 + 2), ?_, by simp [h3']⟩
    · exact ⟨(hside _ _).trans hc.1, by rw [h3, hside]; exact hc.2⟩
    · rw [Set.mem_ofPred_eq, h3', ← hside, ← hside, e.apply_symm_apply]
      exact hc
  rw [Canon.TriangleGluing.skewAdjacency, Matrix.of_apply, key, key, adjacency]

end Published.Links.TriangleGluing
