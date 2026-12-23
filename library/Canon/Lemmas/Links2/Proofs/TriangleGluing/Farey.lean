import Canon.Lemmas.FareySet.OfSurface
import Canon.Lemmas.FareySet.SignedAdjacency
import Canon.Lemmas.FareySet.SurfaceLiftCorners
import Canon.Lemmas.Links2.Proofs.TriangleGluing.Surface
import Canon.Other.Proofs.Skein.ChekhovFock.Seed

/-!
# Triangle gluings and ideal triangulations on a Farey set

An official ideal triangulation `FareySet.IdealTriangulation` is given by the lifts of its edges to
the universal cover. Modulo the group the lifted faces are finitely many triangles with their sides
labelled by the edges, that is a triangle gluing: the relation is
`FareySet.IdealTriangulation.LiesOver`. Every ideal triangulation on a Farey set lies over a gluing,
and every gluing whose triangles form a connected surface lies under one. Corners, the skew
adjacency matrix and the interior edges are the same on both sides.

## Main results

* `Published2.Links.TriangleGluing.exists_gluing_liesOver`,
  `Published2.Links.TriangleGluing.exists_farey_liesOver`: existence on both sides.
* `Published2.Links.TriangleGluing.liesOver_cornerCount_eq`,
  `Published2.Links.TriangleGluing.skewAdjacency_eq`: the corners between two edges and their signed
  number.
* `Published2.Links.TriangleGluing.isInteriorEdge_iff`: the interior edges.
-/

open FareySet.IdealTriangulation

namespace Published2.Links.TriangleGluing

open Canon

variable {C Γ ι F : Type*} [Group Γ] [CircularOrder C] [MulAction Γ C] {S E : Type*}
  [TopologicalSpace S] [TopologicalSpace E] [MulAction Γ E] [SimplyConnectedSpace E] {p : E → S}
  {cusp : C → Filter E}

/-- Every official ideal triangulation on a Farey set lies over a triangle gluing. -/
theorem exists_gluing_liesOver (T : FareySet.IdealTriangulation Γ p cusp ι) :
    ∃ (n : ℕ) (G : TriangleGluing ι (Fin n)), LiesOver Γ T.label G.side := by
  obtain ⟨n, T₀, h⟩ := T.exists_liesOver
  exact ⟨n, ofSurface T₀, h⟩

/-- Renaming the triangles of a labelling does not change what lies over it. -/
theorem liesOver_of_comp {F' : Type*} {label : Sym2 C → Option ι} {side : F → Fin 3 → ι}
    (e : F' ≃ F) (h : LiesOver Γ label fun f k => side (e f) k) : LiesOver Γ label side := by
  obtain ⟨π, h1, h2, h3, h4⟩ := h
  refine ⟨fun c => (e (π c).1, (π c).2), h1, fun v x y hc => ?_, fun c => ?_,
    fun v x y v' x' y' hc hc' => ?_⟩
  · simp only [h2 v x y hc]
  · obtain ⟨v, x, y, hc, hπ⟩ := h3 (e.symm c.1, c.2)
    exact ⟨v, x, y, hc, by simp only [hπ, e.apply_symm_apply]⟩
  · rw [← h4 v x y v' x' y' hc hc', Prod.mk.injEq, e.apply_eq_iff_eq, ← Prod.ext_iff]

/-- Every triangle gluing whose triangles form a connected surface lies under an official ideal
triangulation of that surface on its Farey set. -/
theorem exists_farey_liesOver [Finite F] (G : TriangleGluing ι F)
    [ConnectedSpace (Surface.IdealRealization G.side)] :
    ∃ (Γ C : Type) (_ : Group Γ) (_ : CircularOrder C) (_ : MulAction Γ C) (E : Type)
      (_ : TopologicalSpace E) (_ : MulAction Γ E) (_ : SimplyConnectedSpace E)
      (p : E → Surface.IdealRealization G.side) (cusp : C → Filter E)
      (T : FareySet.IdealTriangulation Γ p cusp ι), LiesOver Γ T.label G.side := by
  let e := (Finite.equivFin F).symm
  let T₀ : Surface.IdealTriangulation (Surface.IdealRealization G.side) (Fin (Nat.card F)) ι :=
    { side := fun f k => G.side (e f) k
      finite_faces := inferInstance
      side_surjective := fun i => by
        obtain ⟨f, k, h⟩ := (toSurface G).side_surjective i
        exact ⟨e.symm f, k, by rw [e.apply_symm_apply]; exact h⟩
      side_le_two := fun p q r hpq hqr => by
        have := (toSurface G).side_le_two (e p.1, p.2) (e q.1, q.2) (e r.1, r.2) hpq hqr
        simpa only [Prod.mk.injEq, e.apply_eq_iff_eq, ← Prod.ext_iff] using this
      toHomeomorph := Surface.IdealRealization.mapHomeomorph e (Equiv.refl ι) fun _ _ => rfl }
  obtain ⟨Γ, C, _, _, _, E, _, _, _, p, cusp, T, π, hπ, -⟩ := exists_lift_of_surface T₀
  exact ⟨Γ, C, inferInstance, inferInstance, inferInstance, E, inferInstance, inferInstance,
    inferInstance, p, cusp, T,
    liesOver_of_comp e ⟨π, hπ.label_eq, hπ.rotate, hπ.surj, hπ.eq_iff⟩⟩

section Count

variable {T : FareySet.IdealTriangulation Γ p cusp ι} {G : TriangleGluing ι F}
  (h : LiesOver Γ T.label G.side)

include h

/-- The number of corners between two edges is the same for a triangle gluing and for the official
ideal triangulation over it. -/
theorem liesOver_cornerCount_eq (i j : ι) : G.cornerCount i j = T.cornerCount i j := by
  obtain ⟨n, T₀, π, h1, h2, h3, h4, -⟩ := T.exists_surface
  obtain ⟨ε, hrot, hside⟩ := h.exists_sideEquiv ⟨π, h1, h2, h3, h4⟩
  rw [T.cornerCount_eq_ncard_of_corner_map T₀ π h1 h2 h3 h4, TriangleGluing.cornerCount,
    ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  refine Nat.card_congr ((((Equiv.refl F).prodCongr (Equiv.addRight 1)).trans ε).subtypeEquiv
    fun c => ?_)
  have hc : T₀.side (ε (c.1, c.2 + 1)).1 ((ε (c.1, c.2 + 1)).2 + 2) = G.side c.1 c.2 := by
    rw [hrot, add_assoc, show (1 : Fin 3) + 2 = 0 by decide, add_zero, hside]
  have hc' := hside (c.1, c.2 + 1)
  change G.side c.1 (c.2 + 1) = i ∧ G.side c.1 c.2 = j ↔
    T₀.side (ε (c.1, c.2 + 1)).1 (ε (c.1, c.2 + 1)).2 = i ∧
      T₀.side (ε (c.1, c.2 + 1)).1 ((ε (c.1, c.2 + 1)).2 + 2) = j
  rw [hc, hc']

/-- The skew adjacency matrix of a triangle gluing is the adjacency matrix of the official ideal
triangulation over it. -/
theorem skewAdjacency_eq (i j : ι) : G.skewAdjacency i j = T.adjacency i j := by
  rw [TriangleGluing.skewAdjacency, Matrix.of_apply, liesOver_cornerCount_eq h,
    liesOver_cornerCount_eq h, adjacency]

/-- The interior edges of a triangle gluing are the inner edges of the official ideal triangulation
over it. -/
theorem isInteriorEdge_iff (i : ι) : G.IsInteriorEdge i ↔ T.IsInnerEdge i := by
  have h1 : (∃! c : F × Fin 3, G.side c.1 c.2 = i) ↔ (G.incidences i).ncard = 1 := by
    rw [Set.ncard_eq_one]
    exact exists_congr fun c =>
      (Set.eq_singleton_iff_unique_mem (s := {c : F × Fin 3 | G.side c.1 c.2 = i})).symm
  have := G.ncard_incidences i
  rw [h.isInnerEdge_iff, h1, TriangleGluing.IsInteriorEdge]
  change (G.incidences i).ncard = 1 ∨ (G.incidences i).ncard = 2 at this
  omega

end Count

end Published2.Links.TriangleGluing
