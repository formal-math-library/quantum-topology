import Canon.Lemmas.Links2.Proofs.PolygonGluing.CombinatorialMap
import Canon.Topology.Surface.MarkedSurface.Triangulation

/-!
# Reversing the oriented edges of a polygon gluing

`Canon.PolygonGluing.reverse` turns the oriented edges of a polygon gluing round. On the official
combinatorial map of the gluing it is the involution `CombinatorialMapB.flip`. The official
`CombinatorialTriangulation.dualPairing` passes from a side of a triangle to the other side glued to
it. When all polygons are triangles, sides are oriented edges and the two agree; the triangulations
of these gluings are exactly those without boundary edges.

## Main results

* `Published2.Links.PolygonGluing.flip_toMap`: reversal is the involution of the combinatorial map.
* `Published2.Links.PolygonGluing.dart_dualPairing`: reversal is the pairing of the sides.
* `Published2.Links.PolygonGluing.exists_toTriangulation_eq_iff`: the triangulations that arise.
-/

noncomputable section

namespace Published2.Links.PolygonGluing

open Canon

/-- The reversal of the oriented edges of a polygon gluing is the involution of its official
combinatorial map that exchanges the two ends of an edge, for all polygon gluings. -/
theorem flip_toMap (G : PolygonGluing) : (toMap G).flip = G.reverse := rfl

/-- An edge has two orientations. -/
theorem card_oriented {E : Type*} (e : E) : Nat.card {x : E × Bool // x.1 = e} = 2 := by
  rw [← Fintype.card_bool, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr ⟨fun x => x.1.2, fun b => ⟨(e, b), rfl⟩, fun ⟨⟨_, _⟩, hx⟩ => by
    cases hx; rfl, fun _ => rfl⟩

section Triangles

variable (G : PolygonGluing) (h : ∀ p, G.numSides p = 3)

/-- The oriented edge along which a side of a triangle runs. -/
def dart : G.Face × Fin 3 ≃ G.Edge × Bool :=
  ((Equiv.sigmaEquivProd _ _).symm.trans
    (Equiv.sigmaCongrRight fun p => finCongr (h p).symm)).trans G.side

/-- Every edge of a polygon gluing of triangles lies on two sides. -/
theorem card_dart_fst (e : G.Edge) :
    Nat.card {p : G.Face × Fin 3 // (dart G h (p.1, p.2)).1 = e} = 2 :=
  (Nat.card_congr ((dart G h).subtypeEquiv fun _ => Iff.rfl)).trans (card_oriented e)

/-- The triangulation of a polygon gluing all of whose polygons are triangles. -/
def toTriangulation : CombinatorialTriangulation where
  Edge := G.Edge
  Face := G.Face
  side p i := (dart G h (p, i)).1
  card_side e := by
    rw [card_dart_fst G h e]
    simp

/-- In a polygon gluing of triangles the reversal of the oriented edges is the official pairing of
the sides: the oriented edge of the side paired with a given side is the reverse of that of the
side itself. -/
theorem dart_dualPairing (p : G.Face × Fin 3) :
    dart G h ((toTriangulation G h).dualPairing p) = G.reverse (dart G h p) := by
  have hne (x : G.Edge × Bool) : G.reverse x ≠ x := fun hx => by simpa using congrArg Prod.snd hx
  have hex : ∃ q, q ≠ p ∧
      (toTriangulation G h).side q.1 q.2 = (toTriangulation G h).side p.1 p.2 :=
    ⟨(dart G h).symm (G.reverse (dart G h p)), fun hp => hne _ ((Equiv.symm_apply_eq _).1 hp), by
      change (dart G h _).1 = (G.reverse (dart G h p)).1
      rw [Equiv.apply_symm_apply]⟩
  have hq := hex.choose_spec
  rw [show (toTriangulation G h).dualPairing p = hex.choose from dif_pos hex]
  refine Prod.ext hq.2 (Bool.eq_not_of_ne fun h2 => hq.1 ((dart G h).injective (Prod.ext hq.2 h2)))

end Triangles

/-- The official triangulations that come from polygon gluings of triangles are exactly those in
which every edge lies on two sides, the ones without boundary edges. -/
theorem exists_toTriangulation_eq_iff (Δ : CombinatorialTriangulation) :
    (∃ G h, toTriangulation G h = Δ) ↔
      ∀ e, Nat.card {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = e} = 2 := by
  constructor
  · rintro ⟨G, h, rfl⟩ e
    exact card_dart_fst G h e
  · intro hΔ
    let f (e : Δ.Edge) : {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = e} ≃ Bool :=
      (Finite.equivFinOfCardEq (hΔ e)).trans finTwoEquiv
    let s : (Σ _ : Δ.Face, Fin 3) ≃ Δ.Edge × Bool :=
      (Equiv.sigmaEquivProd _ _).trans <|
        (Equiv.sigmaFiberEquiv fun p : Δ.Face × Fin 3 => Δ.side p.1 p.2).symm.trans <|
          (Equiv.sigmaCongrRight f).trans (Equiv.sigmaEquivProd _ _)
    exact ⟨{ Face := Δ.Face
             Edge := Δ.Edge
             numSides _ := 3
             numSides_pos _ := by simp
             side := s }, fun _ => rfl, rfl⟩

end Published2.Links.PolygonGluing
