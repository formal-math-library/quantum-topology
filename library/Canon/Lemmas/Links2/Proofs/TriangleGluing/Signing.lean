import Canon.Bridge.Proofs.Export.Skein.ColourSigning

/-!
# Signings of a normal colouring

`Canon.TriangleGluing.IsSigning` is about a triangle gluing with a number of arcs at each corner,
whose sums along the two sides of every edge agree. The official `Export.IsColourSigning` is about a
number of places on each edge that comes from corner arcs. The two kinds of colouring are the same,
and under this bijection the signings of the one are the signings of the other that are positive on
the boundary edges, for all triangle gluings and all colourings.

## Main results

* `Published2.Links.TriangleGluing.colouringEquiv`: the bijection between the two kinds of
  colouring.
* `Published2.Links.TriangleGluing.isSigning_iff`: the signings agree.
-/

noncomputable section

namespace Published2.Links.TriangleGluing

open Canon Canon.TriangleGluing Export

variable {E F : Type*} {G : TriangleGluing E F}

/-- The corner arcs at the two ends of a side have their places on it. -/
theorem cornerArcNumber_add_cornerArcNumber {col : E → ℕ} (hcol : IsCornerColouring G.side col)
    (f : F) (k : Fin 3) :
    cornerArcNumber G.side col f k + cornerArcNumber G.side col f (k + 2) = col (G.side f k) := by
  have h0 := hcol f k
  have h1 := (hcol f (k + 1)).2
  have h2 := (hcol f (k + 2)).2
  rw [Nat.even_iff] at h0
  rw [cornerArcNumber, cornerArcNumber]
  simp only [add_assoc, show (1 : Fin 3) + 1 = 2 by decide, show (1 : Fin 3) + 2 = 0 by decide,
    show (2 : Fin 3) + 1 = 0 by decide, show (2 : Fin 3) + 2 = 1 by decide, add_zero] at h1 h2 ⊢
  omega

/-- The colour of an edge is the sum of the corner data along each of its sides. -/
theorem edgeSum_eq_toNat {c : F × Fin 3 → ℕ} (hc : G.IsCornerData fun k => (c k : ℤ)) (e : E) :
    G.edgeSum (fun k => (c k : ℤ)) e = ((G.edgeSum (fun k => (c k : ℤ)) e).toNat : ℤ) := by
  obtain ⟨h, rfl⟩ := G.exists_side_eq e
  rw [edgeSum_side hc, ← Nat.cast_add, Int.toNat_natCast]

/-- The numbers of corner arcs of a colouring have equal sums along the sides of each edge. -/
theorem isCornerData_cornerArcNumber {col : E → ℕ} (hcol : IsCornerColouring G.side col) :
    G.IsCornerData fun k => (cornerArcNumber G.side col k.1 k.2 : ℤ) := fun h h' e => by
  rw [prevSide, prevSide, ← Nat.cast_add, ← Nat.cast_add,
    cornerArcNumber_add_cornerArcNumber hcol, cornerArcNumber_add_cornerArcNumber hcol, e]

/-- The sum of the numbers of corner arcs along a side is the colour of its edge. -/
theorem edgeSum_cornerArcNumber {col : E → ℕ} (hcol : IsCornerColouring G.side col) (e : E) :
    G.edgeSum (fun k => (cornerArcNumber G.side col k.1 k.2 : ℤ)) e = col e := by
  obtain ⟨h, rfl⟩ := G.exists_side_eq e
  rw [edgeSum_side (isCornerData_cornerArcNumber hcol), prevSide, ← Nat.cast_add,
    cornerArcNumber_add_cornerArcNumber hcol]

variable (G) in
/-- The numbers of places on the edges that come from corner arcs are the same as numbers of arcs at
the corners whose sums along the two sides of each edge agree: the number at a corner is the number
of corner arcs there, and the number on an edge is the sum along a side. -/
def colouringEquiv : {col : E → ℕ // IsCornerColouring G.side col} ≃
    {c : F × Fin 3 → ℕ // G.IsCornerData fun k => (c k : ℤ)} where
  toFun col := ⟨fun k => cornerArcNumber G.side col.1 k.1 k.2, isCornerData_cornerArcNumber col.2⟩
  invFun c := ⟨fun e => (G.edgeSum (fun k => (c.1 k : ℤ)) e).toNat,
    isCornerColouring_of_edgeSum (eE := .refl E) (eF := .refl F) (fun _ _ => rfl) c.2
      (edgeSum_eq_toNat c.2)⟩
  left_inv col := Subtype.ext <| funext fun e => by
    simp only [edgeSum_cornerArcNumber col.2, Int.toNat_natCast]
  right_inv c := Subtype.ext <| funext fun k =>
    cornerArcNumber_eq (eE := .refl E) (eF := .refl F) (fun _ _ => rfl) c.2
      (edgeSum_eq_toNat c.2) k.1 k.2

/-- Places marked negative on the sides of the triangles form a signing of a triangle gluing with
its corner arcs exactly if they form a signing of the official colouring and none of them is on a
boundary edge. -/
theorem isSigning_iff (col : {col : E → ℕ // IsCornerColouring G.side col})
    (M : F × Fin 3 → ℕ → Prop) :
    G.IsSigning (colouringEquiv G col).1 M ↔
      IsColourSigning G.side col.1 (fun f k => M (f, k)) ∧
        IsPositiveOnBoundary G.side col.1 fun f k => M (f, k) := by
  have hc := (colouringEquiv G col).2
  have hside (f : F) (k : Fin 3) : Equiv.refl E (G.side f k) = G.side (Equiv.refl F f) k := rfl
  refine ⟨fun h => ?_, fun h => isSigning_of_isColourSigning hside hc
    (edgeSum_cornerArcNumber col.2) h.1 h.2⟩
  obtain ⟨hE, hP⟩ := isEdgeCompatible_of_glue hside hc (edgeSum_cornerArcNumber col.2) h.glue
    h.boundary
  refine ⟨⟨col.2, hE, fun f k j hj hN => h.out_of_in (f, k) j hj ?_⟩, hP⟩
  have hn := col_side_eq_sideCount hside hc (edgeSum_cornerArcNumber col.2) f (k + 1)
  rwa [show nextSide (f, k) = (f, k + 1) from rfl, ← hn]

end Published2.Links.TriangleGluing
