/-
Examples of closed surfaces glued from few triangles.
-/
import Canon.Published2.TriangleGluing.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Fin

/-!
# Gluings of two and four triangles

* `pillow`: two triangles glued along their boundaries, a sphere.
* `torus`: the two halves of a square with opposite sides identified.
* `kleinBottle`: the same square with one pair of sides reversed.
* `projectivePlane`: a disc of two triangles with opposite boundary points identified.
* `cones`: two triangles, each folded to a cone and glued along the remaining sides, a sphere.
* `tetrahedron`: the boundary of a tetrahedron, a sphere.
* `sphereAndTorus`: two components.
* `vertexAt_eq_iff_of_label`: vertices are recognised by a labelling of the corners.
-/

universe u v

namespace Published2.TriangleGluing

/-- Two triangles glued along their boundaries, corresponding vertices together. -/
def pillow : TriangleGluing Bool where
  partner s := (!s.1, s.2)
  vertexMap _ := 1
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

/-- The torus: each side of one triangle is glued to the side of the other with the same number,
with its two ends exchanged. -/
def torus : TriangleGluing Bool where
  partner s := (!s.1, s.2)
  vertexMap s := Equiv.swap (s.2 + 1) (s.2 + 2)
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

/-- The Klein bottle: as for the torus, but the ends of the side `0` are not exchanged. -/
def kleinBottle : TriangleGluing Bool where
  partner s := (!s.1, s.2)
  vertexMap s := if s.2 = 0 then 1 else Equiv.swap (s.2 + 1) (s.2 + 2)
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

/-- The projective plane: two triangles glued along their boundaries, with the ends of the side `2`
exchanged. -/
def projectivePlane : TriangleGluing Bool where
  partner s := (!s.1, s.2)
  vertexMap s := if s.2 = 2 then Equiv.swap 0 1 else 1
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

/-- Two cones: in each triangle the sides `0` and `1` are glued to each other, fixing the vertex `2`
that they share, and the sides `2` of the two triangles are glued. -/
def cones : TriangleGluing Bool where
  partner s := if s.2 = 2 then (!s.1, 2) else (s.1, 1 - s.2)
  vertexMap s := if s.2 = 2 then 1 else Equiv.swap 0 1
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

/-- The boundary of a tetrahedron with the vertices `0, 1, 2, 3`: the triangle `t` is the face
opposite the vertex `t`, with the other vertices in increasing order, and the two sides along an
edge are glued by the identity of the edge. -/
def tetrahedron : TriangleGluing (Fin 4) where
  partner s := (s.1.succAbove s.2, s.2.predAbove s.1)
  vertexMap s := ![![1, Equiv.swap 0 1, finRotate 3], ![1, 1, Equiv.swap 1 2],
    ![Equiv.swap 0 1, 1, 1], ![(finRotate 3)⁻¹, Equiv.swap 1 2, 1]] s.1 s.2
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

/-- A sphere beside a torus: the triangles `(true, b)` form a pillow and the triangles `(false, b)`
a torus. -/
def sphereAndTorus : TriangleGluing (Bool × Bool) where
  partner s := ((s.1.1, !s.1.2), s.2)
  vertexMap s := if s.1.1 then 1 else Equiv.swap (s.2 + 1) (s.2 + 2)
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

variable {τ : Type u} (g : TriangleGluing τ)

/-- The corner to which the corner `c` is glued along the side `i` of its triangle, and `c` itself
if this side does not end at `c`. -/
def turn (i : Fin 3) (c : τ × Fin 3) : τ × Fin 3 :=
  if i = c.2 then c else ((g.partner (c.1, i)).1, g.vertexMap (c.1, i) c.2)

/-- The corner across a side has the same vertex. -/
theorem vertexAt_turn (i : Fin 3) (c : τ × Fin 3) : g.vertexAt (g.turn i c) = g.vertexAt c := by
  unfold turn
  split_ifs with h
  · rfl
  · exact (Quot.sound ⟨i, h, rfl⟩).symm

/-- Let the corners be labelled so that a corner and the corner across a side have the same label,
and corners with equal labels are joined by at most three such steps. Then the labels are the
vertices. -/
theorem vertexAt_eq_iff_of_label {V : Type v} (l : τ × Fin 3 → V)
    (h1 : ∀ c i, l (g.turn i c) = l c)
    (h2 : ∀ c d, l c = l d → ∃ i j k, g.turn i (g.turn j (g.turn k c)) = d) (c d : τ × Fin 3) :
    g.vertexAt c = g.vertexAt d ↔ l c = l d := by
  refine ⟨fun h => congrArg (Quot.lift l ?_) h, fun h => ?_⟩
  · rintro c d ⟨i, hi, rfl⟩
    exact (h1 c i).symm.trans (congrArg l (if_neg hi))
  · obtain ⟨i, j, k, rfl⟩ := h2 c d h
    simp only [vertexAt_turn]

/-- With such a labelling the vertices are counted by the labels that occur. -/
theorem card_vertex_of_label {V : Type v} (l : τ × Fin 3 → V)
    (h : ∀ c d, g.vertexAt c = g.vertexAt d ↔ l c = l d) (hl : Function.Surjective l) :
    Nat.card g.Vertex = Nat.card V := by
  refine Nat.card_eq_of_bijective (Quot.lift l fun c d hcd => (h c d).1 (Quot.sound hcd)) ⟨?_, ?_⟩
  · rintro ⟨c⟩ ⟨d⟩ hcd
    exact (h c d).2 hcd
  · intro x
    obtain ⟨c, rfl⟩ := hl x
    exact ⟨g.vertexAt c, rfl⟩

/-- With such a labelling the degree of a vertex is the number of corners with its label. -/
theorem degree_of_label {V : Type v} (l : τ × Fin 3 → V)
    (h : ∀ c d, g.vertexAt c = g.vertexAt d ↔ l c = l d) (c : τ × Fin 3) :
    g.degree (g.vertexAt c) = Nat.card {d // l d = l c} :=
  Nat.card_congr (Equiv.subtypeEquivRight fun d => h d c)

/-- The vertices of the pillow are the numbers of the corners. -/
theorem vertexAt_pillow (c d : Bool × Fin 3) : pillow.vertexAt c = pillow.vertexAt d ↔ c.2 = d.2 :=
  vertexAt_eq_iff_of_label pillow Prod.snd (by decide) (by decide) c d

/-- The torus has one vertex. -/
theorem vertexAt_torus (c d : Bool × Fin 3) : torus.vertexAt c = torus.vertexAt d ↔ () = () :=
  vertexAt_eq_iff_of_label torus (fun _ => ()) (by decide) (by decide) c d

/-- The Klein bottle has one vertex. -/
theorem vertexAt_kleinBottle (c d : Bool × Fin 3) :
    kleinBottle.vertexAt c = kleinBottle.vertexAt d ↔ () = () :=
  vertexAt_eq_iff_of_label kleinBottle (fun _ => ()) (by decide) (by decide) c d

/-- The corners `0` and `1` of the projective plane form one vertex, and the corners `2` another. -/
theorem vertexAt_projectivePlane (c d : Bool × Fin 3) :
    projectivePlane.vertexAt c = projectivePlane.vertexAt d ↔ decide (c.2 = 2) = decide (d.2 = 2) :=
  vertexAt_eq_iff_of_label projectivePlane (fun c => decide (c.2 = 2)) (by decide) (by decide) c d

/-- The two tips of the cones are vertices, and the other corners form a third. -/
theorem vertexAt_cones (c d : Bool × Fin 3) : cones.vertexAt c = cones.vertexAt d ↔
    (if c.2 = 2 then some c.1 else none) = if d.2 = 2 then some d.1 else none :=
  vertexAt_eq_iff_of_label cones (fun c => if c.2 = 2 then some c.1 else none) (by decide)
    (by decide) c d

/-- The vertices of a sphere beside a torus: the three of the pillow and that of the torus. -/
theorem vertexAt_sphereAndTorus (c d : (Bool × Bool) × Fin 3) :
    sphereAndTorus.vertexAt c = sphereAndTorus.vertexAt d ↔
      (if c.1.1 then some c.2 else none) = if d.1.1 then some d.2 else none :=
  vertexAt_eq_iff_of_label sphereAndTorus (fun c => if c.1.1 then some c.2 else none) (by decide)
    (by decide) c d

/-- The vertices of the boundary of the tetrahedron are those of the tetrahedron. -/
theorem vertexAt_tetrahedron (c d : Fin 4 × Fin 3) :
    tetrahedron.vertexAt c = tetrahedron.vertexAt d ↔ c.1.succAbove c.2 = d.1.succAbove d.2 :=
  vertexAt_eq_iff_of_label tetrahedron (fun c => c.1.succAbove c.2) (by decide) (by decide) c d

end Published2.TriangleGluing
