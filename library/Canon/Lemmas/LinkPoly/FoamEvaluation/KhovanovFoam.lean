/-
Khovanov's webs and foams.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovPreFoam
import Canon.Lemmas.LinkPoly.FoamEvaluation.SurfaceEuler
import Canon.LinkPoly.FoamEvaluation.Evaluation
import Canon.LinkPoly.FoamEvaluation.StackData

/-!
# Khovanov's webs and foams

A closed web is an oriented trivalent graph in the plane all of whose vertices are sources or
sinks, and a foam is a surface in the slab `ℝ² × [0, 1]` with singular curves, along which three
oriented sheets meet, whose boundaries run the same way along the curve.  Neither carries
thicknesses.  Both are drawn piecewise linearly.

## Main definitions

* `KhovanovFoam.Web`: a closed web.
* `KhovanovFoam.IsComplex`: oriented triangles in space make up a foam.
* `KhovanovFoam.Foam`: a foam between two webs.
* `KhovanovFoam.preFoam`: the pre-foam underlying a closed foam.
* `KhovanovFoam.value`: the evaluation of a closed foam.
-/

namespace KhovanovFoam

open GlFoam GlFoam.Triangulation LinkPoly.FoamEvaluation

/-- A closed web, drawn in the plane with `numEdges` directed segments: two segments have at most
an end point in common, and at every end point either one segment comes in and one goes out, or
three come in, or three go out. -/
structure Web where
  /-- The number of segments. -/
  numEdges : ℕ
  /-- The point at which a segment starts. -/
  tail : Fin numEdges → ℝ × ℝ
  /-- The point at which a segment ends. -/
  head : Fin numEdges → ℝ × ℝ
  /-- A segment is not a point. -/
  tail_ne_head : ∀ e, tail e ≠ head e
  /-- Two different segments have nothing but a common end point in common. -/
  meet : ∀ e e', e ≠ e' → segment ℝ (tail e) (head e) ∩ segment ℝ (tail e') (head e') ⊆
    ({tail e, head e} : Set (ℝ × ℝ)) ∩ {tail e', head e'}
  /-- The number of segments that end and that start at a point. -/
  degree : ∀ p, ((Finset.univ.filter fun e => head e = p).card,
    (Finset.univ.filter fun e => tail e = p).card) ∈
      ({(0, 0), (1, 1), (3, 0), (0, 3)} : Set (ℕ × ℕ))

/-- The empty web. -/
def Web.empty : Web where
  numEdges := 0
  tail := Fin.elim0
  head := Fin.elim0
  tail_ne_head e := e.elim0
  meet e := e.elim0
  degree p := by simp

section Complex

variable {T : ℕ} (vertex : Fin T → Fin 3 → (ℝ × ℝ) × ℝ)

/-- The oriented triangles `vertex` in space make up a foam, possibly with boundary: two of them
meet only in a common side or corner; along an edge inside the foam either two triangles meet,
whose boundaries run along it in opposite directions, or three, whose boundaries all run in the
same direction, the singular edges; the triangles around a corner are connected through their
sides there, and at most one singular edge starts there and at most one ends. -/
structure IsComplex : Prop where
  /-- The triangles are not degenerate. -/
  affineIndependent : ∀ t, AffineIndependent ℝ (vertex t)
  /-- Two triangles do not have the same vertices. -/
  triangle_injective : Function.Injective fun t => Finset.univ.image (vertex t)
  /-- Two triangles meet only in what is spanned by their common vertices. -/
  meet : ∀ t t', convexHull ℝ (Set.range (vertex t)) ∩ convexHull ℝ (Set.range (vertex t')) ⊆
    convexHull ℝ (Set.range (vertex t) ∩ Set.range (vertex t'))
  /-- At most three triangles meet along an edge. -/
  sides_le : ∀ s, (sidesAlong vertex s).card ≤ 3
  /-- The boundaries of two triangles run along their common edge in opposite directions. -/
  regular_opposite : ∀ s s', s ≠ s' → edge vertex s' = edge vertex s → IsRegular vertex s →
    tail vertex s' = head vertex s
  /-- The boundaries of three triangles run along their common edge in the same direction. -/
  singular_parallel : ∀ s s', edge vertex s' = edge vertex s → IsBinding vertex s →
    tail vertex s' = tail vertex s
  /-- The triangles around a corner are connected through their sides there. -/
  link_connected : ∀ a b : Fin T × Fin 3, vertex a.1 a.2 = vertex b.1 b.2 →
    Relation.EqvGen (CornerAdj vertex) a b
  /-- At most one singular edge starts at a point. -/
  singular_out : ∀ s s', IsBinding vertex s → IsBinding vertex s' →
    tail vertex s = tail vertex s' → head vertex s = head vertex s'
  /-- At most one singular edge ends at a point. -/
  singular_in : ∀ s s', IsBinding vertex s → IsBinding vertex s' →
    head vertex s = head vertex s' → tail vertex s = tail vertex s'

/-- The triangles `vertex` lie in the slab `ℝ² × [0, 1]`, their boundary lies in the two planes at
its ends and is the web `top` in the upper and the web `bottom`, reversed, in the lower one, and
they meet the planes nowhere else; a singular edge that ends in one of the planes is not continued
there. -/
structure IsBetween (bottom top : Web) : Prop where
  /-- The triangles lie in the slab. -/
  mem_slab : ∀ t k, (vertex t k).2 ∈ Set.Icc (0 : ℝ) 1
  /-- No triangle lies in the boundary of the slab: each has a vertex inside. -/
  exists_inner : ∀ t, ∃ k, (vertex t k).2 ∈ Set.Ioo (0 : ℝ) 1
  /-- The sides on the boundary of the foam are those in the boundary of the slab. -/
  isBoundary_iff : ∀ s, IsBoundary vertex s ↔ ((tail vertex s).2 = 0 ∧ (head vertex s).2 = 0) ∨
    ((tail vertex s).2 = 1 ∧ (head vertex s).2 = 1)
  /-- The sides in the lower plane are the segments of the bottom web, run through backwards. -/
  bottom_side : ∀ v w, (∃ s, tail vertex s = (v, 0) ∧ head vertex s = (w, 0)) ↔
    ∃ e, bottom.head e = v ∧ bottom.tail e = w
  /-- The sides in the upper plane are the segments of the top web. -/
  top_side : ∀ v w, (∃ s, tail vertex s = (v, 1) ∧ head vertex s = (w, 1)) ↔
    ∃ e, top.tail e = v ∧ top.head e = w
  /-- A vertex in the lower plane is an end of a segment of the bottom web. -/
  bottom_point : ∀ t k, (vertex t k).2 = 0 →
    ∃ e, bottom.tail e = (vertex t k).1 ∨ bottom.head e = (vertex t k).1
  /-- A vertex in the upper plane is an end of a segment of the top web. -/
  top_point : ∀ t k, (vertex t k).2 = 1 →
    ∃ e, top.tail e = (vertex t k).1 ∨ top.head e = (vertex t k).1
  /-- Singular edges follow each other only inside the slab. -/
  singular_inner : ∀ s s', IsBinding vertex s → IsBinding vertex s' →
    head vertex s = tail vertex s' → (head vertex s).2 ∈ Set.Ioo (0 : ℝ) 1

end Complex

/-- A foam from the web `bottom` to the web `top`: oriented triangles in the slab `ℝ² × [0, 1]`
that make up a foam with these webs as its boundary, with a number of dots on each triangle. -/
structure Foam (bottom top : Web) where
  /-- The number of triangles. -/
  numTriangles : ℕ
  /-- The vertices of a triangle, in the order of its orientation. -/
  vertex : Fin numTriangles → Fin 3 → (ℝ × ℝ) × ℝ
  /-- The number of dots on a triangle. -/
  dots : Fin numTriangles → ℕ
  /-- The triangles make up a foam. -/
  isComplex : IsComplex vertex
  /-- The foam runs between the two webs. -/
  isBetween : IsBetween vertex bottom top

section Evaluation

variable {T : ℕ} (vertex : Fin T → Fin 3 → (ℝ × ℝ) × ℝ)

/-- Two sides along singular edges have an end in common. -/
def SingularMeet (s s' : {s // IsBinding vertex s}) : Prop :=
  ∃ v, v ∈ edge vertex s.1 ∧ v ∈ edge vertex s'.1

/-- The singular curves of a foam. -/
abbrev SingularCurve : Type := Quot (SingularMeet vertex)

/-- The vector from a side into its triangle. -/
def inward (s : Fin T × Fin 3) : (ℝ × ℝ) × ℝ := vertex s.1 (s.2 + 2) - tail vertex s

/-- The sides `s`, `s'`, `s''` along one singular edge follow each other in this order when one
turns around it by the left-hand rule, which is Khovanov's convention (Figure 20).  By the
right-hand rule the evaluation of a foam would change by the sign of the parity of the number of
its singular curves. -/
def IsTurn (s s' s'' : Fin T × Fin 3) : Prop :=
  edge vertex s' = edge vertex s ∧ edge vertex s'' = edge vertex s ∧
    LeftHandOrder (head vertex s - tail vertex s) (inward vertex s) (inward vertex s')
      (inward vertex s'')

open Classical in
/-- The three sides along the edge of a side, in the order of the left-hand rule. -/
noncomputable def turn (s : Fin T × Fin 3) : Fin 3 → Fin T × Fin 3 :=
  if h : ∃ p : (Fin T × Fin 3) × (Fin T × Fin 3), IsTurn vertex s p.1 p.2 then
    ![s, h.choose.1, h.choose.2] else fun _ => s

/-- The triangles of a facet. -/
noncomputable def facetTriangles (f : Facet vertex) : Finset (Fin T) :=
  open Classical in Finset.univ.filter fun t => facetOf vertex t = f

/-- The facets that meet at a singular curve, in the order of the left-hand rule. -/
noncomputable def annulus (C : SingularCurve vertex) (i : Fin 3) : Facet vertex :=
  facetOf vertex (turn vertex C.out.1 i).1

/-- The pre-foam underlying a closed foam with `dots t` dots on the triangle `t`.  The genus `g` of
a facet with `b` boundary circles is read off its Euler characteristic, which is `2 - 2 g - b` for
the facets of a closed foam (`KhovanovFoam.IsLabelling.two_mul_one_sub_genus`). -/
noncomputable abbrev preFoam (dots : Fin T → ℕ) : PreFoam where
  Facet := Facet vertex
  Circle := SingularCurve vertex
  finite_facet := inferInstance
  finite_circle := inferInstance
  genus f := ((2 - eulerChar vertex (facetTriangles vertex f) -
    Nat.card {x : SingularCurve vertex × Fin 3 // annulus vertex x.1 x.2 = f}) / 2).toNat
  dots f := ∑ t ∈ facetTriangles vertex f, dots t
  annulus := annulus vertex

/-- The evaluation of a closed foam: that of the underlying pre-foam. -/
noncomputable def value (dots : Fin T → ℕ) : ℤ := (preFoam vertex dots).value

/-- A colouring of the triangles of a foam: the colour does not change across regular edges, and
the three triangles along a singular edge have three different colours. -/
def IsColouring (c : Fin T → Fin 3) : Prop :=
  ∀ s s', s ≠ s' → edge vertex s' = edge vertex s →
    (IsRegular vertex s → c s'.1 = c s.1) ∧ (IsBinding vertex s → c s'.1 ≠ c s.1)

end Evaluation

end KhovanovFoam
