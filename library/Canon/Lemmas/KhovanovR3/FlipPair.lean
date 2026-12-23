/-
The cubes of circles of two diagrams that differ by a move of a strand across a triangle.
-/
import Canon.Lemmas.KhovanovR3.CubePullback
import Canon.Lemmas.KhovanovR3.FlipMatches
import Canon.Lemmas.KhovanovR3.TrianglePair

/-!
# The cubes of circles of the two diagrams of a move across a triangle

Let `a`, `b`, `c` be the corner darts of a triangle of a planar diagram code `D`
(`KhovanovR3.IsTriangle`), and let the planar code `D'` be the diagram with a strand moved across
the triangle, relabelled by a bijection `e` of the crossings and a bijection `Φ` of the darts
(`KhovanovR3.IsFlipVia`).  This file shows that the cube of circles of `D` and the cube of
circles of `D'`, with its crossings named by the crossings of `D` through `e`, are related as
`KhovanovR3.IsTrianglePair` requires: both have a triangle at the same three crossings, closed
into a circle of its own by the same resolutions, and their circles match along the arcs off the
sides of the triangle.

## Main results

* `KhovanovR3.IsTriangleCube.pull`: a triangle of a cube of circles is a triangle of the cube
  with its crossings relabelled;
* `KhovanovR3.isTrianglePair_of_isFlipVia`: the pair of cubes of the two diagrams.
-/

namespace KhovanovR3

open Diagram Function ReidemeisterII KhovanovB KhovanovB.CubeCommutes LDart

section Pull

variable {ι ι' X' : Type*} [DecidableEq ι] [DecidableEq ι'] {Circ' : (ι' → Bool) → Type*}
  {circ' : ∀ s, X' → Circ' s} {p' q' : ι' → X'} {k₁ k₂ k₃ : ι} {b₃ : Bool} {W' : Set X'}

/-- A triangle of a cube of circles is a triangle of the cube with its crossings relabelled by a
bijection. -/
theorem IsTriangleCube.pull (e : ι ≃ ι')
    (hT : IsTriangleCube circ' p' q' (e k₁) (e k₂) (e k₃) b₃ W') :
    IsTriangleCube (pullCircle e circ') (p' ∘ e) (q' ∘ e) k₁ k₂ k₃ b₃ W' where
  surj := surjective_pullCircle e hT.surj
  ne₁₂ := fun h => hT.ne₁₂ (congrArg e h)
  ne₁₃ := fun h => hT.ne₁₃ (congrArg e h)
  ne₂₃ := fun h => hT.ne₂₃ (congrArg e h)
  nonempty := hT.nonempty
  small := fun s h1 h2 h3 => hT.small (s ∘ e.symm)
    (by show s (e.symm (e k₁)) = true; rw [e.symm_apply_apply]; exact h1)
    (by show s (e.symm (e k₂)) = false; rw [e.symm_apply_apply]; exact h2)
    (by show s (e.symm (e k₃)) = b₃; rw [e.symm_apply_apply]; exact h3)
  pq₁ := hT.pq₁
  pq₂ := hT.pq₂
  pq₃ := hT.pq₃
  pq_other := fun c h1 h2 h3 => hT.pq_other (e c) (fun h => h1 (e.injective h))
    (fun h => h2 (e.injective h)) (fun h => h3 (e.injective h))
  ms := fun s c hc => mergeOrSplit_pull e hT.ms s c hc

end Pull

variable {D D' : PD} {a b c : D.Dart} {e : D.Crossing ≃ D'.Crossing} {Φ : D.Dart ≃ D'.Dart}

/-- The corner darts of the triangle of the flipped diagram are the images of the darts opposite
to the corner darts of the original triangle. -/
theorem corner_flip (Φ : D.Dart ≃ D'.Dart) (x : Fin 3) :
    corner (Φ (D.opp a)) (Φ (D.opp b)) (Φ (D.opp c)) x = Φ (D.opp (corner a b c x)) := by
  match x with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl

/-- **The cubes of circles of the two diagrams of a move across a triangle.**  Let `D'` be the
planar diagram `D` with a strand moved across the triangle with corner darts `a`, `b`, `c`, and
list the corners so that the corner dart of the first lies on the overcrossing strand and the
corner dart of the second on the undercrossing strand.  Then the cube of circles of `D` and the
cube of circles of `D'`, with its crossings named by the crossings of `D`, form a pair in the
sense of `KhovanovR3.IsTrianglePair`: the inner points are the arcs on the sides of the two
triangles and the common points are the arcs off them. -/
theorem isTrianglePair_of_isFlipVia (h : IsTriangle D a b c) (hF : IsFlipVia D D' a b c e Φ)
    (hl : D.loops = D'.loops) (hD : D.IsPlanar) (hD' : D'.IsPlanar) {x₁ x₂ x₃ : Fin 3}
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (ho1 : D.isOver (corner a b c x₁) = true) (ho2 : D.isOver (corner a b c x₂) = false) :
    IsTrianglePair D.circleOf (fun k => D.edgeOf (k, 0)) (fun k => D.edgeOf (k, 2))
      (pullCircle e D'.circleOf) ((fun k => D'.edgeOf (k, 0)) ∘ e)
      ((fun k => D'.edgeOf (k, 2)) ∘ e) (corner a b c x₁).1 (corner a b c x₂).1
      (corner a b c x₃).1 (D.isOver (corner a b c x₃)) (innerEdges D a b c)
      (innerEdges D' (Φ (D.opp a)) (Φ (D.opp b)) (Φ (D.opp c))) (outerEdge D a b c)
      (flipOuterEdge Φ hl) where
  tri := isTriangleCube_of_isTriangle h hD h12 h13 h23 ho1 ho2
  tri' := by
    have hfst : ∀ x, (corner (Φ (D.opp a)) (Φ (D.opp b)) (Φ (D.opp c)) x).1 =
        e (corner a b c x).1 := by
      intro x
      rw [corner_flip, hF.fst]
      rfl
    have hov : ∀ x, D'.isOver (corner (Φ (D.opp a)) (Φ (D.opp b)) (Φ (D.opp c)) x) =
        D.isOver (corner a b c x) := by
      intro x
      rw [corner_flip, hF.isOver, isOver_opp]
    have hT' := isTriangleCube_of_isTriangle (hF.isTriangle h) hD' h12 h13 h23
      ((hov x₁).trans ho1) ((hov x₂).trans ho2)
    rw [hfst, hfst, hfst, hov] at hT'
    exact hT'.pull e
  notMem := outerEdge_notMem h
  notMem' := hF.flipOuterEdge_notMem h hl
  surj := fun x hx => exists_outerEdge_eq h hx
  surj' := fun x hx => hF.exists_flipOuterEdge_eq h hl hx
  kept := fun s h1 h2 h3 => hF.matches_kept h hl h12 h13 h23 ho1 ho2 h1 h2 h3
  layer := fun s h3 => hF.matches_open h hl h12 h13 h23 ho1 ho2 (by
    revert h3
    cases s (corner a b c x₃).1 <;> cases D.isOver (corner a b c x₃) <;> simp)

end KhovanovR3
