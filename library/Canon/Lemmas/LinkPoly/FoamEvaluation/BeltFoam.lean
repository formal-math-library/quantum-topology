/-
A closed foam with two circles of one pair of pigments that other bindings join.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.ExampleFoams

/-!
# Two circles joined by other bindings

Three spheres, one for each of three pigments.  The first two coincide along a belt, the third
coincides with the first along a disc that crosses the belt.  The union is a closed foam with four
singular points.  The first two pigments have the two borders `0 1 2` and `3 4 5` of the belt as
their circles.  The bindings `0 3` and `2 5`, which run across the belt and split the third pigment
from the other two, join these circles.  So a pair of pigments can have more circles than the union
of all bindings has connected parts, and more than the union of those bindings at which the thick
facet carries both pigments.

## Main definitions and results

* `GlFoam.Witness.beltFoam`: the foam.
* `GlFoam.Witness.belt_joined`: a binding at which the thick facet carries both pigments joins the
  two circles.
-/

namespace GlFoam.Witness

open Triangulation FiniteCheck

/-- The vertices of the belt foam: `0 1 2` and `3 4 5` are the borders of the belt, `6` and `7` the
poles of the first sphere. -/
def beltVertex : Fin 18 → Fin 3 → Fin 8 :=
  ![![0, 1, 3], ![1, 4, 3], ![1, 5, 4], ![1, 2, 5], ![0, 5, 2], ![0, 3, 5], ![0, 6, 1],
    ![1, 6, 2], ![0, 2, 6], ![3, 4, 7], ![4, 5, 7], ![3, 7, 5], ![0, 2, 1], ![3, 4, 5],
    ![6, 5, 2], ![6, 7, 5], ![6, 3, 7], ![6, 0, 3]]

/-- The cyclic orders of the belt foam. -/
def beltNext (s : Fin 18 × Fin 3) : Fin 18 × Fin 3 :=
  (![![(12, 2), (0, 1), (5, 0)], ![(1, 0), (13, 0), (1, 2)], ![(2, 0), (13, 1), (2, 2)],
    ![(12, 1), (4, 1), (3, 2)], ![(4, 0), (14, 1), (12, 0)], ![(17, 1), (13, 2), (5, 2)],
    ![(8, 2), (6, 1), (0, 0)], ![(7, 0), (8, 1), (3, 0)], ![(4, 2), (14, 2), (17, 0)],
    ![(1, 1), (9, 1), (11, 0)], ![(2, 1), (11, 1), (10, 2)], ![(16, 1), (15, 1), (5, 1)],
    ![(8, 0), (7, 2), (6, 2)], ![(9, 0), (10, 0), (11, 2)], ![(14, 0), (3, 1), (7, 1)],
    ![(15, 0), (10, 1), (15, 2)], ![(16, 0), (9, 2), (16, 2)], ![(6, 0), (0, 2), (17, 2)]] :
      Fin 18 → Fin 3 → Fin 18 × Fin 3) s.1 s.2

/-- The pigments of the triangles of the belt foam: `0` and `1` on the belt, `0` and `2` on the disc
along which the first and the third sphere coincide. -/
def beltSet : Fin 18 → Finset (Fin 3) :=
  ![{0, 1, 2}, {0, 1, 2}, {0, 1, 2}, {0, 1, 2}, {0, 1}, {0, 1}, {0, 2}, {0, 2}, {0}, {0, 2}, {0, 2},
    {0}, {1}, {1}, {2}, {2}, {2}, {2}]

/-- The successor of a dart around its end in the belt foam. -/
def beltSucc (d : (Fin 18 × Fin 3) × Bool) : (Fin 18 × Fin 3) × Bool :=
  dartOfIndex (([10, 31, 104, 77, 40, 11, 54, 3, 2, 17, 16, 79, 60, 7, 6, 23, 22, 81, 86, 13, 12,
    75, 46, 27, 87, 73, 48, 35, 34, 21, 70, 25, 24, 5, 105, 83, 42, 76, 0, 53, 102, 43, 88, 74,
    18, 39, 38, 51, 89, 37, 103, 72, 28, 45, 64, 67, 98, 78, 8, 65, 92, 57, 56, 80, 14, 69, 93,
    82, 32, 59, 99, 63, 47, 1, 41, 29, 49, 19, 61, 33, 71, 9, 55, 15, 20, 50, 44, 95, 94, 26, 62,
    85, 84, 101, 100, 68, 58, 91, 90, 107, 106, 66, 4, 97, 96, 52, 36, 30] : List ℕ).getD
      (dartIndex d) 0)

/-- The first dart of the region of a dart in the belt foam. -/
def beltRegion (d : (Fin 18 × Fin 3) × Bool) : ℕ :=
  ([0, 1, 2, 3, 4, 5, 6, 3, 2, 9, 0, 5, 12, 3, 6, 15, 0, 9, 18, 3, 12, 21, 0, 15, 24, 1, 26, 15,
    28, 21, 30, 1, 24, 5, 28, 15, 36, 37, 0, 39, 4, 41, 36, 41, 18, 39, 0, 47, 26, 37, 50, 47, 28,
    39, 6, 55, 56, 57, 2, 59, 12, 57, 56, 63, 6, 59, 66, 55, 24, 59, 30, 63, 47, 1, 41, 21, 37, 3,
    57, 5, 63, 9, 55, 15, 12, 50, 18, 24, 36, 26, 56, 50, 12, 66, 36, 24, 2, 50, 56, 30, 36, 66,
    4, 50, 2, 28, 36, 30] : List ℕ).getD (dartIndex d) 0

set_option maxRecDepth 4000 in
/-- The regions are respected by the turns. -/
theorem beltRegion_turns : ∀ a b, dartPoint beltVertex a = dartPoint beltVertex b →
    TurnsTo beltVertex beltNext (otherCorner a) b → beltRegion a = beltRegion b := by
  decide +kernel

set_option maxRecDepth 4000 in
/-- The successor is a turn. -/
theorem beltSucc_turns : ∀ a, dartPoint beltVertex (beltSucc a) = dartPoint beltVertex a ∧
    TurnsTo beltVertex beltNext (otherCorner a) (beltSucc a) := by
  decide +kernel

set_option maxRecDepth 4000 in
/-- Each region is one orbit of the successor. -/
theorem beltRegion_orbit : ∀ a b, dartPoint beltVertex a = dartPoint beltVertex b →
    beltRegion a = beltRegion b → ∃ j : Fin 7, beltSucc^[j] a = b := by
  decide +kernel

/-- Euler's formula at every vertex of the belt foam. -/
theorem belt_euler : ∀ v, ((Finset.univ.filter fun d => dartPoint beltVertex d = v).image
      beltRegion).card + (Finset.univ.filter fun w => w ∈ neighbours beltVertex v).card =
    (Finset.univ.filter fun t => ∃ k, beltVertex t k = v).card + 2 := by
  decide +kernel

/-- The links of the belt foam. -/
theorem belt_links : ∀ v, InteriorCheck beltVertex 8 v := by
  decide +kernel

/-- The union of three spheres that coincide in part. -/
def beltFoam : Foam (Fin 8) where
  numTriangles := 18
  vertex := beltVertex
  prev := beltNext
  vertex_injective := by decide +kernel
  triangle_injective := by decide +kernel
  sides_le := by decide +kernel
  regular_opposite := by decide +kernel
  prev_of_not_binding := by decide +kernel
  prev_of_binding := by decide +kernel
  exists_thick := by decide +kernel
  thickness := Quot.lift (fun t => (beltSet t).card) (by decide +kernel)
  thickness_pos := by
    rintro ⟨t⟩
    exact (by decide +kernel : ∀ t, 0 < (beltSet t).card) t
  flow := by
    have key : ∀ s, IsThick beltVertex beltNext s → (beltSet s.1).card =
        (beltSet (beltNext s).1).card + (beltSet (beltNext (beltNext s)).1).card := by
      decide +kernel
    exact key
  link v _ := Or.inl (interiorLink_of_check _ (belt_links v))
  compatible v _ := isCompatibleAt_of_certificate _ _ beltSucc beltRegion 7
    beltRegion_turns beltSucc_turns beltRegion_orbit v (belt_euler v)

/-- The belt foam is closed. -/
theorem beltFoam_isClosed : beltFoam.IsClosed := by
  show ∀ s, ¬ IsBoundary beltVertex s
  decide +kernel

/-- The two circles of the first two pigments are joined by a binding at which the thick facet
carries both pigments, and so does one of the thin ones. -/
theorem belt_joined : ∃ s, IsThick beltVertex beltNext s ∧ edge beltVertex s = s(0, 3) ∧
    ({0, 1} : Finset (Fin 3)) ⊆ beltSet s.1 ∧
    (({0, 1} : Finset (Fin 3)) ⊆ beltSet (beltNext s).1 ∨
      ({0, 1} : Finset (Fin 3)) ⊆ beltSet (beltNext (beltNext s)).1) := by
  decide +kernel

end GlFoam.Witness
