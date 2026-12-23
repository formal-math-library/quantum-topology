/-
The Conway knot is a mutant of the Kinoshita–Terasaka knot.
-/
import Canon.Knot.ConwayKnot
import Canon.Lemmas.Braid.YamadaBound
import Canon.Lemmas.Diagram.PresentsReorient
import Canon.Lemmas.Knot.ConwayKnotEdges
import Canon.Lemmas.Knot.IntegerPolygonSides

/-!
# The mutation between the Conway knot and the Kinoshita–Terasaka knot

A polygon with fifty-six integer vertices draws the diagram of the Conway knot with the crossings
`0`, `1`, `2`, `3`, `6` inside the circle through `(±10, ±10)` and four radial edges through it.
Turned over inside the circle it draws the diagram of the Kinoshita–Terasaka knot.  Roundings of
the two polygons differ by a turned cylinder, so they are mutants, and a diagram determines its
knot up to the choice of a direction.

## Main results

* `Knot.IsConwayKnot.isMutant_or_isMutant_reverse`: a Conway knot and a Kinoshita–Terasaka knot
  are mutants, for one of the two directions of the latter.
-/

open scoped Manifold

open Diagram

noncomputable section

namespace Knot

namespace ConwayKnotMutant

/-- The vertices of the polygon of the Conway knot. -/
def vertex : Fin (55 + 1) → ℤ × ℤ × ℤ :=
  ![(1, -5, -1), (5, -5, 1), (7, -3, 1), (5, 3, -1), (3, 5, -1), (-3, 5, 1), (-5, 3, 1),
    (-7, -3, -1), (-5, -5, -1), (-1, -5, 1), (1, -3, 1), (5, -3, -1), (7, -5, -1), (8, -8, 0),
    (12, -12, 0), (15, -15, -1), (17, -17, -1), (29, -1, 1), (31, 1, 1), (31, 30, 0),
    (-17, 30, 0), (-17, 17, -1), (-15, 15, -1), (-12, 12, 0), (-8, 8, 0), (-5, 5, -1),
    (-3, 3, -1), (3, 3, 1), (5, 5, 1), (8, 8, 0), (12, 12, 0), (15, 15, 1), (17, 17, 1),
    (17, 23, -1), (15, 25, -1), (-15, 17, 1), (-17, 15, 1), (-17, -15, -1), (-15, -17, -1),
    (15, -17, 1), (17, -15, 1), (17, 15, -1), (15, 17, -1), (15, 23, 1), (17, 25, 1),
    (29, 1, -1), (31, -1, -1), (31, -30, 0), (-17, -30, 0), (-17, -17, 1), (-15, -15, 1),
    (-12, -12, 0), (-8, -8, 0), (-7, -5, 1), (-5, -3, 1), (-1, -3, -1)]

/-- The vertices inside the circle. -/
def inner (i : Fin (55 + 1)) : Bool :=
  decide ((vertex i).1 ^ 2 + (vertex i).2.1 ^ 2 ≤ 128)

/-- The order in which the turned polygon meets the old vertices. -/
def order : Fin (55 + 1) ≃ Fin (55 + 1) where
  toFun :=
    ![15, 16, 17, 18, 19, 20, 21, 22, 23, 52, 53, 54, 55, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11,
      12, 13, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50,
      51, 24, 25, 26, 27, 28, 29, 14]
  invFun :=
    ![13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 55, 0, 1, 2, 3, 4, 5, 6, 7, 8, 49,
      50, 51, 52, 53, 54, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44,
      45, 46, 47, 48, 9, 10, 11, 12]
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel

/-- The edges with the lower passages of the turned polygon. -/
def turnedLowerEdge : Fin kinoshitaTerasakaDiagram.numCrossings → Fin (55 + 1) :=
  ![52, 0, 6, 10, 14, 18, 22, 30, 34, 38, 42]

/-- The edges with the upper passages of the turned polygon. -/
def turnedUpperEdge : Fin kinoshitaTerasakaDiagram.numCrossings → Fin (55 + 1) :=
  ![16, 36, 32, 20, 24, 50, 12, 40, 46, 28, 2]

/-- The directions of the lower passages of the turned polygon. -/
def turnedLowerDirection : Fin kinoshitaTerasakaDiagram.numCrossings → ℤˣ :=
  ![-1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1]

/-- The polygon is in disc position. -/
theorem inDisc : IntPolygon.InDisc vertex inner :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The order keeps neighbours. -/
theorem keepsNeighbours : IntPolygon.KeepsNeighbours 0 vertex inner order := by decide +kernel

/-- The polygon draws the diagram of the Conway knot. -/
theorem draws : IntPolygon.Draws conwayKnotDiagram vertex lowerEdge upperEdge lowerDirection :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by unfold Function.Injective; decide +kernel, by decide +kernel, by decide +kernel, rfl⟩

/-- The turned polygon draws the diagram of the Kinoshita–Terasaka knot. -/
theorem draws_turned : IntPolygon.Draws kinoshitaTerasakaDiagram
    (IntPolygon.turned 0 vertex inner order) turnedLowerEdge turnedUpperEdge
    turnedLowerDirection :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by unfold Function.Injective; decide +kernel, by decide +kernel, by decide +kernel, rfl⟩

/-- The dart that follows the dart `d` along the strand. -/
def nextDart (D : PD) (d : D.Dart) : D.Dart := D.opp (D.edge d)

/-- Every dart of the diagram of the Conway knot is met along the strand of the dart `(0, 2)`. -/
theorem conway_reaches : ∀ d : conwayKnotDiagram.Dart, ∃ j : Fin 22,
    d = (nextDart conwayKnotDiagram)^[j] ((0 : Fin 11), 2) ∨
      d = conwayKnotDiagram.edge ((nextDart conwayKnotDiagram)^[j] ((0 : Fin 11), 2)) := by
  decide +kernel

/-- Every dart of the diagram of the Kinoshita–Terasaka knot is met along the strand of the dart
`(0, 2)`. -/
theorem kinoshitaTerasaka_reaches : ∀ d : kinoshitaTerasakaDiagram.Dart, ∃ j : Fin 22,
    d = (nextDart kinoshitaTerasakaDiagram)^[j] ((0 : Fin 11), 2) ∨
      d = kinoshitaTerasakaDiagram.edge
        ((nextDart kinoshitaTerasakaDiagram)^[j] ((0 : Fin 11), 2)) := by
  decide +kernel

/-- Knots of one code in one strand are isotopic up to direction. -/
theorem exists_isotopicB {D : PD} {d₀ : D.Dart} {N : ℕ}
    (hD : ∀ d, ∃ j : Fin N, d = (nextDart D)^[j] d₀ ∨ d = D.edge ((nextDart D)^[j] d₀))
    {o : D.Orientation} {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : D.IsDiagramOfSphere o K)
    {o' : D.Orientation} {M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hM : D.IsDiagramOf o' M) :
    K.IsotopicB M.toSphere ∨ K.IsotopicB M.reverse.toSphere := by
  obtain ⟨L, hKL, P, ⟨comp, par, hm⟩, hP⟩ := hK
  obtain ⟨b, hb⟩ : ∃ b : Bool, b = (o.out d₀ != o'.out d₀) := ⟨_, rfl⟩
  have hout : ∀ d, o'.out d = (o.out d != b) := by
    have hf : ∀ (n : ℕ), o'.out ((nextDart D)^[n] d₀) =
        (o.out ((nextDart D)^[n] d₀) != b) := by
      intro n
      induction n with
      | zero =>
        simp only [Function.iterate_zero, id_eq, hb]
        cases o.out d₀ <;> cases o'.out d₀ <;> rfl
      | succ n ih =>
        rw [Function.iterate_succ', Function.comp_apply, nextDart, o'.out_opp, o'.out_edge,
          o.out_opp, o.out_edge, Bool.not_not, Bool.not_not]
        exact ih
    intro d
    obtain ⟨j, rfl | rfl⟩ := hD d
    · exact hf j
    · rw [o'.out_edge, o.out_edge, hf j]
      cases o.out ((nextDart D)^[(j : ℕ)] d₀) <;> cases b <;> rfl
  have hL : D.IsDiagramOf o' (L.reorient fun _ => b) :=
    ⟨_, ⟨_, _, hm.reorient (fun _ => b) hout⟩, hP.reorient _⟩
  have hiso : (L.reorient fun _ => b).IsotopicB M :=
    Link.equivalent_iff_isotopic.1 (hL.equivalent hM)
  cases b
  · refine Or.inl (hKL.trans (Link.IsotopicB.toSphere ?_))
    rwa [Link.reorient_false] at hiso
  · have h' := hiso.reverse
    rw [show (L.reorient fun _ => true) = L.reverse from rfl, Link.reverse_reverse] at h'
    exact Or.inr (hKL.trans h'.toSphere)

end ConwayKnotMutant

open ConwayKnotMutant in
/-- **The Conway knot and the Kinoshita–Terasaka knot are mutants**, for one of the two directions
of the latter. -/
theorem IsConwayKnot.isMutant_or_isMutant_reverse
    {C KT : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hC : IsConwayKnot C) (hKT : IsKinoshitaTerasakaKnot KT) :
    C.IsMutant KT ∨ C.IsMutant KT.reverse := by
  obtain ⟨L, L', ⟨p, hp⟩, ⟨q, hq⟩, hturn⟩ :=
    IntPolygon.exists_turnedRoundings inDisc keepsNeighbours draws draws_turned
  obtain ⟨o, ho⟩ := hC
  obtain ⟨o', ho'⟩ := hKT
  -- a cylinder turn from the direction of `C`
  obtain ⟨M, M', hCM, hMM', hKM⟩ : ∃ M M' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      C.IsotopicB M.toSphere ∧ M.IsCylinderTurn M' 0 ∧
        (KT.IsotopicB M'.toSphere ∨ KT.IsotopicB M'.reverse.toSphere) := by
    have hK := exists_isotopicB kinoshitaTerasaka_reaches ho' hq
    rcases exists_isotopicB conway_reaches ho hp with h | h
    · exact ⟨L, L', h, hturn, hK⟩
    · refine ⟨L.reverse, L'.reverse, h, hturn.reverse, ?_⟩
      rw [Link.reverse_reverse]
      exact hK.symm
  obtain ⟨φ, hφ⟩ := hMM'.exists_isMutationAlong
  rcases hKM with h | h
  · exact Or.inl ⟨_, _, φ, 0, hCM, hφ, h.symm⟩
  · refine Or.inr ⟨_, _, φ, 0, hCM, hφ, ?_⟩
    have h' := h.symm.reverse
    rwa [Link.toSphere_reverse, Link.reverse_reverse] at h'

end Knot
