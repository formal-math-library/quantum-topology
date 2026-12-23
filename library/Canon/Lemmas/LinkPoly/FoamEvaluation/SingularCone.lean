import Canon.Lemmas.LinkPoly.FoamEvaluation.DegreeDecide
import Canon.Lemmas.LinkPoly.FoamEvaluation.ExampleFoams

/-!
# The cone over a tetrahedral web

* `GlFoam.Witness.singularCone`: the neighbourhood of a singular point where facets of thicknesses
  `a`, `b`, `c`, `a + b`, `b + c`, `a + b + c` meet, as a foam with boundary.
* `GlFoam.Witness.singularCone_degree`: its degree is minus the weight of the singular point.
-/

namespace GlFoam.Witness

open Triangulation FiniteCheck

/-- The vertices of the cone: its apex is `0`, and `1` to `4` are the vertices of the web. -/
def coneVertex : Fin 6 → Fin 3 → Fin 5 :=
  ![![0, 1, 4], ![0, 1, 2], ![0, 3, 2], ![0, 3, 1], ![0, 2, 4], ![0, 4, 3]]

/-- The cyclic orders at the four bindings. -/
def coneNext (s : Fin 6 × Fin 3) : Fin 6 × Fin 3 :=
  (![![(3, 2), (0, 1), (5, 0)], ![(0, 0), (1, 1), (4, 0)], ![(3, 0), (2, 1), (1, 2)],
    ![(5, 2), (3, 1), (1, 0)], ![(2, 2), (4, 1), (0, 2)], ![(4, 2), (5, 1), (2, 0)]] :
      Fin 6 → Fin 3 → Fin 6 × Fin 3) s.1 s.2

/-- The thicknesses of the six triangles of the cone. -/
def coneLabel (a b c : ℕ) : Fin 6 → ℕ := ![a, b, c, a + b, b + c, a + b + c]

/-- The successor of a dart around its end in the cone. -/
def coneSucc (d : (Fin 6 × Fin 3) × Bool) : (Fin 6 × Fin 3) × Bool :=
  dartOfIndex (([3, 28, 30, 6, 22, 2, 9, 16, 24, 23, 1, 8, 15, 25, 11, 35, 19, 14, 21, 7, 0, 12,
    34, 20, 27, 31, 5, 17, 10, 26, 33, 13, 18, 29, 4, 32] : List ℕ).getD (dartIndex d) 0)

/-- The first dart of the region of a dart in the cone. -/
def coneRegion (d : (Fin 6 × Fin 3) × Bool) : ℕ :=
  ([0, 1, 2, 0, 4, 2, 0, 7, 8, 0, 1, 8, 12, 13, 8, 12, 7, 8, 12, 7, 0, 12, 4, 0, 8, 13, 2, 8, 1,
    2, 2, 13, 12, 2, 4, 12] : List ℕ).getD (dartIndex d) 0

/-- The regions are respected by the turns. -/
theorem coneRegion_turns : ∀ x y, dartPoint coneVertex x = dartPoint coneVertex y →
    TurnsTo coneVertex coneNext (otherCorner x) y → coneRegion x = coneRegion y := by
  decide +kernel

/-- The successor is a turn. -/
theorem coneSucc_turns : ∀ x, dartPoint coneVertex (coneSucc x) = dartPoint coneVertex x ∧
    TurnsTo coneVertex coneNext (otherCorner x) (coneSucc x) := by
  decide +kernel

/-- Each region is one orbit of the successor. -/
theorem coneRegion_orbit : ∀ x y, dartPoint coneVertex x = dartPoint coneVertex y →
    coneRegion x = coneRegion y → ∃ j : Fin 7, coneSucc^[j] x = y := by
  decide +kernel

/-- Euler's formula at every vertex of the cone. -/
theorem cone_euler : ∀ v, ((Finset.univ.filter fun d => dartPoint coneVertex d = v).image
      coneRegion).card + (Finset.univ.filter fun w => w ∈ neighbours coneVertex v).card =
    (Finset.univ.filter fun t => ∃ k, coneVertex t k = v).card + 2 := by
  decide +kernel

/-- The apex has the link of a singular point. -/
theorem cone_apex : InteriorCheck coneVertex 4 0 := by
  decide +kernel

/-- The other links are letters `Y`. -/
theorem cone_links : ∀ v, v ≠ 0 → ∃ a, reach (linkGraph coneVertex v).Adj 4 a = Finset.univ ∧
    (Finset.univ.filter fun p : neighbours coneVertex v × neighbours coneVertex v =>
        (linkGraph coneVertex v).Adj p.1 p.2).card + 2 =
      2 * Fintype.card (neighbours coneVertex v) ∧
    2 ≤ Fintype.card (neighbours coneVertex v) ∧
    (∀ w, (Finset.univ.filter fun x => (linkGraph coneVertex v).Adj w x).card ≤ 3) ∧
    (branchFinset (linkGraph coneVertex v)).card ≤ 1 := by
  decide +kernel

/-- The neighbourhood of a singular point: the cone over the tetrahedral web with arcs of
thicknesses `a`, `b`, `c`, `a + b`, `b + c`, `a + b + c`. -/
def singularCone (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : Foam (Fin 5) where
  numTriangles := 6
  vertex := coneVertex
  prev := coneNext
  vertex_injective := by decide +kernel
  triangle_injective := by decide +kernel
  sides_le := by decide +kernel
  regular_opposite := by decide +kernel
  prev_of_not_binding := by decide +kernel
  prev_of_binding := by decide +kernel
  exists_thick := by decide +kernel
  thickness := Quot.lift (coneLabel a b c) fun t t' h =>
    absurd h ((by decide +kernel : ∀ t t', ¬ RegularAdj coneVertex t t') t t')
  thickness_pos := by
    rintro ⟨t⟩
    fin_cases t <;> simp [coneLabel, ha, hb, hc]
  flow s h := by
    have key : ∀ s, IsThick coneVertex coneNext s →
        s.1 = 3 ∧ (coneNext s).1 = 1 ∧ (coneNext (coneNext s)).1 = 0 ∨
        s.1 = 4 ∧ (coneNext s).1 = 2 ∧ (coneNext (coneNext s)).1 = 1 ∨
        s.1 = 5 ∧ (coneNext s).1 = 2 ∧ (coneNext (coneNext s)).1 = 3 ∨
        s.1 = 5 ∧ (coneNext s).1 = 4 ∧ (coneNext (coneNext s)).1 = 0 := by
      decide +kernel
    obtain ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ := key s h <;>
    · simp only [facetOf, coneLabel, h0, h1, h2]
      simp
      try omega
  link v _ := by
    by_cases hv : v = 0
    · exact hv ▸ Or.inl (interiorLink_of_check _ cone_apex)
    · obtain ⟨a, h1, h2, h3, h4, h5⟩ := cone_links v hv
      exact Or.inr (isBoundaryLink_of_check _ 4 a h1 h2 h3 h4 h5)
  compatible v _ := isCompatibleAt_of_certificate _ _ coneSucc coneRegion 7 coneRegion_turns
    coneSucc_turns coneRegion_orbit v (cone_euler v)

/-- The degree of the neighbourhood of a singular point is minus its weight, the sum of the six
products of two of `a`, `b`, `c`, `N - a - b - c`. -/
theorem singularCone_degree :
    (singularCone 1 2 3 Nat.one_pos Nat.two_pos (by decide)).degree 8 =
        -(1 * 2 + 2 * 3 + 3 * 2 + 2 * 1 + 1 * 3 + 2 * 2) ∧
      (singularCone 2 1 1 Nat.two_pos Nat.one_pos Nat.one_pos).degree 5 =
        -(2 * 1 + 1 * 1 + 1 * 1 + 1 * 2 + 2 * 1 + 1 * 1) := by
  simp only [Foam.degree_fin]
  decide +kernel

end GlFoam.Witness
