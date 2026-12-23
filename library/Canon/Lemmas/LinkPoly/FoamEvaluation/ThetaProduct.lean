import Canon.Lemmas.LinkPoly.FoamEvaluation.ExampleFoams

/-!
# The theta web times an interval

* `GlFoam.Witness.thetaProduct`: the foam with boundary made of the theta web with arcs of
  thicknesses `a`, `b`, `a + b` times an interval.  Both of its bindings have their ends on the
  boundary.

It serves as an example of a foam with boundary.
-/

namespace GlFoam.Witness

open Triangulation FiniteCheck

/-- The vertices of the product: `0`, `1` are the vertices of the bottom web and `2`, `3`, `4`
points on its arcs; five is added at the top. -/
def thetaProductVertex : Fin 12 → Fin 3 → Fin 10 :=
  ![![0, 2, 7], ![0, 7, 5], ![2, 1, 6], ![2, 6, 7], ![0, 3, 8], ![0, 8, 5], ![3, 1, 6], ![3, 6, 8], ![1, 4, 9], ![1, 9, 6], ![4, 0, 5], ![4, 5, 9]]

/-- The cyclic orders at the two bindings. -/
def thetaProductNext (s : Fin 12 × Fin 3) : Fin 12 × Fin 3 :=
  (![![(0, 0), (0, 1), (0, 2)],
    ![(1, 0), (1, 1), (5, 2)],
    ![(2, 0), (6, 1), (2, 2)],
    ![(3, 0), (3, 1), (3, 2)],
    ![(4, 0), (4, 1), (4, 2)],
    ![(5, 0), (5, 1), (10, 1)],
    ![(6, 0), (9, 2), (6, 2)],
    ![(7, 0), (7, 1), (7, 2)],
    ![(8, 0), (8, 1), (8, 2)],
    ![(9, 0), (9, 1), (2, 1)],
    ![(10, 0), (1, 2), (10, 2)],
    ![(11, 0), (11, 1), (11, 2)]] :
      Fin 12 → Fin 3 → Fin 12 × Fin 3) s.1 s.2

/-- The arc of a triangle of the product. -/
def thetaProductSheet : Fin 12 → Fin 3 := ![0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2]

/-- The successor of a dart around its end in the product. -/
def thetaProductSucc (d : (Fin 12 × Fin 3) × Bool) : (Fin 12 × Fin 3) × Bool :=
  dartOfIndex (([22, 7, 6, 0, 1, 23, 9, 63, 35, 5, 4, 8, 39, 19, 18, 12, 13, 59, 21, 3, 2, 17, 16, 20,
    46, 31, 30, 24, 25, 47, 33, 10, 62, 29, 28, 32, 58, 43, 42, 36, 37, 14, 45, 27, 26,
    41, 40, 44, 70, 55, 54, 48, 49, 71, 57, 15, 38, 53, 52, 56, 34, 67, 66, 60, 61, 11,
    69, 51, 50, 65, 64, 68] : List ℕ).getD (dartIndex d) 0)

/-- The first dart of the region of a dart in the product. -/
def thetaProductRegion (d : (Fin 12 × Fin 3) × Bool) : ℕ :=
  ([0, 1, 2, 0, 1, 2, 2, 1, 8, 2, 1, 8, 12, 0, 14, 12, 0, 14, 14, 0, 2, 14, 0, 2, 24, 1,
    26, 24, 1, 26, 26, 1, 8, 26, 1, 8, 12, 24, 14, 12, 24, 14, 14, 24, 26, 14, 24, 26,
    48, 12, 50, 48, 12, 50, 50, 12, 14, 50, 12, 14, 1, 48, 8, 1, 48, 8, 8, 48, 50, 8,
    48, 50] : List ℕ).getD (dartIndex d) 0

/-- The regions are respected by the turns. -/
theorem thetaProductRegion_turns : ∀ x y,
    dartPoint thetaProductVertex x = dartPoint thetaProductVertex y →
    TurnsTo thetaProductVertex thetaProductNext (otherCorner x) y →
      thetaProductRegion x = thetaProductRegion y := by
  decide +kernel

/-- The successor is a turn. -/
theorem thetaProductSucc_turns : ∀ x,
    dartPoint thetaProductVertex (thetaProductSucc x) = dartPoint thetaProductVertex x ∧
      TurnsTo thetaProductVertex thetaProductNext (otherCorner x) (thetaProductSucc x) := by
  decide +kernel

/-- Each region is one orbit of the successor. -/
theorem thetaProductRegion_orbit : ∀ x y,
    dartPoint thetaProductVertex x = dartPoint thetaProductVertex y →
    thetaProductRegion x = thetaProductRegion y →
      ∃ j : Fin 11, thetaProductSucc^[j] x = y := by
  decide +kernel

/-- Euler's formula at every vertex of the product. -/
theorem thetaProduct_euler : ∀ v,
    ((Finset.univ.filter fun d => dartPoint thetaProductVertex d = v).image
      thetaProductRegion).card +
        (Finset.univ.filter fun w => w ∈ neighbours thetaProductVertex v).card =
    (Finset.univ.filter fun t => ∃ k, thetaProductVertex t k = v).card + 2 := by
  decide +kernel

/-- Every link of the product is a tree with at most one branch point. -/
theorem thetaProduct_links : ∀ v, ∃ a, reach (linkGraph thetaProductVertex v).Adj 6 a = Finset.univ ∧
    (Finset.univ.filter fun p : neighbours thetaProductVertex v × neighbours thetaProductVertex v =>
        (linkGraph thetaProductVertex v).Adj p.1 p.2).card + 2 =
      2 * Fintype.card (neighbours thetaProductVertex v) ∧
    2 ≤ Fintype.card (neighbours thetaProductVertex v) ∧
    (∀ w, (Finset.univ.filter fun x => (linkGraph thetaProductVertex v).Adj w x).card ≤ 3) ∧
    (branchFinset (linkGraph thetaProductVertex v)).card ≤ 1 := by
  decide +kernel

/-- The theta web with arcs of thicknesses `a`, `b`, `a + b` times an interval. -/
def thetaProduct (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : Foam (Fin 10) where
  numTriangles := 12
  vertex := thetaProductVertex
  prev := thetaProductNext
  vertex_injective := by decide +kernel
  triangle_injective := by decide +kernel
  sides_le := by decide +kernel
  regular_opposite := by decide +kernel
  prev_of_not_binding := by decide +kernel
  prev_of_binding := by decide +kernel
  exists_thick := by decide +kernel
  thickness := Quot.lift (fun t => thetaLabel a b (thetaProductSheet t)) fun t t' h =>
    congrArg (thetaLabel a b) ((by decide +kernel : ∀ t t', RegularAdj thetaProductVertex t t' →
      thetaProductSheet t = thetaProductSheet t') t t' h)
  thickness_pos := by
    rintro ⟨t⟩
    fin_cases t <;> simp [thetaLabel, thetaProductSheet, ha, hb]
  flow s h := by
    have key : ∀ s, IsThick thetaProductVertex thetaProductNext s →
        thetaProductSheet s.1 = 2 ∧
          (thetaProductSheet (thetaProductNext s).1 = 0 ∧
              thetaProductSheet (thetaProductNext (thetaProductNext s)).1 = 1 ∨
            thetaProductSheet (thetaProductNext s).1 = 1 ∧
              thetaProductSheet (thetaProductNext (thetaProductNext s)).1 = 0) := by
      decide +kernel
    obtain ⟨h0, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := key s h
    · simp [facetOf, thetaLabel, h0, h1, h2]
    · simp [facetOf, thetaLabel, h0, h1, h2, Nat.add_comm]
  link v _ := by
    obtain ⟨a, h1, h2, h3, h4, h5⟩ := thetaProduct_links v
    exact Or.inr (isBoundaryLink_of_check _ 6 a h1 h2 h3 h4 h5)
  compatible v _ := isCompatibleAt_of_certificate _ _ thetaProductSucc thetaProductRegion 11
    thetaProductRegion_turns thetaProductSucc_turns thetaProductRegion_orbit v
    (thetaProduct_euler v)

end GlFoam.Witness
