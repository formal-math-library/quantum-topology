/-
Two example foams: the sphere and the theta foam.
-/
import Canon.LinkPoly.FoamEvaluation.Foam
import Canon.Lemmas.LinkPoly.FoamEvaluation.FiniteCheck
import Mathlib.Tactic.FinCases

/-!
# The sphere and the theta foam

* `GlFoam.Witness.sphere`: the boundary of a tetrahedron, one facet of thickness `a`.
* `GlFoam.Witness.theta`: three discs along a circle, the thin ones of thicknesses `a` and `b`.

They serve as examples of closed foams in computations of the evaluation.
-/

namespace GlFoam.Witness

open Triangulation FiniteCheck

variable {T m : ℕ} (vertex : Fin T → Fin 3 → Fin m)

/-- The decidable form of the link model at the vertex `v` of a foam without boundary. -/
def InteriorCheck (n : ℕ) (v : Fin m) : Prop :=
  ∃ a, reach (linkGraph vertex v).Adj n a = Finset.univ ∧
    (∀ w, (Finset.univ.filter fun x => (linkGraph vertex v).Adj w x).card = 2 ∨
      (Finset.univ.filter fun x => (linkGraph vertex v).Adj w x).card = 3) ∧
    (∀ x y, (linkGraph vertex v).Adj x y →
      y ∈ reach (without (linkGraph vertex v) x y).Adj n x) ∧
    ((branchFinset (linkGraph vertex v)).card = 0 ∨
      (branchFinset (linkGraph vertex v)).card = 2 ∨
      (branchFinset (linkGraph vertex v)).card = 4) ∧
    ∀ u ∈ branchFinset (linkGraph vertex v), ∀ w ∈ branchFinset (linkGraph vertex v), u ≠ w →
      w ∈ reach (avoiding (linkGraph vertex v) u w).Adj n u

set_option synthInstance.maxSize 1000 in
set_option synthInstance.maxHeartbeats 200000 in
instance (n : ℕ) (v : Fin m) : Decidable (InteriorCheck vertex n v) := by
  unfold InteriorCheck; infer_instance

/-- The check gives the link model. -/
theorem interiorLink_of_check {n : ℕ} {v : Fin m} (h : InteriorCheck vertex n v) :
    IsInteriorLink (linkGraph vertex v) := by
  obtain ⟨a, h1, h2, h3, h4, h5⟩ := h
  exact isInteriorLink_of_check _ n a h1 h2 h3 h4 h5

/-- The place of a dart in the list of all darts. -/
def dartIndex {T : ℕ} (d : (Fin T × Fin 3) × Bool) : ℕ :=
  6 * d.1.1 + 2 * d.1.2 + (if d.2 then 1 else 0)

/-- The dart at a place in the list of all darts. -/
def dartOfIndex {T : ℕ} (n : ℕ) : (Fin (T + 1) × Fin 3) × Bool :=
  ((Fin.ofNat (T + 1) (n / 6), Fin.ofNat 3 (n / 2 % 3)), decide (n % 2 = 1))

/-- The vertices of the tetrahedron's boundary, oriented as a sphere. -/
def sphereVertex : Fin 4 → Fin 3 → Fin 4 :=
  ![![0, 2, 1], ![0, 1, 3], ![1, 2, 3], ![0, 3, 2]]

/-- The successor of a dart around its end in the sphere foam. -/
def sphereSucc (d : (Fin 4 × Fin 3) × Bool) : (Fin 4 × Fin 3) × Bool :=
  dartOfIndex (([12, 7, 6, 23, 22, 13, 16, 19, 18, 5, 4, 17, 20, 9, 8, 3, 2, 21, 14, 1, 0, 11, 10, 15] : List ℕ).getD (dartIndex d) 0)

/-- The first dart of the region of a dart in the sphere foam. -/
def sphereRegion (d : (Fin 4 × Fin 3) × Bool) : ℕ :=
  ([0, 1, 2, 3, 4, 5, 2, 1, 8, 5, 4, 11, 0, 5, 8, 3, 2, 11, 8, 1, 0, 11, 4, 3] : List ℕ).getD (dartIndex d) 0

/-- The regions are respected by the turns. -/
theorem sphereRegion_turns : ∀ a b, dartPoint sphereVertex a = dartPoint sphereVertex b →
    TurnsTo sphereVertex id (otherCorner a) b → sphereRegion a = sphereRegion b := by
  decide +kernel

/-- The successor is a turn. -/
theorem sphereSucc_turns : ∀ a, dartPoint sphereVertex (sphereSucc a) = dartPoint sphereVertex a ∧
    TurnsTo sphereVertex id (otherCorner a) (sphereSucc a) := by
  decide +kernel

/-- Each region is one orbit of the successor. -/
theorem sphereRegion_orbit : ∀ a b, dartPoint sphereVertex a = dartPoint sphereVertex b →
    sphereRegion a = sphereRegion b → ∃ j : Fin 4, sphereSucc^[j] a = b := by
  decide +kernel

/-- Euler's formula at every vertex of the sphere foam. -/
theorem sphere_euler : ∀ v, ((Finset.univ.filter fun d => dartPoint sphereVertex d = v).image
      sphereRegion).card + (Finset.univ.filter fun w => w ∈ neighbours sphereVertex v).card =
    (Finset.univ.filter fun t => ∃ k, sphereVertex t k = v).card + 2 := by
  decide +kernel

/-- The links of the sphere foam. -/
theorem sphere_links : ∀ v, InteriorCheck sphereVertex 4 v := by
  decide +kernel

/-- The boundary of a tetrahedron as a foam with one facet of thickness `a`. -/
def sphere (a : ℕ) (ha : 0 < a) : Foam (Fin 4) where
  numTriangles := 4
  vertex := sphereVertex
  prev := id
  vertex_injective := by decide
  triangle_injective := by decide
  sides_le := by decide
  regular_opposite := by decide
  prev_of_not_binding _ _ := rfl
  prev_of_binding s h := absurd h (by revert s; decide)
  exists_thick s h := absurd h (by revert s; decide)
  thickness _ := a
  thickness_pos _ := ha
  flow s h := absurd h.1 (by revert s; decide)
  link v _ := Or.inl (interiorLink_of_check _ (sphere_links v))
  compatible v _ := isCompatibleAt_of_certificate _ _ sphereSucc sphereRegion 4
    sphereRegion_turns sphereSucc_turns sphereRegion_orbit v (sphere_euler v)

/-- The vertices of the theta foam: the circle is `0`, `1`, `2`; the apices of the two thin discs
are `3` and `4`, that of the thick one is `5`. -/
def thetaVertex : Fin 9 → Fin 3 → Fin 6 :=
  ![![0, 1, 3], ![1, 2, 3], ![2, 0, 3], ![0, 1, 4], ![1, 2, 4], ![2, 0, 4],
    ![1, 0, 5], ![2, 1, 5], ![0, 2, 5]]

/-- The cyclic order at the circle: thick, first thin, second thin. -/
def thetaNext (s : Fin 9 × Fin 3) : Fin 9 × Fin 3 :=
  if s.2 = 0 then (s.1 + 3, 0) else s

/-- The thicknesses of the three discs. -/
def thetaLabel (a b : ℕ) : Fin 3 → ℕ := ![a, b, a + b]

/-- The disc of a triangle of the theta foam. -/
def thetaSheet : Fin 9 → Fin 3 := ![0, 0, 0, 1, 1, 1, 2, 2, 2]

/-- The successor of a dart around its end in the theta foam. -/
def thetaSucc (d : (Fin 9 × Fin 3) × Bool) : (Fin 9 × Fin 3) × Bool :=
  dartOfIndex (([10, 15, 14, 37, 19, 11, 16, 3, 2, 43, 25, 17, 4, 9, 8, 49, 31, 5, 28, 33, 32, 0, 36, 29,
    34, 21, 20, 6, 42, 35, 22, 27, 26, 12, 48, 23, 52, 45, 44, 1, 18, 53, 40, 51, 50, 7, 24,
    41, 46, 39, 38, 13, 30, 47] : List ℕ).getD (dartIndex d) 0)

/-- The first dart of the region of a dart in the theta foam. -/
def thetaRegion (d : (Fin 9 × Fin 3) × Bool) : ℕ :=
  ([0, 1, 2, 3, 4, 5, 6, 3, 2, 9, 0, 5, 4, 9, 2, 1, 6, 5, 18, 4, 20, 0, 22, 23, 24, 0, 20, 6,
    18, 23, 22, 6, 20, 4, 24, 23, 22, 3, 38, 1, 18, 41, 18, 9, 38, 3, 24, 41, 24, 1, 38, 9, 22,
    41] : List ℕ).getD (dartIndex d) 0

/-- The regions are respected by the turns. -/
theorem thetaRegion_turns : ∀ a b, dartPoint thetaVertex a = dartPoint thetaVertex b →
    TurnsTo thetaVertex thetaNext (otherCorner a) b → thetaRegion a = thetaRegion b := by
  decide +kernel

/-- The successor is a turn. -/
theorem thetaSucc_turns : ∀ a, dartPoint thetaVertex (thetaSucc a) = dartPoint thetaVertex a ∧
    TurnsTo thetaVertex thetaNext (otherCorner a) (thetaSucc a) := by
  decide +kernel

/-- Each region is one orbit of the successor. -/
theorem thetaRegion_orbit : ∀ a b, dartPoint thetaVertex a = dartPoint thetaVertex b →
    thetaRegion a = thetaRegion b → ∃ j : Fin 8, thetaSucc^[j] a = b := by
  decide +kernel

/-- Euler's formula at every vertex of the theta foam. -/
theorem theta_euler : ∀ v, ((Finset.univ.filter fun d => dartPoint thetaVertex d = v).image
      thetaRegion).card + (Finset.univ.filter fun w => w ∈ neighbours thetaVertex v).card =
    (Finset.univ.filter fun t => ∃ k, thetaVertex t k = v).card + 2 := by
  decide +kernel

/-- The links of the theta foam. -/
theorem theta_links : ∀ v, InteriorCheck thetaVertex 8 v := by
  decide +kernel

/-- Three discs along a circle. -/
def theta (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : Foam (Fin 6) where
  numTriangles := 9
  vertex := thetaVertex
  prev := thetaNext
  vertex_injective := by decide
  triangle_injective := by decide +kernel
  sides_le := by decide +kernel
  regular_opposite := by decide +kernel
  prev_of_not_binding := by decide +kernel
  prev_of_binding := by decide +kernel
  exists_thick := by decide +kernel
  thickness := Quot.lift (fun t => thetaLabel a b (thetaSheet t)) fun t t' h =>
    congrArg (thetaLabel a b) ((by decide +kernel :
      ∀ t t', RegularAdj thetaVertex t t' → thetaSheet t = thetaSheet t') t t' h)
  thickness_pos := by
    rintro ⟨t⟩
    fin_cases t <;> simp [thetaLabel, thetaSheet, ha, hb]
  flow s h := by
    have key : ∀ s, IsThick thetaVertex thetaNext s →
        thetaSheet s.1 = 2 ∧ thetaSheet (thetaNext s).1 = 0 ∧
          thetaSheet (thetaNext (thetaNext s)).1 = 1 := by decide +kernel
    obtain ⟨h0, h1, h2⟩ := key s h
    simp [facetOf, thetaLabel, h0, h1, h2]
  link v _ := Or.inl (interiorLink_of_check _ (theta_links v))
  compatible v _ := isCompatibleAt_of_certificate _ _ thetaSucc thetaRegion 8
    thetaRegion_turns thetaSucc_turns thetaRegion_orbit v (theta_euler v)

end GlFoam.Witness
