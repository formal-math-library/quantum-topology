/-
The change of a function on lattice cubes across a square as a coboundary of the dual lattice.
-/
import Canon.Lemmas.FloerLinks.Detection.LabelChains.Coboundary
import Canon.Lemmas.Links2.Proofs.Cubical.Unate
import Canon.Published2.CubicalLattice

/-!
# Functions on cubes and cochains of the dual lattice

The vertices of the dual lattice are the centres of the cubes of the lattice `ℤ³`, and its edges
cross the squares.  So a function on the cubes is a cochain of degree zero on the dual lattice.  The
proofs take its change across an oriented square; this is the value of the official coboundary at
the official dual cell of the square.

## Main results

* `Published2.Links.CubicalLattice.coboundary_eq`: the change across a square is the official
  coboundary at the dual edge.
-/

open Grid.Cubical

namespace Published2.Links.CubicalLattice

/-- The coordinates of a vertex, as a point of `ℤ³`. -/
def coordinates (v : Vertex) : Fin 3 → ℤ := ![v.x, v.y, v.z]

/-- A square of the proofs as a cube of the official lattice: it extends in all directions but the
one of its normal. -/
def squareCube (s : Square) : (Fin 3 → ℤ) × Finset (Fin 3) :=
  (coordinates s.base, {Unate.axis s.plane}ᶜ)

/-- The official dual cell of a square is the dual edge that starts at the cube below the square,
with the sign of the orientation. -/
private theorem dual_squareCube (s : Square) :
    Published2.CubicalLattice.dual ℤ (Finsupp.single (squareCube s) 1) =
      Finsupp.single (coordinates (s.cubeOn false), {Unate.axis s.plane}) s.plane.orientation := by
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  rw [Published2.CubicalLattice.dual, Finsupp.linearCombination_single, one_smul, squareCube,
    compl_compl]
  congr 2
  · funext i
    cases p <;> fin_cases i <;> simp [Unate.axis, coordinates, Square.cubeOn, Plane.normal]
  · change (-1 : ℤ) ^ ((({Unate.axis p} : Finset (Fin 3))ᶜ ×ˢ {Unate.axis p}).filter
      fun x => x.2 < x.1).card = p.orientation
    cases p <;> decide

/-- **The change across a square is a coboundary.** Let `φ` be a function on the cubes and `f` a
cochain of the dual lattice that has the same values at its vertices. Then the change of `φ` across
an oriented square is the value of the official coboundary of `f` at the dual cell of the square. -/
theorem coboundary_eq (φ : Vertex → ℤ) (f : (Fin 3 → ℤ) × Finset (Fin 3) → ℤ)
    (h : ∀ c, f (coordinates c, ∅) = φ c) (s : Square) :
    FloerLinks.Detection.coboundary φ s =
      Finsupp.linearCombination ℤ (Published2.CubicalLattice.coboundary f)
        (Published2.CubicalLattice.dual ℤ (Finsupp.single (squareCube s) 1)) := by
  rw [dual_squareCube, Finsupp.linearCombination_single, Published2.CubicalLattice.coboundary,
    Finset.sum_singleton, FloerLinks.Detection.coboundary, ← h, ← h, smul_eq_mul]
  have e : coordinates (s.cubeOn true) =
      coordinates (s.cubeOn false) + Pi.single (Unate.axis s.plane) 1 := by
    obtain ⟨⟨x, y, z⟩, p⟩ := s
    funext i
    cases p <;> fin_cases i <;> simp [Unate.axis, coordinates, Square.cubeOn, Plane.normal]
  simp [e, Finset.filter_singleton]

end Published2.Links.CubicalLattice
