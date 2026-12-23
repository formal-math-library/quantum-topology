/-
Lemmas only: interfaces on which a smooth function can be sampled as layered signs.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Position
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.Coordinates
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.LayeredSigns

/-!
# Interfaces cut by a function

A two-sided set of cubes is cut by a smooth function when on each boundary square the function
grows or falls along an axis in the square at each of its zeros, on each edge along the edge, and
has no zero at a vertex.  Sampled on a fine subdivision at the centres of the squares it gives
layered signs, and the zeros on the interface become the lattice curve between the signs.

## Main definitions

* `FloerLinks.Lattice.fineCubes`, `FloerLinks.Lattice.sampledSign`
* `FloerLinks.Lattice.IsSignedInterface`
-/

noncomputable section

open Grid.Cubical
open FloerLinks.Detection (outerFaces)
open FloerLinks.Sampling (point)
open scoped ContDiff

namespace FloerLinks.Lattice

/-- The cubes into which the cubes of a set are subdivided. -/
def fineCubes (M : ℕ) (P : Finset Vertex) : Finset Vertex :=
  P.biUnion fun c => (Finset.range M ×ˢ (Finset.range M ×ˢ Finset.range M)).image fun t =>
    ⟨M * c.x + t.1, M * c.y + t.2.1, M * c.z + t.2.2⟩

/-- The centre of a square, half way between the centres of its two cubes. -/
def squareCentre (s : Square) : ℝ × ℝ × ℝ :=
  (1 / 2 : ℝ) • (point 1 (s.cubeOn true) + point 1 (s.cubeOn false))

/-- The sign of a function at the centre of a square of mesh `1 / N`. -/
def sampledSign (N : ℕ) (g : Space → ℝ) (s : Square) : Bool :=
  decide (0 < g (latticeSpace N (squareCentre s)))

/-- The smooth function cuts the interface of mesh `1 / N` transversely along every stratum. -/
structure IsSignedInterface (N : ℕ) (P : Finset Vertex) (g : Space → ℝ) : Prop where
  /-- The mesh. -/
  pos : 0 < N
  /-- The interface is two-sided. -/
  twoSided : IsTwoSided P
  /-- The function is smooth. -/
  contDiff : ContDiff ℝ ∞ g
  /-- No zero at a vertex. -/
  vertex : ∀ v o p, IsExposed (↑(outerFaces P) : Set Square) v o p → g (vertexPoint N v) ≠ 0
  /-- At a zero on an edge the function changes along the edge. -/
  edge : ∀ v o p r, IsExposed (↑(outerFaces P) : Set Square) v o p → r ≠ p →
    ∀ y ∈ faceBox N v o p, (∀ q, q ≠ r → y (axisIndex q) * N = normalCoord q v) → g y = 0 →
      fderiv ℝ g y (EuclideanSpace.single (axisIndex r) 1) ≠ 0
  /-- At a zero on a square the function changes along an axis in the square. -/
  face : ∀ v o p, IsExposed (↑(outerFaces P) : Set Square) v o p →
    ∀ y ∈ faceBox N v o p, g y = 0 →
      ∃ r, r ≠ p ∧ fderiv ℝ g y (EuclideanSpace.single (axisIndex r) 1) ≠ 0

end FloerLinks.Lattice

end
