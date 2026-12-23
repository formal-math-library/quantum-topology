/-
Sheets placed over the lattice boundary of a region.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Model
import Canon.Lemmas.Grid.CubicalKnot.Fold
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.SheetPath

/-!
# Placed sheets

A sheet of a modelled piece is placed when its map, carried to the rounding, extends over the open
region and over the closure of each sector so that its zero set misses the vertices, is
transversal to the faces and is a function of the coordinate along the edge near each crossing
with an edge of the boundary, and when on every small rounding it is on a path of sheets from that
of the piece.  Sampling at a fine mesh and the comparison of the new roundings with the rounded
cuts start from this.

## Main definitions

* `FloerLinks.Lattice.openRegion`
* `FloerLinks.Lattice.IsPlacedSheet`
-/

noncomputable section

open Set Metric Topology Canon.Sutured Grid.Cubical
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable (N : ℕ)

/-- The position of a vertex in space. -/
def vertexPoint (v : Vertex) : Space := (N : ℝ)⁻¹ • Grid.Cubical.latticePoint v

/-- A coordinate of a vertex in space. -/
theorem vertexPoint_apply_axisIndex (v : Vertex) (q : Plane) :
    vertexPoint N v (axisIndex q) = normalCoord q v / N := by
  cases q <;>
    simp [vertexPoint, Grid.Cubical.latticePoint, axisIndex, normalCoord, div_eq_inv_mul]

/-- The closed cube of an octant at a vertex. -/
def octantBox (v : Vertex) (o : Octant) : Set Space :=
  {y | ∀ p, let t : ℝ := y (axisIndex p) * N - normalCoord p v
    if o.side p then t ∈ Icc 0 1 else t ∈ Icc (-1) 0}

/-- The closed face of an octant at a vertex. -/
def faceBox (v : Vertex) (o : Octant) (p : Plane) : Set Space :=
  {y ∈ octantBox N v o | y (axisIndex p) * N = normalCoord p v}

/-- The open region of a cube: the points all whose closed cubes lie in it and in one sector. -/
def openRegion (sheets : Set Square) (c₀ : Vertex) : Set Space :=
  {y | ∀ v o, y ∈ octantBox N v o → SameRegion sheets c₀ (octantCube v o) ∧
    ∀ o', y ∈ octantBox N v o' → SameSector sheets v o o'}

/-- The closure of a sector at a vertex. -/
def sectorBox (sheets : Set Square) (v : Vertex) (o : Octant) : Set Space :=
  ⋃ o' ∈ {o' | SameSector sheets v o o'}, octantBox N v o'

/-- The sheet of `φ` on the modelled piece is placed over the boundary of the region by `g`. -/
structure IsPlacedSheet (κ : ℝ) (L : Layout) (c₀ : Vertex) (P : Piece SphereThree)
    (φ : SphereThree → ℂ) (e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) (g : Space → ℂ) : Prop where
  /-- The piece is modelled. -/
  model : IsModel N κ L c₀ P e
  /-- The map is smooth on the open region. -/
  contDiffOn : ContDiffOn ℝ ∞ g (openRegion N L.sheets c₀)
  /-- It takes values on the circle. -/
  norm_eq_one : ∀ y ∈ openRegion N L.sheets c₀, ‖g y‖ = 1
  /-- The zero set is regular. -/
  regular : ∀ y ∈ openRegion N L.sheets c₀, g y = 1 →
    fderiv ℝ (fun z => (g z).im) y ≠ 0
  /-- Far out the values keep away from one. -/
  bounded : ∃ r γ : ℝ, 0 < γ ∧ ∀ y ∈ openRegion N L.sheets c₀, r < ‖y‖ → γ ≤ ‖g y - 1‖
  /-- On every small rounding the map is a sheet on a path of sheets from that of the piece, with no
  value `-1` if that has none. -/
  small : ∃ ν : ℝ, 0 < ν ∧ ∀ κ' ∈ Ioc 0 ν,
    ∃ (e' : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) (Φ : ℝ → SphereThree → ℂ),
      IsModel N κ' L c₀ P e' ∧ P.IsSheetPath Φ ∧ Φ 0 = φ ∧
        ((∀ x ∈ P.side, φ x ≠ -1) → ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ P.side, Φ u x ≠ -1) ∧
        ∀ x ∈ P.side, ∀ y, Canon.toSphereThree y = e' x → g y = Φ 1 x
  /-- On the closure of every sector it extends smoothly and is placed. -/
  sector : ∀ v o, SameRegion L.sheets c₀ (octantCube v o) → ∃ G : Space → ℂ,
    ContDiff ℝ ∞ G ∧ EqOn G g (sectorBox N L.sheets v o ∩ openRegion N L.sheets c₀) ∧
      (∀ y ∈ sectorBox N L.sheets v o, ‖G y‖ = 1) ∧
      ((∃ o' p, SameSector L.sheets v o o' ∧ IsExposed L.sheets v o' p) →
        G (vertexPoint N v) ≠ 1) ∧
      (∀ o' p, SameSector L.sheets v o o' → IsExposed L.sheets v o' p →
        ∀ y ∈ faceBox N v o' p, G y = 1 →
          ∃ w : Space, w (axisIndex p) = 0 ∧ fderiv ℝ (fun z => (G z).im) y w ≠ 0) ∧
      ∀ o' p r, SameSector L.sheets v o o' → IsExposed L.sheets v o' p → r ≠ p →
        ∀ y ∈ faceBox N v o' p, (∀ q, q ≠ r → y (axisIndex q) * N = normalCoord q v) →
          G y = 1 →
            fderiv ℝ (fun z => (G z).im) y (EuclideanSpace.single (axisIndex r) 1) ≠ 0 ∧
              ∃ U ∈ 𝓝 y, ∀ z ∈ U,
                G z = G (y + (z (axisIndex r) - y (axisIndex r)) •
                  EuclideanSpace.single (axisIndex r) (1 : ℝ))

end FloerLinks.Lattice

end
