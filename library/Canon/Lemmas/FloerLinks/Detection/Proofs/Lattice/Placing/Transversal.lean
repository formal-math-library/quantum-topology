/-
Lemmas only: sheets transversal to the lines of the lattice.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Position

/-!
# Sheets transversal to the lines of the lattice

Between an extended sheet and a placed one: the map misses one at the vertices on the boundary and
crosses the lines on it transversally.  Where faces of both signs meet it is straight.

## Main definitions

* `FloerLinks.Lattice.IsStraightAtMixed`: straight at the crossings next to both signs.
* `FloerLinks.Lattice.IsTransversalSheet`: a placed sheet, but for its straightness.
-/

noncomputable section

open Set Filter Topology Grid.Cubical Canon.Sutured
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable (N : ℕ)

/-- Where a negative and a positive face of a sector meet, every extension to its closure of the
map takes the value one only inside an interval of a line, near which it is a function of the
coordinate along the line. -/
def IsStraightAtMixed (L : Layout) (c₀ : Vertex) (g : Space → ℂ) : Prop :=
  ∀ v o (G : Space → ℂ), SameRegion L.sheets c₀ (octantCube v o) → Continuous G →
    EqOn G g (sectorBox N L.sheets v o ∩ openRegion N L.sheets c₀) →
    ∀ a p b q, SameSector L.sheets v o a → IsExposed L.sheets v a p →
      IsNegFace L.sheets L.neg v a p → SameSector L.sheets v o b → IsExposed L.sheets v b q →
      ¬IsNegFace L.sheets L.neg v b q → ∀ y ∈ faceBox N v a p ∩ faceBox N v b q, G y = 1 →
        ∃ r, (∀ n : ℤ, y (axisIndex r) * N ≠ n) ∧ ∀ᶠ z in 𝓝 y, z ∈ sectorBox N L.sheets v o →
          G z = G (y + (z (axisIndex r) - y (axisIndex r)) •
            EuclideanSpace.single (axisIndex r) (1 : ℝ))

/-- The sheet of `φ` on the modelled piece is extended by `g` over the boundary of the region,
away from its vertices and transversal to its lines, and straight where both signs meet. -/
structure IsTransversalSheet (κ : ℝ) (L : Layout) (c₀ : Vertex) (P : Piece SphereThree)
    (φ : SphereThree → ℂ) (e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) (g : Space → ℂ) : Prop where
  /-- The piece is modelled. -/
  model : IsModel N κ L c₀ P e
  /-- The map is smooth on the open region. -/
  contDiffOn : ContDiffOn ℝ ∞ g (openRegion N L.sheets c₀)
  /-- It takes values on the circle. -/
  norm_eq_one : ∀ y ∈ openRegion N L.sheets c₀, ‖g y‖ = 1
  /-- The zero set is regular. -/
  regular : ∀ y ∈ openRegion N L.sheets c₀, g y = 1 → fderiv ℝ (fun z => (g z).im) y ≠ 0
  /-- Far out the values keep away from one. -/
  bounded : ∃ r γ : ℝ, 0 < γ ∧ ∀ y ∈ openRegion N L.sheets c₀, r < ‖y‖ → γ ≤ ‖g y - 1‖
  /-- On every small rounding the map is a sheet on a path of sheets from that of the piece, with
  no value `-1` if that has none. -/
  small : ∃ ν : ℝ, 0 < ν ∧ ∀ κ' ∈ Ioc 0 ν,
    ∃ (e' : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) (Φ : ℝ → SphereThree → ℂ),
      IsModel N κ' L c₀ P e' ∧ P.IsSheetPath Φ ∧ Φ 0 = φ ∧
        ((∀ x ∈ P.side, φ x ≠ -1) → ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ P.side, Φ u x ≠ -1) ∧
        ∀ x ∈ P.side, ∀ y, Canon.toSphereThree y = e' x → g y = Φ 1 x
  /-- On the closure of every sector it extends smoothly, transversal to faces and lines. -/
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
            fderiv ℝ (fun z => (G z).im) y (EuclideanSpace.single (axisIndex r) 1) ≠ 0
  /-- It is straight where faces of both signs meet. -/
  straight : IsStraightAtMixed N L c₀ g

end FloerLinks.Lattice

end
