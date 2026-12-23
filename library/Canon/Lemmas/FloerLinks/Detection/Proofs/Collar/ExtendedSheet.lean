/-
Sheets extended over the collar of a rounding.
-/
import Canon.Lemmas.FloerLinks.Detection.Collar.Boundary
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Position

/-!
# Extended sheets

A sheet of a modelled piece is extended when its map continues from the rounding over the open
region, transversal at its zeros to every level of the smoothed indicator down from fifteen
sixteenths, and over the closure of each sector smoothly, transversal at its zeros to the faces and,
near the boundary, with the field against the directions in the kernel of its differential.

## Main definitions

* `FloerLinks.Lattice.spaceField`, `FloerLinks.Lattice.IsExtendedSheet`
-/

noncomputable section

open Set Metric Topology Canon.Sutured Grid.Cubical
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable (N : ℕ)

/-- The mixed field of a sector, in space. -/
def spaceField (sheets : Set Square) (v : Vertex) (o : Octant) (y : Space) : Space :=
  let W := mixedField sheets (sectorCubes sheets v o) (latticeCoords N y)
  (N : ℝ)⁻¹ • !₂[W.2.1, W.1, W.2.2]

/-- The sheet of `φ` on the modelled piece is extended over the collar of the rounding by `g`. -/
structure IsExtendedSheet (κ : ℝ) (L : Layout) (c₀ : Vertex) (P : Piece SphereThree)
    (φ : SphereThree → ℂ) (e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) (g : Space → ℂ) : Prop where
  /-- The piece is modelled. -/
  model : IsModel N κ L c₀ P e
  /-- The map on the rounding is that of the sheet. -/
  eq_sheet : ∀ x ∈ P.side, ∀ y, Canon.toSphereThree y = e x → g y = φ x
  /-- The map is smooth on the open region. -/
  contDiffOn : ContDiffOn ℝ ∞ g (openRegion N L.sheets c₀)
  /-- It takes values on the circle. -/
  norm_eq_one : ∀ y ∈ openRegion N L.sheets c₀, ‖g y‖ = 1
  /-- The zero set is regular. -/
  regular : ∀ y ∈ openRegion N L.sheets c₀, g y = 1 →
    fderiv ℝ (fun z => (g z).im) y ≠ 0
  /-- Far out the values keep away from one. -/
  bounded : ∃ r γ : ℝ, 0 < γ ∧ ∀ y ∈ openRegion N L.sheets c₀, r < ‖y‖ → γ ≤ ‖g y - 1‖
  /-- In the collar the zero set is transversal to the levels of the rounding. -/
  transverse : ∀ y ∈ openRegion N L.sheets c₀, g y = 1 →
    sectorValue N κ L.sheets (vertexNear N y) (octantOf N y) y ≤ 15 / 16 →
    Function.Surjective (fderiv ℝ
      (fun z => (sectorValue N κ L.sheets (vertexNear N y) (octantOf N y) z, (g z).im)) y)
  /-- On the closure of every sector it extends smoothly, transversal to the faces, and near the
  boundary it is invariant along the field. -/
  sector : ∀ v o, SameRegion L.sheets c₀ (octantCube v o) → ∃ G : Space → ℂ,
    ContDiff ℝ ∞ G ∧ EqOn G g (sectorBox N L.sheets v o ∩ openRegion N L.sheets c₀) ∧
      (∀ y ∈ sectorBox N L.sheets v o, ‖G y‖ = 1) ∧
      (∀ o' p, SameSector L.sheets v o o' → IsExposed L.sheets v o' p →
        ∀ y ∈ faceBox N v o' p, G y = 1 →
          ∃ w : Space, w (axisIndex p) = 0 ∧ fderiv ℝ (fun z => (G z).im) y w ≠ 0) ∧
      ∀ y ∈ sectorBox N L.sheets v o, y ∉ openRegion N L.sheets c₀ →
        ∀ᶠ z in 𝓝 y, z ∈ sectorBox N L.sheets v o →
          fderiv ℝ G z (spaceField N L.sheets v o z) = 0

end FloerLinks.Lattice

end
