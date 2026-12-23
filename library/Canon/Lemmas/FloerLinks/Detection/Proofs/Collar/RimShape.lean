/-
Lemmas only: maps with their rim in the faces of one sign next to those of the other.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.SignShare
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Position

/-!
# Rims in the faces opposite to a sign

The rim of a parallel sheet of the sign `a` lies, seen on the closed faces of a region, in the faces
of the other sign within a small distance of those of sign `a`.  Next to the vertices where a
common edge goes straight on it is a graph over the edge, and from every point of the other faces
where the sign is not that of those faces a potential rises into the face of the point, near the
rim with the sign.
These are the facts about the closed sectors that a fine sampling of the sheet uses.

## Main definitions

* `FloerLinks.Lattice.IsSectorExtension`, `FloerLinks.Lattice.HasOppositeRim`
-/

noncomputable section

open Set Grid.Cubical
open scoped ContDiff

namespace FloerLinks.Lattice

variable (N : ℕ)

/-- The map `G` extends `g` smoothly from the open region to the closure of the sector. -/
def IsSectorExtension {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (L : Layout)
    (c₀ v : Vertex) (o : Octant) (g G : Space → V) : Prop :=
  ContDiff ℝ ∞ G ∧ EqOn G g (sectorBox N L.sheets v o ∩ openRegion N L.sheets c₀)

/-- On the closed faces of the region the zeros of `g` are in the faces of the sign `-a` within
`δ` of those of sign `a`, a graph over each common edge next to where it goes straight on, and
joined to them in each face. -/
structure HasOppositeRim (a δ : ℝ) (L : Layout) (c₀ : Vertex) (g : Space → ℂ) : Prop where
  /-- The map never takes the value minus one. -/
  ne_neg_one : ∀ y ∈ openRegion N L.sheets c₀, g y ≠ -1
  /-- Nor do its extensions. -/
  ne_neg_one_sector : ∀ v o₀, SameRegion L.sheets c₀ (octantCube v o₀) → ∀ G,
    IsSectorExtension N L c₀ v o₀ g G → ∀ y ∈ sectorBox N L.sheets v o₀, G y ≠ -1
  /-- On the closed faces of sign `a` the imaginary part has that sign. -/
  same : ∀ v o₀, SameRegion L.sheets c₀ (octantCube v o₀) → ∀ G,
    IsSectorExtension N L c₀ v o₀ g G → ∀ f ∈ sectorFaces L.sheets v o₀,
      faceUnit L.sheets L.neg v f.1 f.2 = a → ∀ y ∈ faceBox N v f.1 f.2,
        1 / 2 ≤ a * (G y).im
  /-- On the other faces, farther than `δ` from those, it has the other sign. -/
  opposite : ∀ v o₀, SameRegion L.sheets c₀ (octantCube v o₀) → ∀ G,
    IsSectorExtension N L c₀ v o₀ g G → ∀ f ∈ sectorFaces L.sheets v o₀,
      faceUnit L.sheets L.neg v f.1 f.2 = -a → ∀ y ∈ faceBox N v f.1 f.2,
        (∀ q, |y (axisIndex q) * N - normalCoord q v| ≤ 5 / 8) →
          (∀ h ∈ sectorFaces L.sheets v o₀, faceUnit L.sheets L.neg v h.1 h.2 = a →
            ∀ z ∈ faceBox N v h.1 h.2, ∃ q, δ < |y (axisIndex q) - z (axisIndex q)| * N) →
          a * (G y).im ≤ -(1 / 2)
  /-- Next to a vertex where the edge along `r` of a face of sign `a` goes straight on it falls
  along the step into the other face. -/
  graph : ∀ v o₀, SameRegion L.sheets c₀ (octantCube v o₀) → ∀ G,
    IsSectorExtension N L c₀ v o₀ g G → ∀ f ∈ sectorFaces L.sheets v o₀,
      faceUnit L.sheets L.neg v f.1 f.2 = -a → ∀ r s : Plane, r ≠ f.2 → s ≠ f.2 → r ≠ s →
        ¬(3 : ℤ) ∣ normalCoord r v →
        ∀ h ∈ sectorFaces L.sheets v o₀, faceUnit L.sheets L.neg v h.1 h.2 = a → h.2 ≠ r →
          h.1.side r = f.1.side r → (h.2 = s ∨ (h.2 = f.2 ∧ h.1.side s ≠ f.1.side s)) →
          ∀ y ∈ faceBox N v f.1 f.2,
            |y (axisIndex r) * N - normalCoord r v| ∈ Icc (1 / 8 : ℝ) (3 / 16) →
            |y (axisIndex s) * N - normalCoord s v| ≤ 1 / 4 → |(G y).im| ≤ 1 / 4 →
              a * fderiv ℝ (fun z => (G z).im) y
                (EuclideanSpace.single (axisIndex s) (sideSgn (f.1.side s))) < 0
  /-- From a point of another face where it is above the sign of that face a potential rises along
  a direction into that face, and near the rim so does the sign `a` times it. -/
  ascent : ∃ W : Space → ℝ, ∀ v o₀, SameRegion L.sheets c₀ (octantCube v o₀) → ∀ G,
    IsSectorExtension N L c₀ v o₀ g G → ∃ W₀, IsSectorExtension N L c₀ v o₀ W W₀ ∧
      ∀ f ∈ sectorFaces L.sheets v o₀, faceUnit L.sheets L.neg v f.1 f.2 = -a →
        ∀ y ∈ faceBox N v f.1 f.2,
          (∀ q, |y (axisIndex q) * N - normalCoord q v| ≤ 5 / 8) → -(1 / 2) ≤ a * (G y).im →
          (∀ h ∈ sectorFaces L.sheets v o₀, faceUnit L.sheets L.neg v h.1 h.2 = a →
            y ∉ faceBox N v h.1 h.2) →
          ∃ u : Space, u (axisIndex f.2) = 0 ∧
            (∀ q, q ≠ f.2 → y (axisIndex q) * N = normalCoord q v →
              0 ≤ sideSgn (f.1.side q) * u (axisIndex q)) ∧
            0 < fderiv ℝ W₀ y u ∧
            (|(G y).im| ≤ 1 / 2 → 0 < a * fderiv ℝ (fun z => (G z).im) y u)

end FloerLinks.Lattice

end
