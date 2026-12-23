/-
Lemmas only: properties of points of the faces that spread as tongues pass.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Weights
import Canon.Lemmas.Grid.CubicalTiles.RegionExactness
import Canon.Lemmas.FloerLinks.Detection.Lattice.Sampled
import Mathlib.Analysis.Complex.Basic

/-!
# Spreading over the faces of a region

Let a map to the circle be given on the closed cubes of a region.  A property of the points of
the faces spreads if it is locally constant off the zeros of the map, crosses the zeros from the
side from which the sheet is pushed, holds next to edges where the signs of two faces differ and
goes over edges where they agree.  The squares entered in a fine sampling are of this kind, and a
reaching rim makes such a property hold everywhere.

## Main definitions

* `FloerLinks.Lattice.Layout.IsFaceOf`
* `FloerLinks.Lattice.Layout.SpreadsOverFaces`
-/

open Grid.Cubical Filter Topology

namespace FloerLinks.Lattice

/-- A closed square consists of the points of both of its cubes. -/
theorem mem_carrier_iff {s : Square} {y : ℝ × ℝ × ℝ} :
    y ∈ s.carrier ↔ y ∈ closedCube (s.cubeOn true) ∧ y ∈ closedCube (s.cubeOn false) := by
  obtain ⟨⟨x₀, y₀, z₀⟩, P⟩ := s
  obtain ⟨a, b, c⟩ := y
  constructor
  · intro h
    cases P <;> refine ⟨fun q => ?_, fun q => ?_⟩ <;> cases q <;>
      simp [Square.carrier, Square.top, Square.cubeOn, Plane.normal, pointCoord, normalCoord,
        Prod.le_def] at h ⊢ <;>
      constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    have a₁ := h₁ .yz
    have a₂ := h₁ .xz
    have a₃ := h₁ .xy
    have b₁ := h₂ .yz
    have b₂ := h₂ .xz
    have b₃ := h₂ .xy
    cases P <;>
      simp [Square.carrier, Square.top, Square.cubeOn, Plane.normal, pointCoord, normalCoord,
        Prod.le_def] at a₁ a₂ a₃ b₁ b₂ b₃ ⊢ <;>
      and_intros <;> linarith

namespace Layout

variable (L : Layout) (c₀ : Vertex)

/-- The square is a face of the region on the given side. -/
def IsFaceOf (s : Square) (up : Bool) : Prop :=
  s ∈ L.sheets ∧ SameRegion L.sheets c₀ (s.cubeOn up)

/-- The sign of a face seen from a side: `-1` for a negative face. -/
def sideFactor (s : Square) (up : Bool) : ℝ := if L.neg s = up then -1 else 1

/-- The property spreads over the faces of the region, for the map `G` on each closed cube. -/
structure SpreadsOverFaces (G : Vertex → ℝ × ℝ × ℝ → ℂ) (Q : Square → Bool → Set (ℝ × ℝ × ℝ)) :
    Prop where
  /-- Off the zeros it is locally constant. -/
  off : ∀ s up, L.IsFaceOf c₀ s up → ∀ y ∈ s.carrier, G (s.cubeOn up) y ≠ 1 →
    ∀ᶠ z in 𝓝[s.carrier] y, (z ∈ Q s up ↔ y ∈ Q s up)
  /-- It crosses the zeros from the side from which the sheet is pushed. -/
  rim : ∀ s up, L.IsFaceOf c₀ s up → ∀ y ∈ s.carrier, G (s.cubeOn up) y = 1 →
    (∃ᶠ z in 𝓝[s.carrier] y,
      L.sideFactor s up * (G (s.cubeOn up) z).im < 0 ∧ z ∈ Q s up) →
        ∀ᶠ z in 𝓝[s.carrier] y, z ∈ Q s up
  /-- It holds next to an edge at which two faces run alike. -/
  suture : ∀ (s t : L.squares) us ut (u v : Vertex), L.IsFaceOf c₀ s us → L.IsFaceOf c₀ t ut →
    s ≠ t → L.edgeValue s u v ≠ 0 → L.edgeValue t u v = L.edgeValue s u v →
      ∀ y ∈ (s : Square).carrier ∩ (t : Square).carrier,
        ∀ᶠ z in 𝓝[(s : Square).carrier] y, z ∈ Q s us
  /-- It goes over an edge at which two faces are opposite. -/
  glue : ∀ (s t : L.squares) us ut (u v : Vertex), L.IsFaceOf c₀ s us → L.IsFaceOf c₀ t ut →
    L.edgeValue s u v ≠ 0 → L.edgeValue t u v = -L.edgeValue s u v →
      ∀ y ∈ (s : Square).carrier ∩ (t : Square).carrier,
        (∀ᶠ z in 𝓝[(s : Square).carrier] y, z ∈ Q s us) →
          ∀ᶠ z in 𝓝[(t : Square).carrier] y, z ∈ Q t ut

end Layout

end FloerLinks.Lattice
