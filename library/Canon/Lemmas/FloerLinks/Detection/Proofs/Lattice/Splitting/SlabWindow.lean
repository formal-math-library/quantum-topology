/-
What the window round the slab of a sampled sheet gives.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.CanSplit
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.RoundedSide

/-!
# The window round a slab

Round the slab of a fine sampling, where the map has positive real part and imaginary part at most
four times the width, the height of the slab is crossed inward off the middle, follows the height
of the rounding along the axes, keeps still outside twice the width, and at the sutures the map
is straight.

## Main definitions

* `FloerLinks.Lattice.slabWindow`, `FloerLinks.Lattice.IsSlabWindow`
* `FloerLinks.Lattice.SlabWindowsHold`
-/

noncomputable section

open Set Filter Topology Grid.Cubical Canon.Sutured
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

/-- The differential in space of a function on the sphere. -/
def spaceDeriv (F : SphereThree → ℝ) (y : Space) : Space →L[ℝ] ℝ :=
  fderiv ℝ (fun z => F (Canon.toSphereThree z)) y

/-- The points of a side where a map has positive real part and imaginary part at most four times
a width. -/
def slabWindow (g : Space → ℂ) (δ : ℝ) (H : SphereThree → ℝ) : Set Space :=
  {y | 0 ≤ H (Canon.toSphereThree y) ∧ 0 < (g y).re ∧ |(g y).im| ≤ 4 * δ}

/-- The facts about the height `u` of a slab in the window, for a height `H` and a sign `T` of the
piece and faces next to points with one sign `Pure`. -/
structure IsSlabWindow (g : Space → ℂ) (δ : ℝ) (H T u : SphereThree → ℝ)
    (Pure : Space → Bool → Prop) : Prop where
  /-- The slab lies in the side within twice the width. -/
  slab : ∀ y, 0 ≤ u (Canon.toSphereThree y) →
    0 ≤ H (Canon.toSphereThree y) ∧ 0 < (g y).re ∧ |(g y).im| ≤ 2 * δ ∧
      (0 < u (Canon.toSphereThree y) → 0 < H (Canon.toSphereThree y))
  /-- Beyond twice the width the height of the slab keeps still. -/
  still : ∀ y ∈ slabWindow g δ H, 2 * δ < |(g y).im| → spaceDeriv u y = 0
  /-- A vector keeps the height and moves the map. -/
  regular : ∀ y ∈ slabWindow g δ H, ∃ Z,
    spaceDeriv H y Z = 0 ∧ fderiv ℝ (fun z => (g z).im) y Z ≠ 0
  /-- Outside the slab a vector keeps the height, moves to the middle and does not lower the
  height of the slab. -/
  band : ∀ y ∈ slabWindow g δ H, u (Canon.toSphereThree y) ≤ 0 →
    0 < H (Canon.toSphereThree y) → δ / 4 ≤ |(g y).im| ∧ ∃ Z, 0 ≤ spaceDeriv u y Z ∧
      spaceDeriv H y Z = 0 ∧ (g y).im * fderiv ℝ (fun z => (g z).im) y Z < 0
  /-- Along each axis the height of the slab does not move against that of the piece. -/
  follows : ∀ y ∈ slabWindow g δ H, ∀ p : Plane,
    0 ≤ spaceDeriv H y (EuclideanSpace.single (axisIndex p) 1) *
      spaceDeriv u y (EuclideanSpace.single (axisIndex p) 1)
  /-- Near the sutures the map is straight. -/
  straight : ∀ y ∈ slabWindow g δ H, H (Canon.toSphereThree y) = 0 →
    T (Canon.toSphereThree y) = 0 → ∀ᶠ z in 𝓝 y, z ∈ slabWindow g δ H → ∃ X W,
      0 ≤ spaceDeriv u z X ∧ 0 < spaceDeriv H z X ∧ fderiv ℝ (fun x => (g x).im) z X = 0 ∧
      spaceDeriv u z W = 0 ∧ spaceDeriv H z W = 0 ∧ fderiv ℝ (fun x => (g x).im) z W = 0 ∧
      0 < spaceDeriv T z W
  /-- Next to faces of one sign the side of the sheet or the sign of the piece is that sign. -/
  signs : ∃ η : ℝ, 0 < η ∧ ∀ y b, u (Canon.toSphereThree y) = 0 → Pure y b →
    (0 < H (Canon.toSphereThree y) →
      δ / 4 ≤ |(g y).im| ∧ if b = true then (g y).im < 0 else 0 < (g y).im) ∧
    (H (Canon.toSphereThree y) < η →
      if b = true then T (Canon.toSphereThree y) < 0 else 0 < T (Canon.toSphereThree y))

/-- In fine samplings the height of the slab, at any overlap, has these facts against the piece
modelled at that overlap. -/
def SlabWindowsHold : Prop :=
  ∀ P φ ε N κ₀ L c₀ e g, IsInsertable P φ ε N κ₀ L c₀ e g →
    HoldsForFineSamplings N L c₀ g fun M R δ l =>
      let L' := L.split M (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l)
      ∀ κ ∈ Ioc (0 : ℝ) 1, ∀ e' : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree,
        IsModel N (κ / M) L c₀ P e' → ∀ u : SphereThree → ℝ,
          (∀ y, u (Canon.toSphereThree y) = overlapFun κ L'.sheets
            ↑(slabCubes N M L c₀ g R δ l) (latticeCoords (N * M) y) - 15 / 16) →
          IsSlabWindow g δ (roundedHeight N (κ / M) L.sheets c₀)
            (fun x => P.sign (e'.symm x)) u fun y b => IsPureAt (N * M) κ L' y b

end FloerLinks.Lattice

end
