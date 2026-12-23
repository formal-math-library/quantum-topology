/-
Discs with equations that read their values, and maps near buildings of such discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.Coordinate
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Piece

/-!
# Marked discs

A disc whose family has `n` dimensions is marked by `n` equations that read its values off its
punctures.  The symmetries can be used to make these equations zero on a map near the disc.  A map
near a building of two levels is normalised in this way near each of the discs, and the quotient of
the scalings of the covectors is then the length of the neck.

## Main definitions

* `KnotContact.Gluing.MarkedDisc k n`, `KnotContact.Gluing.MarkedDisc.IsSpread`: marked discs.
* `KnotContact.Gluing.MarkedDisc.closedPiece`, `KnotContact.Gluing.MarkedDisc.openPiece`: marked
  discs as pieces.
* `KnotContact.Gluing.MarkedDisc.IsNormal N ρ ε u`: normalised maps near the disc.
* `KnotContact.Gluing.MarkedDisc.IsSlice N S`: the equations normalise all near maps.
* `KnotContact.Gluing.HasNeck N ρ D E p S₀ S₁ ε u R`: maps near a building, with a neck of the
  length `R`.
* `KnotContact.Gluing.IsNeckVelocity`: how fast the length changes along a path of maps.
* `KnotContact.Gluing.TendstoNeck S₀ S₁ x w w' u`: maps that converge to a building.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target)

/-- The velocity of the maps `z ↦ w ((1 + a t) z + b t)` with their covectors multiplied by
`1 + c t`. -/
def symmetryVelocity (w : ℂ → Phase) (a b c : ℝ) (z : ℂ) : Phase :=
  fderiv ℝ w z (a * z + b) + (0, c • (w z).2)

/-- The velocity of the path of maps `(γ t).moved a b c` when further symmetries with the velocities
`a'`, `b'`, `c'` act. -/
def movedVelocity (γ : ℝ → HalfMap) (t a b c a' b' c' : ℝ) (z : ℂ) : Phase :=
  deriv (fun s => (γ s).moved a b c z) t + symmetryVelocity ((γ t).moved a b c) a' b' c' z

/-- A map of the half plane with punctures, equations that read its values, and the radius of the
motions of its punctures. -/
structure MarkedDisc (k n : ℕ) where
  /-- The target. -/
  target : Target
  /-- The punctures. -/
  point : Fin k → ℝ
  /-- The map. -/
  map : ℂ → Phase
  /-- The radius. -/
  radius : ℝ
  /-- The equations. -/
  form : Fin n → ℂ →₀ (Vec →L[ℝ] ℝ)

namespace MarkedDisc

variable {k n : ℕ} (D : MarkedDisc k n)

/-- The punctures and a point of the lower half plane. -/
def marks : Finset ℂ :=
  insert (-Complex.I) (Finset.univ.image fun i => (D.point i : ℂ))

/-- The disc with motions of its punctures and of infinity. -/
def closedPiece : Piece (Fin k × Fin 2 ⊕ Unit) (Fin n) where
  target := D.target
  marks := D.marks
  map := D.map
  motion := discMotion D.point D.radius D.radius⁻¹
  form := D.form

/-- The disc with motions of its finite punctures. -/
def openPiece : Piece (Fin k × Fin 2) (Fin n) where
  target := D.target
  marks := D.marks
  map := D.map
  motion := endMotion D.point D.radius
  form := D.form

/-- The punctures are apart, and the equations read values where the motions are the identity. -/
structure IsSpread : Prop where
  radius_pos : 0 < D.radius
  apart : ∀ i j, i ≠ j → 4 * D.radius < |D.point i - D.point j|
  abs_lt : ∀ i, |D.point i| + 2 * D.radius < D.radius⁻¹
  form_mem : ∀ j, ∀ z ∈ (D.form j).support,
    0 < z.im ∧ ‖z‖ < D.radius⁻¹ ∧ ∀ i, 2 * D.radius < ‖z - D.point i‖

/-- On a part of the open half plane the map `u` is within `ε` of the disc, and in the charts along
the disc the equations have the value zero on it. -/
def IsNormal (N : Phase → Phase) (ρ ε : ℝ) (u : ℂ → Phase) : Prop :=
  (∀ z : ℂ, ‖z‖ ≤ ε⁻¹ → ε ≤ z.im → ‖u z - D.map z‖ < ε) ∧
    ∃ v : ℂ → Vec, (∀ j, ∀ z ∈ (D.form j).support,
      ‖v z‖ ≤ ρ ∧ nearby N D.target.acs (D.map z) (v z) = u z) ∧
        ∀ j, ((D.form j).sum fun z ℓ => ℓ (v z)) = 0

/-- The values of the equations on a field `ξ` along a map that is given by the vectors `v` in the
charts along the disc. -/
def value (N : Phase → Phase) (v : ℂ → Vec) (ξ : ℂ → Phase) (j : Fin n) : ℝ :=
  (D.form j).sum fun z ℓ => ℓ ((fderiv ℝ (nearby N D.target.acs (D.map z)) (v z)).inverse (ξ z))

/-- In the charts along the disc the equations have the value zero on the field `ξ` along the map
`w`. -/
def IsTangent (N : Phase → Phase) (ρ : ℝ) (w ξ : ℂ → Phase) : Prop :=
  ∃ v : ℂ → Vec, (∀ j, ∀ z ∈ (D.form j).support,
    ‖v z‖ ≤ ρ ∧ nearby N D.target.acs (D.map z) (v z) = w z) ∧ D.value N v ξ = 0

/-- The equations tell the symmetries of the disc apart, with scalings if `S` contains some, and
there are as many. -/
def IsSlice (N : Phase → Phase) (S : Subgroup ℝˣ) : Prop :=
  (S = ⊥ ∧ n = 2 ∨ S = Units.posSubgroup ℝ ∧ n = 3) ∧ ∀ a b c : ℝ, (S = ⊥ → c = 0) →
    D.value N 0 (symmetryVelocity D.map a b c) = 0 → a = 0 ∧ b = 0 ∧ c = 0

end MarkedDisc

variable {ι : Type*} {k n : ℕ} {k' n' : ι → ℕ}

/-- After the symmetry with the parameters `a`, `b`, `c` the map `u` is near the disc `D` and
normalised there.  After further affine maps that zoom in at the punctures `p i`, with the covectors
multiplied by `exp R`, it is near the discs `E i` and normalised there, and `R` is large.  The
scalings are in `S₀` for `D` and in `S₁` for the discs `E i`. -/
structure HasNeckAt (N : Phase → Phase) (ρ : ℝ) (D : MarkedDisc k n)
    (E : ∀ i, MarkedDisc (k' i) (n' i)) (p : ι → Fin k) (S₀ S₁ : Subgroup ℝˣ) (ε : ℝ) (u : HalfMap)
    (R a b c : ℝ) (a' b' : ι → ℝ) : Prop where
  inv_lt : ε⁻¹ < R
  eq_zero : S₀ = ⊥ → c = 0
  add_eq_zero : S₁ = ⊥ → c + R = 0
  isNormal : D.IsNormal N ρ ε (u.moved a b c)
  lt_neg_inv : ∀ i, a' i < -ε⁻¹
  abs_lt : ∀ i, |b' i - D.point (p i)| < ε
  isNormal_lower : ∀ i,
    (E i).IsNormal N ρ ε (u.moved (a + a' i) (Real.exp a * b' i + b) (c + R))

/-- The map `u` is near the building of the discs `D` and `E i`, with a neck of the length `R`. -/
def HasNeck (N : Phase → Phase) (ρ : ℝ) (D : MarkedDisc k n) (E : ∀ i, MarkedDisc (k' i) (n' i))
    (p : ι → Fin k) (S₀ S₁ : Subgroup ℝˣ) (ε : ℝ) (u : HalfMap) (R : ℝ) : Prop :=
  ∃ a b c a' b', HasNeckAt N ρ D E p S₀ S₁ ε u R a b c a' b'

/-- Near the building of the discs `D` and `E i` the path `γ` stays normalised when symmetries act,
and the length `R` of the neck changes with the velocity `r`. -/
def IsNeckVelocity (N : Phase → Phase) (ρ : ℝ) (D : MarkedDisc k n)
    (E : ∀ i, MarkedDisc (k' i) (n' i)) (S₀ S₁ : Subgroup ℝˣ) (γ : ℝ → HalfMap) (t R a b c : ℝ)
    (a' b' : ι → ℝ) (r : ℝ) : Prop :=
  ∃ (α β χ : ℝ) (α' β' : ι → ℝ), (S₀ = ⊥ → χ = 0) ∧ (S₁ = ⊥ → χ + r = 0) ∧
    D.IsTangent N ρ ((γ t).moved a b c) (movedVelocity γ t a b c α β χ) ∧
      ∀ i, (E i).IsTangent N ρ ((γ t).moved (a + a' i) (Real.exp a * b' i + b) (c + R))
        (movedVelocity γ t (a + a' i) (Real.exp a * b' i + b) (c + R) (α' i) (β' i) (χ + r))

/-- After symmetries the maps `u m` converge to `w`.  Zoomed in at the points `x i`, with the
covectors multiplied by `exp (R m)`, they converge to the maps `w' i`, and `R m` tends to infinity.
The scalings are in `S₀` for `w` and in `S₁` for the maps `w' i`. -/
def TendstoNeck (S₀ S₁ : Subgroup ℝˣ) (x : ι → ℝ) (w : ℂ → Phase) (w' : ι → ℂ → Phase)
    (u : ℕ → HalfMap) : Prop :=
  ∃ (R a b c : ℕ → ℝ) (a' b' : ℕ → ι → ℝ), Tendsto R atTop atTop ∧ (S₀ = ⊥ → ∀ m, c m = 0) ∧
    (S₁ = ⊥ → ∀ m, c m + R m = 0) ∧
    TendstoLocallyUniformlyOn (fun m => (u m).moved (a m) (b m) (c m)) w atTop {z | 0 < z.im} ∧
    ∀ i, Tendsto (fun m => a' m i) atTop atBot ∧ Tendsto (fun m => b' m i) atTop (𝓝 (x i)) ∧
      TendstoLocallyUniformlyOn (fun m => (u m).moved (a m + a' m i)
        (Real.exp (a m) * b' m i + b m) (c m + R m)) (w' i) atTop {z | 0 < z.im}

end KnotContact.Gluing

end
