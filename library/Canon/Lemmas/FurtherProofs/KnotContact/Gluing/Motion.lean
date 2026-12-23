/-
Motions of the punctures of the half plane, and the equation of holomorphic maps after a motion.
-/
import Canon.KnotContact.PuncturedDisc
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Motions of the half plane

The punctures of a disc move.  So that all maps near a disc live on one domain, the motion is
carried out by diffeomorphisms of the closed half plane which are real affine near the punctures and
near infinity; then the equation of holomorphic maps changes on a compact set alone.  At each point
it depends on the partial derivatives of the motion there, and these are linear in the parameters.

## Main definitions

* `KnotContact.Gluing.slope φ`: the maps `g ∘ φ` with `g` holomorphic solve `f_x + μ f_y = 0`.
* `KnotContact.Gluing.Motion U`, `KnotContact.Gluing.Motion.IsMotion`: families of motions.
* `KnotContact.Gluing.endMotion x ρ`: motions of the punctures `x i` and dilations about them.
* `KnotContact.Gluing.discMotion x ρ R`: the same, and dilations near infinity.
* `KnotContact.Gluing.Motion.glue`: families of motions at small scales within those of another one.
-/

open Set
open scoped ContDiff

noncomputable section

namespace KnotContact.Gluing

/-- The number `μ` for which the maps `f = g ∘ φ` with `g` holomorphic solve `f_x + μ f_y = 0`. -/
def slope (φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  -(fderivWithin ℝ φ upperHalf z 1 / fderivWithin ℝ φ upperHalf z Complex.I)

/-- The slope of a map with the partial derivatives `1 + p.1` and `i + p.2`. -/
def slopeOf (p : ℂ × ℂ) : ℂ :=
  -((1 + p.1) / (Complex.I + p.2))

/-- Motions of the half plane with parameters indexed by `U`. -/
structure Motion (U : Type*) where
  /-- The motions. -/
  map : (U → ℝ) → ℂ → ℂ
  /-- A pair of numbers that determines the slope of the motion at a point. -/
  part : ℂ → (U → ℝ) →L[ℝ] ℂ × ℂ

namespace Motion

variable {U : Type*}

/-- The parameters are small. -/
def IsSmall (m : Motion U) (q : U → ℝ) : Prop :=
  ∀ z, ‖m.part z q‖ ≤ 1 / 4

/-- For small parameters the motion is a diffeomorphism of the closed half plane, real affine near
the points of `X` and near infinity, and its slope is that of its part, which vanishes there.  It
depends continuously on the parameters, with its differential. -/
structure IsMotion (m : Motion U) (X : Finset ℝ) : Prop where
  continuous_part : Continuous m.part
  continuousOn_map : ContinuousOn (fun a : (U → ℝ) × ℂ => m.map a.1 a.2)
    ({q | m.IsSmall q} ×ˢ upperHalf)
  continuousOn_fderivWithin : ContinuousOn
    (fun a : (U → ℝ) × ℂ => fderivWithin ℝ (m.map a.1) upperHalf a.2)
    ({q | m.IsSmall q} ×ˢ upperHalf)
  support : ∃ K : Set ℂ, IsCompact K ∧ (∀ a ∈ X, (a : ℂ) ∉ K) ∧ ∀ z, z ∉ K → m.part z = 0
  map_zero : ∀ z, m.map 0 z = z
  bijOn : ∀ q, m.IsSmall q → BijOn (m.map q) upperHalf upperHalf
  contDiffOn : ∀ q, m.IsSmall q → ContDiffOn ℝ ∞ (m.map q) upperHalf
  injective_fderivWithin : ∀ q, m.IsSmall q → ∀ z ∈ upperHalf,
    Function.Injective (fderivWithin ℝ (m.map q) upperHalf z)
  im_eq_zero : ∀ q, m.IsSmall q → ∀ s : ℝ, (m.map q s).im = 0
  slope_eq : ∀ q, m.IsSmall q → ∀ z ∈ upperHalf, slope (m.map q) z = slopeOf (m.part z q)
  affine : ∀ a ∈ X, ∃ ρ > 0, ∀ q, m.IsSmall q → ∃ b c : ℝ, 0 < c ∧
    ∀ z ∈ upperHalf, ‖z - a‖ ≤ ρ → m.map q z = b + c * (z - a)
  affine_top : ∃ R, ∀ q, m.IsSmall q → ∃ c : ℝ, 0 < c ∧
    ∀ z ∈ upperHalf, R ≤ ‖z‖ → m.map q z = c * z

/-- The motions along combinations of the vector fields `X j`, which are holomorphic where `χ` is
not one. -/
def ofFields [Fintype U] (X : U → ℂ → ℂ) (χ : ℂ → ℝ) : Motion U where
  map q z := z + ∑ j, q j • X j z
  part z := ∑ j, (ContinuousLinearMap.proj j).smulRight
    (χ z • (fderiv ℝ (X j) z 1, fderiv ℝ (X j) z Complex.I))

/-- The motions `m' i` in the coordinates `(z - x i) / r i`, with parameters multiplied by `s i`,
and after them the motions `m`. -/
def glue {ι : Type*} [Fintype ι] {U' : ι → Type*} (m : Motion U) (m' : ∀ i, Motion (U' i))
    (x r s : ι → ℝ) : Motion (U ⊕ Σ i, U' i) where
  map q z := m.map (fun j => q (.inl j))
    (z + ∑ i, (x i + r i * (m' i).map (fun j => s i * q (.inr ⟨i, j⟩)) ((z - x i) / r i) - z))
  part z := (m.part z).comp (.pi fun j => .proj (.inl j)) +
    ∑ i, ((m' i).part ((z - x i) / r i)).comp (s i • .pi fun j => .proj (.inr ⟨i, j⟩))

end Motion

/-- A smooth function that is one up to the distance `ρ` from `a` and zero from the distance `2 ρ`
on. -/
def bump (a ρ : ℝ) (z : ℂ) : ℝ :=
  Real.smoothTransition (2 - ‖z - a‖ / ρ)

/-- The fields that move the points `x i`, by `ρ`, and dilate about them. -/
def endField {k : ℕ} (x : Fin k → ℝ) (ρ : ℝ) (j : Fin k × Fin 2) (z : ℂ) : ℂ :=
  bump (x j.1) ρ z • if j.2 = 0 then (ρ : ℂ) else z - x j.1

/-- Motions of the points `x i`, and dilations about them. -/
def endMotion {k : ℕ} (x : Fin k → ℝ) (ρ : ℝ) : Motion (Fin k × Fin 2) :=
  .ofFields (endField x ρ) fun z => 1 - ∑ i, bump (x i) (ρ / 2) z

/-- Motions of the points `x i`, dilations about them, and dilations near infinity, which are the
identity up to the distance `R` from the origin. -/
def discMotion {k : ℕ} (x : Fin k → ℝ) (ρ R : ℝ) : Motion (Fin k × Fin 2 ⊕ Unit) :=
  .ofFields (Sum.elim (endField x ρ) fun _ z => (1 - bump 0 R z) • z)
    fun z => bump 0 (2 * R) z - ∑ i, bump (x i) (ρ / 2) z

end KnotContact.Gluing

end
