/-
The integrand of the Kontsevich integral.
-/
import Canon.Kontsevich.Integral
import Canon.ChordDiagram.Space
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The integrand of the Kontsevich integral

The coefficient of a chord diagram in the part of degree `m` of the Kontsevich integral of a link
is an integral over the decreasing sequences of `m` regular levels of a sum over pairings. This
file names the pieces of that formula, so that statements about convergence and about the
dependence on the link can be made.

## Main definitions

* `Kontsevich.integral.levels`: the domain of integration.
* `Kontsevich.integral.pairings`, `Kontsevich.integral.weight`: the pairings with a given chord
  diagram at given levels, and the weight of a pairing.
* `Kontsevich.integral.integrand`: the integrand of the coefficient of a chord diagram.
* `Kontsevich.integral.IsConvergent`: the integrands of the diagrams without isolated chord are
  integrable.

## Main results

* `Kontsevich.integral.coefficient_eq`: the coefficient is the integral of the integrand.
* `Kontsevich.integral.levels_congr`, `Kontsevich.integral.pairings_congr`,
  `Kontsevich.integral.sign_congr`: levels, pairings and signs depend on the height functions
  of the link only.
-/

open scoped Manifold

noncomputable section

namespace Kontsevich

open ChordDiagram MeasureTheory

variable {n : ℕ}

/-- The levels of the part of degree `m` of the Kontsevich integral of the link `L`: the strictly
decreasing sequences of `m` regular levels of `L`. -/
def integral.levels
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (m : ℕ) :
    Set (Fin m → ℝ) :=
  {τ | StrictAnti τ ∧ ∀ j, integral.IsRegularLevel L (τ j)}

/-- The pairings of the link `L` at the levels `τ` with the chord diagram `D`: the choices of a
horizontal chord of `L` at each level whose diagram is `D`. -/
def integral.pairings
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) {m : ℕ}
    (D : OnCircles n) (τ : Fin m → ℝ) : Set (Fin m → (Fin n × ℝ) × (Fin n × ℝ)) :=
  {P | (∀ j, integral.IsChord L (τ j) (P j)) ∧
    ofEndpoints (fun j b => bif b then (P j).2 else (P j).1) = D}

/-- The weight of a pairing in the Kontsevich integral of the link `L`: the product over its
chords of the two signs of the feet and of the coefficient of the form of the chord. -/
def integral.weight
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) {m : ℕ}
    (P : Fin m → (Fin n × ℝ) × (Fin n × ℝ)) : ℂ :=
  ∏ j, (integral.sign L (P j).1 * integral.sign L (P j).2 * integral.chordForm L (P j))

/-- The integrand of the coefficient of the chord diagram `D` in the part of degree `m` of the
Kontsevich integral of the link `L`: the sum of the weights of the pairings with diagram `D` at
the levels `τ`. -/
def integral.integrand
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (m : ℕ)
    (D : OnCircles n) (τ : Fin m → ℝ) : ℂ :=
  ∑ᶠ P ∈ integral.pairings L D τ, integral.weight L P

/-- The coefficient of a chord diagram in the Kontsevich integral is the integral of the
integrand over the levels. -/
theorem integral.coefficient_eq
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (m : ℕ)
    (D : OnCircles n) :
    integral.coefficient L m D = ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m *
      ∫ τ in integral.levels L m, integral.integrand L m D τ :=
  rfl

/-- The Kontsevich integral of the link `L` converges: for every chord diagram without isolated
chord the integrand of its coefficient is integrable over the levels. -/
def integral.IsConvergent
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  ∀ (m : ℕ) (D : OnCircles n), ¬ D.HasIsolatedChord →
    IntegrableOn (integral.integrand L m D) (integral.levels L m)

/-- The levels of the Kontsevich integral depend on the height functions of the link only. -/
theorem integral.levels_congr
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.height = L'.height) (m : ℕ) : integral.levels L m = integral.levels L' m := by
  unfold integral.levels integral.IsRegularLevel
  rw [h]

/-- The pairings of the Kontsevich integral depend on the height functions of the link only. -/
theorem integral.pairings_congr
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.height = L'.height) {m : ℕ} (D : OnCircles n) (τ : Fin m → ℝ) :
    integral.pairings L D τ = integral.pairings L' D τ := by
  unfold integral.pairings integral.IsChord
  rw [h]

/-- The signs of the Kontsevich integral depend on the height functions of the link only. -/
theorem integral.sign_congr
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.height = L'.height) (p : Fin n × ℝ) : integral.sign L p = integral.sign L' p := by
  unfold integral.sign
  rw [h]

end Kontsevich
