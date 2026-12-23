import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Family
import Canon.Lemmas.FurtherProofs.SeidelSmith.Potential.Levi

/-!
# Families of potentials

Strictly plurisubharmonic functions on the members of a family of complex submanifolds of a
Hermitian space give other Kähler forms on them, with primitives.  Far out they are a multiple of
the flat potential `‖y‖² / 4`.

## Main definitions

* `SeidelSmith.potentialForm`: the primitive of the Kähler form of a potential.
* `SeidelSmith.IsPotentialFamily`.
-/

open Function Set
open scoped ContDiff

namespace SeidelSmith

open Transport

/-- The primitive of the Kähler form of the potential `Φ`. -/
noncomputable def potentialForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (Φ : E → ℝ)
    (y v : E) : ℝ :=
  -fderiv ℝ Φ y (Complex.I • v)

variable {P B E W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- The functions `Φ p` are potentials on the members of the family over `b p`, for `p` in `S`:
smooth, strictly plurisubharmonic along them, and far out the flat potential times `N`. -/
structure IsPotentialFamily (G : B × E → W) (b : P → B) (S : Set P) (N : ℝ) (Φ : P → E → ℝ) :
    Prop where
  contDiff : ContDiff ℝ ∞ (uncurry Φ)
  levi_pos : ∀ p ∈ S, ∀ y ∈ level G (b p), ∀ v, slope G (b p, y) v = 0 → v ≠ 0 → 0 < levi (Φ p) y v
  pos : 0 < N
  flat : ∃ R : ℝ, ∀ p ∈ S, ∀ y ∈ level G (b p), R ≤ ‖y‖ → Φ p y = N * ‖y‖ ^ 2 / 4

end SeidelSmith
