import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Subsets of affine space with a diagonal torus action

The common vocabulary for quotients of algebraic subsets of `ℂ^ι` by a diagonal torus.

## Main definitions

* `FurtherNotions.WeightFiltration.IsZariskiClosed A`: `A` is the zero set of polynomials.
* `FurtherNotions.WeightFiltration.IsSubmanifoldAt Y y`: near `y` the set `Y` is the zero set of
  holomorphic functions with independent differentials.
* `FurtherNotions.WeightFiltration.torusAct ψ t y`: the diagonal action of the torus `(ℂˣ)^J` with the
  weights `ψ i`.
-/

open Topology

namespace FurtherNotions.WeightFiltration

/-- The set `A` is the common zero set of a set of polynomials. -/
def IsZariskiClosed {ι : Type*} (A : Set (ι → ℂ)) : Prop :=
  ∃ P : Set (MvPolynomial ι ℂ), ∀ x, x ∈ A ↔ ∀ p ∈ P, MvPolynomial.eval x p = 0

/-- Near the point `y` the set `Y` is the common zero set of finitely many holomorphic functions
with linearly independent differentials. -/
def IsSubmanifoldAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (Y : Set E) (y : E) :
    Prop :=
  ∃ (r : ℕ) (g : E → Fin r → ℂ), ContDiffAt ℂ 1 g y ∧ Function.Surjective (fderiv ℂ g y) ∧
    ∀ᶠ x in 𝓝 y, x ∈ Y ↔ g x = 0

/-- The action of the torus `(ℂˣ)^J` on `ℂ^ι` in which the coordinate `i` has the weight `ψ i`. -/
def torusAct {ι J : Type*} [Fintype J] (ψ : ι → J → ℤ) (t : J → ℂˣ) (y : ι → ℂ) : ι → ℂ :=
  fun i => ((∏ j, t j ^ ψ i j : ℂˣ) : ℂ) * y i

end FurtherNotions.WeightFiltration
