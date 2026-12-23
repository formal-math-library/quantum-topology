/-
Translates of a differential and the defect of their sum.
-/
import Canon.Lemmas.Kleinian.PoincareSeries.Transfer
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Translates of a quadratic differential

A family `φ i` of holomorphic functions, indexed by the cosets of a cover, stands for the
translates of one integrable quadratic differential, carried into one another by a map of the
domain along a permutation of the indices.  The defect of a function against a phase bounds
what its integral loses against its mass.

## Main definitions

* `Kleinian.PoincareSeries.HasGap`: the negation of amenability, for finitely many permutations.
* `Kleinian.PoincareSeries.Carries`: a map of the domain permuting the family.

## Main results

* `Kleinian.PoincareSeries.setIntegral_defect_le`: the bound on the defect.
-/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate

noncomputable section

namespace Kleinian.PoincareSeries

variable {ι : Type*}

/-- Finitely many permutations of a set have a spectral gap in `ℓ¹`: no non-negative summable
function is almost invariant under all of them. -/
def HasGap (S : Finset (Equiv.Perm ι)) : Prop :=
  ∃ η > 0, ∀ a : ι → ℝ, (∀ i, 0 ≤ a i) → Summable a →
    η * ∑' i, a i ≤ ∑ σ ∈ S, ∑' i, |a (σ i) - a i|

/-- The map `T` carries the `σ i`-th translate to the `i`-th, as an injective holomorphic map
of `U` into itself. -/
def Carries (U : Set ℂ) (T : ℂ → ℂ) (σ : Equiv.Perm ι) (φ : ι → ℂ → ℂ) : Prop :=
  ∀ i, ∀ z ∈ U, pullback T (φ i) z = φ (σ i) z

/-- An injective holomorphic map of `U` into itself. -/
structure IsAutomorphy (U : Set ℂ) (T : ℂ → ℂ) : Prop where
  differentiableOn : DifferentiableOn ℂ T U
  injOn : InjOn T U
  mapsTo : MapsTo T U U

variable {ψ : ℂ → ℂ} {φ : ι → ℂ → ℂ} {U F D : Set ℂ}

theorem mass_nonneg (f : ℂ → ℂ) (s : Set ℂ) : 0 ≤ mass f s :=
  integral_nonneg fun _ => norm_nonneg _

theorem setIntegral_defect_le (hD : IsOpen D) (hψ : ContinuousOn ψ D) {f : ℂ → ℂ}
    (hf : ContinuousOn f D) (hi : IntegrableOn (fun z => ‖f z‖) D) :
    ∫ z in D, defect ψ f z ≤ 2 * mass f D := by
  rw [mass, ← integral_const_mul]
  exact integral_mono (integrableOn_defect hD hψ hf hi) (hi.const_mul 2) fun z => defect_le ψ f z

variable {J : Type*} [Fintype J] {R : J → ℂ → ℂ} {τ : J → Equiv.Perm ι}

variable [Countable ι] {Φ : ℕ → ι → ℂ → ℂ}

end Kleinian.PoincareSeries
