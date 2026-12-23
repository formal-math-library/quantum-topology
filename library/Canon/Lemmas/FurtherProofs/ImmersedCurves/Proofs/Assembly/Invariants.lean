/-
The properties of bordered Floer homology that the curve invariant rests on.
-/
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Assembly.ReducedInvariant
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Assembly.Uniqueness

/-!
# Bordered invariants in every parametrisation

For an orientable manifold with torus boundary the type D invariant is unique.  So it changes under
a twist by the twist bimodule, and one reduced collection of curves gives it in every
parametrisation.

## Main results

* `FloerTheory.BorderedUniqueness.isHomotopyEquivalent_twist`: the twist.
* `FloerTheory.BorderedUniqueness.exists_reducedInvariant`: the reduced invariant and its uniqueness.
-/

open scoped Manifold ContDiff
open BorderedFloer BorderedFloer.PuncturedTorus
open FloerTheory.BorderedUniqueness

noncomputable section

namespace FurtherProofs.ImmersedCurves

namespace FloerTheory.BorderedUniqueness

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

/-- A twist of the parametrisation acts by the twist bimodule. -/
theorem isHomotopyEquivalent_twist
    (ho : Nonempty (Manifold.Orientation (𝓡∂ 3) M))
    (φ : ℝ × ℝ → M) (T : ℝ × ℝ ≃ₜ ℝ × ℝ) (hT : IsTorusChange T)
    (hlat : ∀ p, T (latticePoint p) = latticePoint (p.1, p.2 - p.1)) (n n' : ℕ)
    (N : TypeD (Fin n)) (N' : TypeD (Fin n')) (h : IsCFD ((𝓡∂ 3).boundary M) φ N)
    (h' : IsCFD ((𝓡∂ 3).boundary M) (φ ∘ T.symm) N') :
    N'.IsHomotopyEquivalent (CurveTwist.twist N) :=
  isHomotopyEquivalent_twist_of_isCFD ho
    (fun _ _ _ _ _ h h' => isHomotopyEquivalent_of_isCFD ho h h') φ T hT hlat n n' N N' h h'

/-- **A reduced collection of pulled tight curves gives the invariant in every parametrisation**;
one that gives it in a single parametrisation is the same, curve by curve. -/
theorem exists_reducedInvariant
    (ho : Nonempty (Manifold.Orientation (𝓡∂ 3) M))
    {φ : ℝ × ℝ → M} (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ) :
    ∃ (r : ℕ) (C : Fin r → DecoratedCurve),
      IsReducedCollection C ∧ (∀ c, (C c).IsImage id (C c)) ∧
      (∀ H : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange H → ∀ (n : ℕ) (N : TypeD (Fin n)),
        IsCFD ((𝓡∂ 3).boundary M) (φ ∘ H) N → IsTypeDOfCurves N C H) ∧
      ∀ H : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange H → ∀ (r' : ℕ) (C' : Fin r' → DecoratedCurve),
        IsReducedCollection C' → (∀ c, (C' c).IsImage id (C' c)) → ∀ (n : ℕ) (N : TypeD (Fin n)),
          IsCFD ((𝓡∂ 3).boundary M) (φ ∘ H) N → IsTypeDOfCurves N C' H →
            ∃ e : Fin r ≃ Fin r', ∀ c, DecoratedCurve.IsEquivalent {C c} {C' (e c)} :=
  exists_reducedInvariant_of_unique ho (fun _ _ _ _ _ h h' => isHomotopyEquivalent_of_isCFD ho h h')
    hφ

end FloerTheory.BorderedUniqueness

end FurtherProofs.ImmersedCurves
