/-
The reduced collection of curves of a manifold whose type D invariant is unique.
-/
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Assembly.ExistsCFD
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Extend.Invariant
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Twist.Htwist

/-!
# Reduced collections from uniqueness

For an orientable manifold with torus boundary the type D invariant exists in every
parametrisation, is extendable and changes under a twist by the twist bimodule.  So one reduced
collection of curves gives it in every parametrisation as soon as it is unique.

## Main results

* `FloerTheory.BorderedUniqueness.exists_isCFD_comp`: existence in every parametrisation.
* `FloerTheory.BorderedUniqueness.exists_reducedInvariant_of_unique`: the reduced invariant.
-/

open scoped Manifold ContDiff
open BorderedFloer BorderedFloer.PuncturedTorus
open FloerTheory.BorderedUniqueness

noncomputable section

namespace FurtherProofs.ImmersedCurves

namespace FloerTheory.BorderedUniqueness

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

/-- `CFD` exists in every parametrisation with the given base point. -/
theorem exists_isCFD_comp (ho : Nonempty (Manifold.Orientation (𝓡∂ 3) M)) {φ : ℝ × ℝ → M}
    (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ) {H : ℝ × ℝ ≃ₜ ℝ × ℝ} (hH : IsTorusChange H) :
    ∃ (n : ℕ) (N : TypeD (Fin n)), IsCFD ((𝓡∂ 3).boundary M) (φ ∘ H) N :=
  have h := parametrisation_comp_torusChange hH
    ⟨hφ.continuous, hφ.range_eq, hφ.apply_eq_iff⟩
  exists_isCFD ho { hφ with continuous := h.1, range_eq := h.2.1, apply_eq_iff := h.2.2 }

/-- **A reduced collection of pulled tight curves gives a unique invariant in every
parametrisation**; one that gives it in a single parametrisation is the same, curve by curve. -/
theorem exists_reducedInvariant_of_unique
    (ho : Nonempty (Manifold.Orientation (𝓡∂ 3) M))
    (huniq : ∀ (ψ : ℝ × ℝ → M) (n n' : ℕ) (N : TypeD (Fin n)) (N' : TypeD (Fin n')),
      IsCFD ((𝓡∂ 3).boundary M) ψ N → IsCFD ((𝓡∂ 3).boundary M) ψ N' → N.IsHomotopyEquivalent N')
    {φ : ℝ × ℝ → M} (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ) :
    ∃ (r : ℕ) (C : Fin r → DecoratedCurve),
      IsReducedCollection C ∧ (∀ c, (C c).IsImage id (C c)) ∧
      (∀ H : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange H → ∀ (n : ℕ) (N : TypeD (Fin n)),
        IsCFD ((𝓡∂ 3).boundary M) (φ ∘ H) N → IsTypeDOfCurves N C H) ∧
      ∀ H : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange H → ∀ (r' : ℕ) (C' : Fin r' → DecoratedCurve),
        IsReducedCollection C' → (∀ c, (C' c).IsImage id (C' c)) → ∀ (n : ℕ) (N : TypeD (Fin n)),
          IsCFD ((𝓡∂ 3).boundary M) (φ ∘ H) N → IsTypeDOfCurves N C' H →
            ∃ e : Fin r ≃ Fin r', ∀ c, DecoratedCurve.IsEquivalent {C c} {C' (e c)} :=
  (exists_immersedCurveInvariant_of_unique (fun _ hH => exists_isCFD_comp ho hφ hH)
    (fun _ _ => huniq _) (fun _ _ _ _ h => Extend.isExtendable_of_isCFD ho h)
    (isHomotopyEquivalent_twist_of_isCFD ho huniq)).2.1

end FloerTheory.BorderedUniqueness

end FurtherProofs.ImmersedCurves
