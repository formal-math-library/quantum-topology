import Canon.Lemmas.Links2.Proofs.Automorphy.Factor
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.SquareIntegrableField
import Canon.Published2.Automorphy.SquareIntegrable

/-!
# Square integrable invariant fields on hyperbolic space

In the proofs an invariant field in Euclidean coordinates is square integrable when its square has a
finite integral over a given fundamental domain.  The official notion asks for this over some
fundamental domain, which makes no difference.

## Main result

* `Published2.Links.Automorphy.IsSame.isSquareIntegrableField_iff`
-/

open MeasureTheory Canon Canon.UpperHalfSpace3 Canon.EquivariantForm Published2.Automorphy
open scoped Manifold

namespace Published2.Links.Automorphy

attribute [local instance] chartedSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} [Countable Γ]
  {J : Γ → UpperHalfSpace3 → E ≃L[ℝ] E} {R : Γ → Space → E →L[ℝ] E}

/-- **Square integrable invariant fields are the square integrable automorphic maps**, for every
transport `R`, written as the automorphy factor `J`, and every fundamental domain `Ω` of the group
for the hyperbolic volume. -/
theorem IsSame.isSquareIntegrableField_iff (h : IsSame J R) (hR : IsTransport R)
    {Ω : Set UpperHalfSpace3} (hΩ : IsFundamentalDomain Γ Ω hyperbolicMeasure) (u : Space → E) :
    IsSquareIntegrableField R Ω u ↔
      IsSquareIntegrable 𝓘(ℝ, Space) hyperbolicMeasure J fun p => u p.toEuclidean := by
  have hm := measurePreserving_toEuclidean.aestronglyMeasurable_comp_iff
    measurableEmbedding_toEuclidean (g := u)
  constructor
  · exact fun ⟨h1, h2, h3⟩ => ⟨inferInstance, fun g => measurePreserving_smul g _,
      h.isTransport_iff.1 hR, (h.isInvariantField_iff u).1 h1, hm.2 h2, Ω, hΩ, h3⟩
  · rintro ⟨-, -, -, h1, h2, F, hF, h3⟩
    refine ⟨(h.isInvariantField_iff u).2 h1, hm.1 h2, ?_⟩
    refine (hΩ.setLIntegral_eq hF _ fun γ p => ?_).trans_lt h3
    have h4 : u (γ • p).toEuclidean = J γ p (u p.toEuclidean) := h1 γ p
    rw [h4, h.apply_eq, ← ofReal_norm, hR.norm_map γ _ (toEuclidean_mem_upperHalf p), ofReal_norm]

end Published2.Links.Automorphy
