import Canon.Lemmas.Links2.Proofs.Subfactor.OnL2
import Canon.Other.Proofs.Lemmas.Subfactor.HyperfiniteUniqueness.Transport
import Canon.Other.Proofs.Lemmas.Subfactor.TraceUniqueness

/-!
# Images of subfactors

An isomorphism `θ` from a II₁ factor `M` to another one preserves the traces, since these are
unique.  The image of a subfactor `N` of `M` is a subfactor of the other factor.  The inclusions
that arise in this way are those that are officially conjugate to `N ⊆ M`.

## Main results

* `Published2.Links.Subfactor.toStarSubalgebra_map`: the image as a subalgebra.
* `Published2.Links.Subfactor.areConjugate_iff_exists_map`: images and conjugate inclusions.
-/

open scoped ComplexOrder

universe u v

namespace Published2.Links.Subfactor

open Canon.FiniteVonNeumannAlgebra (tr tr_one tr_mul_comm tr_star_mul_self_nonneg)
open Canon.Subfactor (self)

variable {M : Type u} [CStarAlgebra M] [Canon.FiniteVonNeumannAlgebra M] [Canon.IIOneFactor M]
  {Q : Type v} [CStarAlgebra Q] [Canon.FiniteVonNeumannAlgebra Q] [Canon.IIOneFactor Q]

/-- The image of a subfactor is its image as a subalgebra. -/
theorem toStarSubalgebra_map (N : Canon.Subfactor M) (θ : M ≃⋆ₐ[ℂ] Q) (hθ : ∀ x, tr (θ x) = tr x) :
    (N.map θ hθ).toStarSubalgebra = N.toStarSubalgebra.map θ.toStarAlgHom :=
  rfl

omit [Canon.IIOneFactor Q] in
/-- An isomorphism of II₁ factors preserves the traces. -/
theorem tr_starAlgEquiv (θ : M ≃⋆ₐ[ℂ] Q) (x : M) : tr (θ x) = tr x :=
  LinearMap.congr_fun (Canon.FiniteVonNeumannAlgebra.eq_tr_of_tracial
    (tr.comp θ.toStarAlgHom.toLinearMap)
    (fun z => by
      show 0 ≤ tr (θ (star z * z))
      rw [map_mul θ, map_star θ]
      exact tr_star_mul_self_nonneg _)
    ((congrArg tr (map_one θ)).trans tr_one)
    fun y z => by
      show tr (θ (y * z)) = tr (θ (z * y))
      rw [map_mul θ, map_mul θ, tr_mul_comm]) x

/-- **The images of a subfactor are the officially conjugate inclusions.** -/
theorem areConjugate_iff_exists_map (N : Canon.Subfactor M) (P : Canon.Subfactor Q) :
    Subfactor.AreConjugate (onL2 N) (onL2 (self M)) (onL2 P) (onL2 (self Q)) ↔
      ∃ (θ : M ≃⋆ₐ[ℂ] Q) (hθ : ∀ x, tr (θ x) = tr x), N.map θ hθ = P := by
  refine (areConjugate_iff N P).symm.trans (exists_congr fun θ => ?_)
  exact ⟨fun h => ⟨tr_starAlgEquiv θ, SetLike.coe_injective h⟩, fun ⟨_, h⟩ =>
    congrArg (fun R : Canon.Subfactor Q => (R : Set Q)) h⟩

end Published2.Links.Subfactor
