import Canon.Lemmas.Homfly.SkeinLimit
import Canon.Published2.HeckeTower.Infinite

/-!
# The limit of the skein algebras of braids

The skein algebra on `n` strands is the Hecke algebra on `n` strands: the skein relation
`t σ - t⁻¹ σ⁻¹ = x` of a generator `σ` says that `σ * σ = (x t⁻¹) σ + t⁻²`.  So the inductive limit
`Homfly.SkeinLimit` of the skein algebras is the official Hecke algebra on infinitely many strands.

## Main statement

* `Published2.Links.HeckeAlgebra.existsUnique_skeinLimit_equiv`
-/

open Homfly HeckeAlgebraB

namespace Published2.Links.HeckeAlgebra

open HeckeTower

variable {K : Type*} [Field K] {t x : K}

/-- **The limit of the skein algebras is the Hecke algebra on infinitely many strands.**  Let `t`
and `c` be nonzero, and let `a = c x / t` and `b = c ^ 2 / t ^ 2`.  Exactly one isomorphism from the
limit of the skein algebras with parameters `t` and `x` to the Hecke algebra with parameters `a` and
`b` on infinitely many strands sends the class of each Artin generator to `c⁻¹` times the generator
with the same index.  For `c = 1` the generators correspond. -/
theorem existsUnique_skeinLimit_equiv (ht : t ≠ 0) {c a b : K} (hc : c ≠ 0) (ha : a * t = c * x)
    (hb : b * (t * t) = c * c) :
    ∃! e : SkeinLimit K t x ≃ₐ[K] InfiniteAlgebra K a b, ∀ (n : ℕ) (i : Fin (n - 1)),
      e (SkeinAlgebra.toSkeinLimit t x n (SkeinAlgebra.ofBraid t x (Braid.BraidGroup.σ i))) =
        c⁻¹ • toLimit a b n (T a b i) := by
  let e : SkeinLimit K t x ≃ₐ[K] InfiniteAlgebra K a b :=
    SkeinAlgebra.limitEquiv (fun n => (SkeinAlgebra.heckeEquiv t x ht c hc a b ha hb n).symm)
      fun _ _ => SkeinAlgebra.heckeEquiv_symm_incl t x ht c hc a b ha hb
  have he (n : ℕ) (i : Fin (n - 1)) : e (SkeinAlgebra.toSkeinLimit t x n
      (SkeinAlgebra.ofBraid t x (Braid.BraidGroup.σ i))) = c⁻¹ • toLimit a b n (T a b i) :=
    (congrArg (toLimit a b n)
      (SkeinAlgebra.heckeEquiv_symm_ofBraid_σ t x ht c hc a b ha hb i)).trans (map_smul _ _ _)
  exact ⟨e, he, fun f hf => AlgEquiv.coe_toAlgHom_injective (DirectLimit.Algebra.hom_ext _ fun n =>
    SkeinAlgebra.algHom_ext t x fun i => (hf n i).trans (he n i).symm)⟩

end Published2.Links.HeckeAlgebra
