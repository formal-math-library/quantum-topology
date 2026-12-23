import Canon.Lemmas.GradedModule.OuterLocal
import Canon.Lemmas.GradedModule.OuterPair
import Canon.Lemmas.GradedModule.OuterProjective
import Canon.Lemmas.KTheory.AmbientKrullSchmidt
import Canon.Lemmas.KTheory.KrullSchmidtTensor

/-!
# The class of a direct sum of outer products

For graded algebras `A`, `B` over a field `k` that are split and Laurentian, the element
`∑ a, [M a] ⊗ [N a]` of `K₀(A) ⊗ K₀(B)` depends only on the isomorphism class of the graded
`A ⊗[k] B`-module `⨁ a, M a ⊠ N a`
(`GradedModuleCatB.sum_tmul_of_eq_of_iso_biproduct_outer`).

This is `KTheory.SplitK0.sum_of_tmul_of_eq_of_iso_biproduct` for the outer product of finitely
generated projective graded modules: the factors split into summands with local endomorphism
rings, the outer product of two such has a local endomorphism ring
(`GradedModuleCatB.isLocalRing_end_outer`), and an isomorphism of two such outer products comes
from isomorphisms of the factors up to opposite shifts
(`GradedModuleCatB.exists_iso_shift_of_outer_iso`).
-/

universe u v

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

namespace GradedModuleCatB

variable {k : Type v} [Field k] {A : Type u} {B : Type u} [Ring A] [Ring B] [Algebra k A]
  [Algebra k B] {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B} [GradedAlgebra 𝒜]
  [GradedAlgebra ℬ]

/-- **The class of a direct sum of outer products.** If two finite direct sums of outer products
of finitely generated projectives are isomorphic, the sums of the tensors of the classes agree
in `K₀(A) ⊗ K₀(B)`, over split Laurentian algebras. -/
theorem sum_tmul_of_eq_of_iso_biproduct_outer (hA : IsSplit k 𝒜) (hB : IsSplit k ℬ)
    (hbddA : ∃ m₀ : ℤ, ∀ m < m₀, 𝒜 m = ⊥) (hfinA : ∀ m, Module.Finite k (𝒜 m))
    (hbddB : ∃ m₀ : ℤ, ∀ m < m₀, ℬ m = ⊥) (hfinB : ∀ m, Module.Finite k (ℬ m))
    {n n' : ℕ} (M : Fin n → GradedModuleCatB 𝒜) (N : Fin n → GradedModuleCatB ℬ)
    (M' : Fin n' → GradedModuleCatB 𝒜) (N' : Fin n' → GradedModuleCatB ℬ)
    (hM : ∀ a, isFGProjective 𝒜 (M a)) (hN : ∀ a, isFGProjective ℬ (N a))
    (hM' : ∀ a, isFGProjective 𝒜 (M' a)) (hN' : ∀ a, isFGProjective ℬ (N' a))
    (e : (⨁ fun a => outer (M a) (N a)) ≅ ⨁ fun a => outer (M' a) (N' a)) :
    ∑ a, (KTheory.GradedK0.of (M a) (hM a) : KTheory.GradedK0 𝒜) ⊗ₜ[LaurentPolynomial ℤ]
        (KTheory.GradedK0.of (N a) (hN a) : KTheory.GradedK0 ℬ) =
      ∑ a, (KTheory.GradedK0.of (M' a) (hM' a) : KTheory.GradedK0 𝒜) ⊗ₜ[LaurentPolynomial ℤ]
        (KTheory.GradedK0.of (N' a) (hN' a) : KTheory.GradedK0 ℬ) := by
  refine KTheory.SplitK0.sum_of_tmul_of_eq_of_iso_biproduct
    (C₁ := (isFGProjective 𝒜).FullSubcategory) (C₂ := (isFGProjective ℬ).FullSubcategory)
    (fun P Q => outer P.obj Q.obj)
    (fun e₁ e₂ => nonempty_outer_iso ((isFGProjective 𝒜).ι.mapIso e₁)
      ((isFGProjective ℬ).ι.mapIso e₂))
    (fun S T => ⟨outerIso (biproductObjIso S) (biproductObjIso T) ≪≫
      outerBiproductIso (fun i => (S i).obj) (fun j => (T j).obj)⟩)
    (exists_iso_biproduct_isLocalRing_end hfinA) (exists_iso_biproduct_isLocalRing_end hfinB)
    (fun P Q hP hQ => isLocalRing_end_outer hA hB hbddA hfinA hbddB hfinB P.property Q.property
      ((isLocalRing_end_obj_iff P).2 hP) ((isLocalRing_end_obj_iff Q).2 hQ))
    (fun P P' Q Q' hP hP' hQ hQ' ⟨f⟩ => ?_)
    (fun a => ⟨M a, hM a⟩) (fun a => ⟨N a, hN a⟩) (fun a => ⟨M' a, hM' a⟩)
    (fun a => ⟨N' a, hN' a⟩) e
  obtain ⟨r, ⟨e₁⟩, ⟨e₂⟩⟩ := exists_iso_shift_of_outer_iso P.property P'.property Q.property
    Q'.property ((isLocalRing_end_obj_iff P).2 hP) ((isLocalRing_end_obj_iff P').2 hP')
    ((isLocalRing_end_obj_iff Q).2 hQ) ((isLocalRing_end_obj_iff Q').2 hQ') f
  exact ⟨r, ⟨(isFGProjective 𝒜).fullyFaithfulι.preimageIso
      (e₁ ≪≫ (((isFGProjective 𝒜).ι.commShiftIso r).app P').symm)⟩,
    ⟨(isFGProjective ℬ).fullyFaithfulι.preimageIso
      (e₂ ≪≫ (((isFGProjective ℬ).ι.commShiftIso (-r)).app Q').symm)⟩⟩

end GradedModuleCatB
