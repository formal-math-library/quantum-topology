/-
Isomorphisms of knowledgeable Frobenius objects in vector spaces from algebra isomorphisms.
-/
import Canon.Lemmas.Frobenius.Basic
import Canon.Lemmas.Frobenius.ModuleCatKnowledgeable
import Canon.Lemmas.Frobenius.ModuleCatObject

/-!
# Isomorphisms of knowledgeable Frobenius objects in vector spaces

An isomorphism of algebras which preserves the counit is a homomorphism of Frobenius objects, and
a pair of such isomorphisms which commutes with the closed-to-open maps also commutes with their
adjoints, so that it is an isomorphism of knowledgeable Frobenius objects.

## Main statements

* `ModuleCat.isFrobeniusHom_of_algEquiv`.
* `ModuleCat.knowledgeable_nonempty_iso`.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj
open scoped TensorProduct ModuleCat.MonModuleEquivalenceAlgebra

universe u

namespace ModuleCat

variable {k : Type u} [Field k]

attribute [local instance] coalgebraOfComonObj

/-- A counit-preserving isomorphism of algebras is a homomorphism of Frobenius objects. -/
theorem isFrobeniusHom_of_algEquiv {M N : ModuleCat.{u} k} [FrobeniusObj M] [FrobeniusObj N]
    (e : M ≃ₐ[k] N) (h : ∀ a, (Coalgebra.counit (e a) : k) = Coalgebra.counit a) :
    IsFrobeniusHom (M := M) (N := N) (ModuleCat.ofHom e.toLinearMap) := by
  have := frobeniusAlgebra_of_frobeniusObj M
  have := frobeniusAlgebra_of_frobeniusObj N
  have : IsMonHom (M := M) (N := N) (ModuleCat.ofHom e.toLinearMap) :=
    ⟨ModuleCat.hom_ext (LinearMap.ext_ring (map_one e)),
      ModuleCat.hom_ext (TensorProduct.ext' fun a b => map_mul e a b)⟩
  have : IsComonHom (M := M) (N := N) (ModuleCat.ofHom e.toLinearMap) :=
    ⟨ModuleCat.hom_ext (LinearMap.ext h),
      ModuleCat.hom_ext (LinearMap.ext (FrobeniusAlgebra.comul_algEquiv e h))⟩
  constructor

/-- The counit of a commutative Frobenius object takes the same values on both products. -/
theorem counit_mul_comm_of_comm (M : ModuleCat.{u} k) [FrobeniusObj M] [IsCommMonObj M]
    (a b : M) : (Coalgebra.counit (a * b) : k) = Coalgebra.counit (b * a) :=
  congrArg Coalgebra.counit
    (LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 (IsCommMonObj.mul_comm M)) (b ⊗ₜ[k] a) :)

variable (P Q : KnowledgeableFrobenius (ModuleCat.{u} k))

/-- Counit-preserving algebra isomorphisms which commute with the closed-to-open maps give a
morphism of knowledgeable Frobenius objects. -/
theorem exists_hom_of_algEquiv (eA : P.A ≃ₐ[k] Q.A) (eC : P.C ≃ₐ[k] Q.C)
    (hA : ∀ a, (Coalgebra.counit (eA a) : k) = Coalgebra.counit a)
    (hC : ∀ c, (Coalgebra.counit (eC c) : k) = Coalgebra.counit c)
    (hι : ∀ c, eA (P.ι.hom c) = Q.ι.hom (eC c)) :
    ∃ f : P ⟶ Q, f.homA = ModuleCat.ofHom eA.toLinearMap ∧
      f.homC = ModuleCat.ofHom eC.toLinearMap := by
  have hFA := isFrobeniusHom_of_algEquiv eA hA
  have hFC := isFrobeniusHom_of_algEquiv eC hC
  have := frobeniusAlgebra_of_frobeniusObj P.C
  have := frobeniusAlgebra_of_frobeniusObj Q.C
  have key : ∀ (K : KnowledgeableFrobenius (ModuleCat.{u} k)) (a : K.A) (c : K.C),
      (Coalgebra.counit (K.ιStar.hom a * c) : k) = Coalgebra.counit (a * K.ι.hom c) :=
    fun K a c => by
      rw [counit_mul_comm_of_comm, adjoint_of_duality K.isKnowledgeable.duality,
        counit_mul_comm K.A (IsSymmetricFrobeniusObj.braiding_mul_counit K.A)]
  refine ⟨{ homA := ModuleCat.ofHom eA.toLinearMap, homC := ModuleCat.ofHom eC.toLinearMap
            isFrobeniusHomA := hFA, isFrobeniusHomC := hFC
            ι_comm := ModuleCat.hom_ext (LinearMap.ext hι)
            ιStar_comm := ModuleCat.hom_ext (LinearMap.ext fun a => ?_) }, rfl, rfl⟩
  exact FrobeniusAlgebra.adjoint_comm eC eA hC hA (f := P.ι.hom) (f' := Q.ι.hom) hι
    (g := P.ιStar.hom) (key P) (g' := Q.ιStar.hom) (key Q) a

/-- Counit-preserving algebra isomorphisms which commute with the closed-to-open maps give an
isomorphism of knowledgeable Frobenius objects. -/
theorem knowledgeable_nonempty_iso (eA : P.A ≃ₐ[k] Q.A) (eC : P.C ≃ₐ[k] Q.C)
    (hA : ∀ a, (Coalgebra.counit (eA a) : k) = Coalgebra.counit a)
    (hC : ∀ c, (Coalgebra.counit (eC c) : k) = Coalgebra.counit c)
    (hι : ∀ c, eA (P.ι.hom c) = Q.ι.hom (eC c)) : Nonempty (P ≅ Q) := by
  obtain ⟨f, hfA, hfC⟩ := exists_hom_of_algEquiv P Q eA eC hA hC hι
  obtain ⟨g, hgA, hgC⟩ := exists_hom_of_algEquiv Q P eA.symm eC.symm
    (fun a => by rw [← hA, eA.apply_symm_apply]) (fun c => by rw [← hC, eC.apply_symm_apply])
    (fun c => eA.injective (by rw [eA.apply_symm_apply, hι, eC.apply_symm_apply]))
  exact ⟨{
    hom := f
    inv := g
    hom_inv_id := KnowledgeableFrobenius.Hom.ext
      (show f.homA ≫ g.homA = 𝟙 _ by
        rw [hfA, hgA]; exact ModuleCat.hom_ext (LinearMap.ext eA.symm_apply_apply))
      (show f.homC ≫ g.homC = 𝟙 _ by
        rw [hfC, hgC]; exact ModuleCat.hom_ext (LinearMap.ext eC.symm_apply_apply))
    inv_hom_id := KnowledgeableFrobenius.Hom.ext
      (show g.homA ≫ f.homA = 𝟙 _ by
        rw [hfA, hgA]; exact ModuleCat.hom_ext (LinearMap.ext eA.apply_symm_apply))
      (show g.homC ≫ f.homC = 𝟙 _ by
        rw [hfC, hgC]; exact ModuleCat.hom_ext (LinearMap.ext eC.apply_symm_apply)) }⟩

end ModuleCat
