/-
Self-extensions of one-dimensional modules of a Hopf algebra.
-/
import Canon.Lemmas.RingTheory.ExtAlgebra.FiniteGeneration
import Canon.RingTheory.HopfAlgebra.Cohomology

/-!
# Self-extensions of a character

Tensoring with a one-dimensional module is invertible, so every class in `Ext^i(X, X)` of such a
module `X` over a Hopf algebra is `a ⊗ X` for a class `a` of the cohomology algebra.

## Main statements

* `exists_mapToComponent_eq`: every class is `a ⊗ X`.
-/

noncomputable section

universe u

open CategoryTheory Abelian
open scoped ModuleCat TensorProduct

namespace GarsideBaxter.FiniteGeneration.Pointed

open Bialgebra Coalgebra HopfAlgebra

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]

/-- `H` acts on the identity of a module through the counit. -/
theorem smul_homObj_id (M : ModuleCat.{u} H) (a : H) :
    a • (homObjEquiv (k := k) M M).symm LinearMap.id =
      counit (R := k) a • (homObjEquiv (k := k) M M).symm LinearMap.id := by
  have key : ∀ t : H ⊗[k] H, homTwist M M t LinearMap.id =
      moduleRep M (LinearMap.mul' k H ((antipode k).lTensor H t)) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul b c =>
      ext m
      simp [homTwist_tmul_apply, moduleRep]
    | add t t' ht ht' => simp [ht, ht']
  apply (homObjEquiv (k := k) M M).injective
  rw [homObjEquiv_smul, LinearEquiv.apply_symm_apply, key, map_smul, LinearEquiv.apply_symm_apply]
  have h := LinearMap.congr_fun (HopfAlgebra.mul_antipode_lTensor_comul (R := k) (A := H)) a
  simp only [LinearMap.comp_apply] at h
  rw [h]
  ext m
  simp [moduleRep, Algebra.linearMap_apply]

/-- The scalars of the module of a character. -/
theorem character_smul (η : H →ₐ[k] k) (r : k) (y : η.augmentationModule) :
    r • y = (show η.augmentationModule from r * (show k from y)) :=
  congrArg (fun t : k => t * (show k from y)) (η.commutes r)

/-- The element one of the module of a character. -/
def characterOne (η : H →ₐ[k] k) : η.augmentationModule :=
  (show η.augmentationModule from (1 : k))

/-- The coordinate on the module of a character. -/
def characterCoord (η : H →ₐ[k] k) : η.augmentationModule ≃ₗ[k] k where
  toFun y := (show k from y)
  invFun r := (show η.augmentationModule from r)
  map_add' _ _ := rfl
  map_smul' r y := congrArg (fun t : η.augmentationModule => (show k from t)) (character_smul η r y)

/-- A linear map between the module of a character and itself is a scalar. -/
theorem character_endo (η : H →ₐ[k] k) (f : η.augmentationModule →ₗ[k] η.augmentationModule)
    (x : η.augmentationModule) :
    f x = characterCoord η (f (characterOne η)) • x := by
  have hx : x = characterCoord η x • characterOne η := (characterCoord η).injective (by
    rw [map_smul, show characterCoord η (characterOne η) = (1 : k) from rfl, smul_eq_mul,
      mul_one])
  apply (characterCoord η).injective
  conv_lhs => rw [hx, map_smul]
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  exact mul_comm _ _

/-- The identity spans the endomorphisms of a character, over `H`. -/
def trivialEndoIso (η : H →ₐ[k] k) :
    trivialModule k H ≅ homObj k η.augmentationModule η.augmentationModule :=
  (show trivialModule k H ≃ₗ[H] homObj k η.augmentationModule η.augmentationModule from
    { toFun := fun c => trivialModuleEquiv k H c •
        (homObjEquiv (k := k) η.augmentationModule η.augmentationModule).symm LinearMap.id
      invFun := fun f => (trivialModuleEquiv k H).symm (characterCoord η
        (homObjEquiv (k := k) η.augmentationModule η.augmentationModule f (characterOne η)))
      map_add' := fun c d => by rw [map_add, add_smul]
      map_smul' := fun a c => by
        rw [trivialModuleEquiv_smul, RingHom.id_apply, smul_comm a (trivialModuleEquiv k H c),
          smul_homObj_id, smul_smul, mul_comm]
      left_inv := fun c => by
        apply (trivialModuleEquiv k H).injective
        rw [LinearEquiv.apply_symm_apply, map_smul, LinearEquiv.apply_symm_apply,
          LinearMap.smul_apply, LinearMap.id_apply, map_smul,
          show characterCoord η (characterOne η) = (1 : k) from rfl, smul_eq_mul, mul_one]
      right_inv := fun f => by
        apply (homObjEquiv (k := k) η.augmentationModule η.augmentationModule).injective
        refine LinearMap.ext fun x => ?_
        rw [map_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
          LinearMap.smul_apply, LinearMap.id_apply]
        exact (character_endo η _ x).symm }).toModuleIso

/-- **Every self-extension of a character is a class of the cohomology algebra tensored with
it.** -/
theorem exists_mapToComponent_eq (η : H →ₐ[k] k) {i : ℕ}
    (e : Ext η.augmentationModule η.augmentationModule i) :
    ∃ a : Ext (trivialModule k H) (trivialModule k H) i,
      ExtAlgebra.mapToComponent k (tensorRightFunctor k η.augmentationModule)
        (trivialTensorIso k η.augmentationModule) i a = e := by
  obtain ⟨y, rfl⟩ := extOfHomClass_surjective (k := k) i e
  let ι := trivialEndoIso η
  obtain ⟨f, hf⟩ := (Ext.mk₀_bijective _ _).2
    (extOfHomClass η.augmentationModule η.augmentationModule 0 (Ext.mk₀ ι.hom))
  have hscal : f = characterCoord η (f (characterOne η)) • 𝟙 _ := by
    ext x
    exact character_endo η (f.hom.restrictScalars k) x
  refine ⟨characterCoord η (f (characterOne η)) •
    y.comp (Ext.mk₀ ι.inv) (add_zero i), ?_⟩
  have hy : y = (y.comp (Ext.mk₀ ι.inv) (add_zero i)).comp (Ext.mk₀ ι.hom) (add_zero i) := by
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Ext.comp_mk₀_id]
  conv_rhs => rw [hy, extOfHomClass_comp, ← hf, hscal, Ext.mk₀_smul, Ext.comp_smul,
    Ext.comp_mk₀_id]
  rw [map_smul]

end GarsideBaxter.FiniteGeneration.Pointed
