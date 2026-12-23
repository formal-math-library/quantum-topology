/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.TensorUnit

/-!
# The symmetry of the tensor product over the functions

`m ⊗ n ↦ n ⊗ m` is an isomorphism `M ⊗_O N ≅ N ⊗_O M` of D-modules, natural in both: on stalks
it commutes with functions and, by the Leibniz rule, with vector fields. It fixes the unit of the
functions.

## Main definitions

* `LanglandsSatake.tensorSwap`: the symmetry.

## Main results

* `LanglandsSatake.stalkAb_map_tensorSwap`: its stalks.
* `LanglandsSatake.tensorSwap_naturality_left`, `LanglandsSatake.tensorSwap_naturality_right`
* `LanglandsSatake.tensorFunctorUnit_comp_tensorSwap`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement SheafOfModules
open scoped TensorProduct

open ClassicalLanglands.DerivedTensor (stalkObj moduleGerm)

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra stalkFunctionModule

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  (M N : SheafOfModules.{u} (differentialOperatorSheaf X))

/-- `a ⊗ b ↦ b ⊗ a` on the stalks of the tensor products. -/
def swapStalk (x : X.left) :
    stalkObj (tensorOverFunctions M N).val x →+ stalkObj (tensorOverFunctions N M).val x :=
  ((tensorStalkMap N M x).comp (TensorProduct.comm _ _ _).toLinearMap.toAddMonoidHom).comp
    (AddEquiv.ofBijective _ (bijective_tensorStalkMap M N x)).symm.toAddMonoidHom

theorem swapStalk_tensorStalkMap (x : X.left) (t : StalkProduct M N x) :
    swapStalk M N x (tensorStalkMap M N x t) =
      tensorStalkMap N M x (TensorProduct.comm _ _ _ t) :=
  congrArg (fun q => tensorStalkMap N M x (TensorProduct.comm _ _ _ q))
    ((AddEquiv.ofBijective _ (bijective_tensorStalkMap M N x)).symm_apply_apply t)

theorem swapStalk_tmul (x : X.left) (a : stalkObj M.val x) (b : stalkObj N.val x) :
    swapStalk M N x (tensorStalkMap M N x (a ⊗ₜ b)) = tensorStalkMap N M x (b ⊗ₜ a) :=
  swapStalk_tensorStalkMap M N x (a ⊗ₜ b)

/-- The exchange of stalks is linear over the operators. -/
theorem swapStalk_smul (x : X.left) (P : OperatorStalk X x)
    (q : stalkObj (tensorOverFunctions M N).val x) :
    swapStalk M N x (P • q) = P • swapStalk M N x q := by
  obtain ⟨n, U, -, hxU, hU, ⟨c⟩⟩ := exists_coordinateChart (X := X) (U := ⊤) (x := x) trivial
  have hc : ∀ (r : X.left.presheaf.stalk x) (q : stalkObj (tensorOverFunctions M N).val x),
      swapStalk M N x (stalkCoeff X x r • q) = stalkCoeff X x r • swapStalk M N x q := fun r q => by
    obtain ⟨t, rfl⟩ := (bijective_tensorStalkMap M N x).2 q
    rw [← tensorStalkMap_smul, swapStalk_tensorStalkMap, swapStalk_tensorStalkMap, map_smul,
      tensorStalkMap_smul]
  have ho : ∀ (i : Fin n) (q : stalkObj (tensorOverFunctions M N).val x),
      swapStalk M N x (stalkOp X hU c hxU i • q) =
        stalkOp X hU c hxU i • swapStalk M N x q := fun i q => by
    obtain ⟨t, rfl⟩ := (bijective_tensorStalkMap M N x).2 q
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, smul_zero]
    | add t t' ht ht' => simp only [map_add, smul_add, ht, ht']
    | tmul a b =>
      have h₁ := operatorGerm_smul_tensorStalkMap M N (isVectorField_op hU c i) hxU a b
      have h₂ := operatorGerm_smul_tensorStalkMap N M (isVectorField_op hU c i) hxU b a
      rw [swapStalk_tmul]
      refine (congrArg (swapStalk M N x) h₁).trans (Eq.trans ?_ h₂.symm)
      rw [map_add, map_add, swapStalk_tmul, swapStalk_tmul, map_add, add_comm]
  let Φ := stalkFrame X hU c hxU
  have hmon : ∀ (α : Fin n →₀ ℕ) (q : stalkObj (tensorOverFunctions M N).val x),
      swapStalk M N x (Φ.opMonomial α • q) = Φ.opMonomial α • swapStalk M N x q := fun α => by
    induction hd : α.degree generalizing α with
    | zero =>
      intro q
      rw [(Finsupp.degree_eq_zero_iff α).1 hd, Φ.opMonomial_zero, one_smul, one_smul]
    | succ d ih =>
      intro q
      obtain ⟨α, i, rfl⟩ := DifferentialFrame.exists_eq_add_single (α := α)
        (by rintro rfl; simp at hd)
      rw [map_add, Finsupp.degree_single] at hd
      rw [add_comm α, Φ.opMonomial_add, Φ.opMonomial_single, mul_smul, mul_smul,
        ← ih α (by omega)]
      exact ho i _
  induction P using Φ.operator_induction generalizing q with
  | add P Q hP hQ => rw [add_smul, add_smul, map_add, hP, hQ]
  | mono r α => rw [mul_smul, mul_smul, ← hmon]; exact hc r _

/-- Near each point the exchange carries the germs of a section to those of a section. -/
theorem exists_section_swapStalk (x : X.left) (q : stalkObj (tensorOverFunctions M N).val x) :
    ∃ (U : X.left.Opens) (hx : x ∈ U) (a : DSections (tensorOverFunctions M N) U)
      (b : DSections (tensorOverFunctions N M) U), moduleGerm _ U x hx a = q ∧
        ∀ y (hy : y ∈ U), moduleGerm _ U y hy b = swapStalk M N y (moduleGerm _ U y hy a) := by
  let T := tensorOverFunctions M N
  let T' := tensorOverFunctions N M
  obtain ⟨t, rfl⟩ := (bijective_tensorStalkMap M N x).2 q
  induction t using TensorProduct.induction_on with
  | zero =>
    exact ⟨⊤, trivial, 0, 0, (map_zero _).trans (map_zero _).symm, fun y _ => by
      rw [map_zero, map_zero, map_zero]⟩
  | add t t' ht ht' =>
    obtain ⟨U, hU, a, b, ha, hb⟩ := ht
    obtain ⟨U', hU', a', b', ha', hb'⟩ := ht'
    refine ⟨U ⊓ U', ⟨hU, hU'⟩,
      restrictDSection T inf_le_left a + restrictDSection T inf_le_right a',
      restrictDSection T' inf_le_left b + restrictDSection T' inf_le_right b', ?_,
      fun y hy => ?_⟩
    · rw [map_add, map_add]
      exact congrArg₂ (· + ·) ((DerivedTensor.moduleGerm_res inf_le_left _ a).trans ha)
        ((DerivedTensor.moduleGerm_res inf_le_right _ a').trans ha')
    · rw [map_add, map_add, map_add]
      exact congrArg₂ (· + ·) (((DerivedTensor.moduleGerm_res inf_le_left _ b).trans
          (hb y hy.1)).trans (congrArg _ (DerivedTensor.moduleGerm_res inf_le_left hy a).symm))
        (((DerivedTensor.moduleGerm_res inf_le_right _ b').trans (hb' y hy.2)).trans
          (congrArg _ (DerivedTensor.moduleGerm_res inf_le_right hy a').symm))
  | tmul a b =>
    obtain ⟨U, hU, m, n, -, rfl, rfl, -⟩ := exists_two_germs M N a b 0
    refine ⟨U, hU, sectionTensor M N U m n, sectionTensor N M U n m,
      (tensorStalkMap_germ M N hU m n).symm, fun y hy => ?_⟩
    rw [← tensorStalkMap_germ N M hy n m, ← tensorStalkMap_germ M N hy m n, swapStalk_tmul]

theorem exists_tensorSwap : ∃ f : ((tensorFunctor X).obj M).obj N ⟶ ((tensorFunctor X).obj N).obj M,
    ∀ (U : X.left.Opens) (x : X.left) (hx : x ∈ U) (s : DSections (tensorOverFunctions M N) U),
      moduleGerm _ U x hx (f.val.app (op U) s) =
        swapStalk M N x (moduleGerm (tensorOverFunctions M N).val U x hx s) :=
  exists_hom_of_stalkMaps (swapStalk M N) (swapStalk_smul M N) (exists_section_swapStalk M N)

/-- **`m ⊗ n ↦ n ⊗ m`.** -/
def tensorSwap : ((tensorFunctor X).obj M).obj N ⟶ ((tensorFunctor X).obj N).obj M :=
  (exists_tensorSwap M N).choose

/-- The symmetry on stalks. -/
theorem stalkAb_map_tensorSwap (x : X.left)
    (t : StalkModule X M x ⊗[X.left.presheaf.stalk x] StalkModule X N x) :
    (stalkAb (differentialOperatorSheaf X) x).map (tensorSwap M N) (tensorStalkEquiv M N x t) =
      tensorStalkEquiv N M x (TensorProduct.comm _ _ _ t) := by
  obtain ⟨U, hx, s, hs⟩ := DerivedTensor.exists_moduleGerm_eq
    (M := (tensorOverFunctions M N).val) (tensorStalkMap M N x t)
  change (stalkAb (differentialOperatorSheaf X) x).map (tensorSwap M N) (tensorStalkMap M N x t) =
    tensorStalkMap N M x _
  rw [← swapStalk_tensorStalkMap, ← hs]
  exact (TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx
    ((PresheafOfModules.toPresheaf _).map (tensorSwap M N).val) s).trans
      ((exists_tensorSwap M N).choose_spec U x hx s)

/-- The symmetry is involutive. -/
@[reassoc (attr := simp)]
theorem tensorSwap_tensorSwap : tensorSwap M N ≫ tensorSwap N M = 𝟙 _ :=
  hom_ext_stalkAb fun x => ConcreteCategory.hom_ext _ _ fun q => by
    obtain ⟨t, rfl⟩ := (tensorStalkEquiv M N x).surjective q
    rw [Functor.map_comp, CategoryTheory.Functor.map_id]
    refine (congrArg _ (stalkAb_map_tensorSwap M N x t)).trans
      ((stalkAb_map_tensorSwap N M x _).trans ?_)
    rw [← LinearEquiv.trans_apply, TensorProduct.comm_trans_comm, LinearEquiv.refl_apply]
    rfl

instance isIso_tensorSwap : IsIso (tensorSwap M N) :=
  ⟨tensorSwap N M, tensorSwap_tensorSwap M N, tensorSwap_tensorSwap N M⟩

variable {M N} {M' : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- The symmetry is natural in the first factor. -/
@[reassoc]
theorem tensorSwap_naturality_left (φ : M ⟶ M') (N : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    ((tensorFunctor X).map φ).app N ≫ tensorSwap M' N =
      tensorSwap M N ≫ ((tensorFunctor X).obj N).map φ :=
  hom_ext_stalkAb fun x => ConcreteCategory.hom_ext _ _ fun q => by
    obtain ⟨t, rfl⟩ := (tensorStalkEquiv M N x).surjective q
    rw [Functor.map_comp, Functor.map_comp]
    refine (congrArg _ (tensorStalkEquiv_map_left φ N x t)).trans
      ((stalkAb_map_tensorSwap M' N x _).trans ?_)
    refine Eq.trans ?_ ((congrArg _ (stalkAb_map_tensorSwap M N x t)).trans
      (tensorStalkEquiv_map_right N φ x _)).symm
    exact congrArg _ (TensorProduct.map_comm LinearMap.id (stalkLinearMap φ x) t).symm

/-- The symmetry is natural in the second factor. -/
@[reassoc]
theorem tensorSwap_naturality_right (N : SheafOfModules.{u} (differentialOperatorSheaf X))
    (φ : M ⟶ M') :
    ((tensorFunctor X).obj N).map φ ≫ tensorSwap N M' =
      tensorSwap N M ≫ ((tensorFunctor X).map φ).app N := by
  rw [← cancel_epi (tensorSwap M N), ← tensorSwap_naturality_left_assoc, tensorSwap_tensorSwap,
    tensorSwap_tensorSwap_assoc, Category.comp_id]

/-- The symmetry fixes the unit at the functions. -/
@[reassoc]
theorem tensorFunctorUnit_comp_tensorSwap :
    (tensorFunctorUnit (X := X)).hom.app (structureModule X) ≫
        tensorSwap (structureModule X) (structureModule X) =
      (tensorFunctorUnit (X := X)).hom.app (structureModule X) :=
  hom_ext_stalkAb fun x => ConcreteCategory.hom_ext _ _ fun t => by
    rw [Functor.map_comp]
    refine (congrArg _ (stalkAb_map_tensorFunctorUnit (structureModule X) x t)).trans ?_
    refine ((stalkAb_map_tensorSwap _ _ x _).trans ?_).trans
      (stalkAb_map_tensorFunctorUnit (structureModule X) x t).symm
    obtain ⟨r, rfl⟩ : ∃ r, stalkStructureEquiv X x r = t := (stalkStructureEquiv X x).surjective t
    refine congrArg _ ?_
    change TensorProduct.comm _ _ _ ((r • stalkOne X x) ⊗ₜ stalkOne X x) =
      (r • stalkOne X x) ⊗ₜ stalkOne X x
    rw [TensorProduct.comm_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul']

end LanglandsSatake

end
