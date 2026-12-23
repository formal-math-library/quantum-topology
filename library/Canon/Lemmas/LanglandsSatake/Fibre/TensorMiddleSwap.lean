/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.TensorSwap

/-!
# Exchanging the last two of three factors

`(a ⊗ q) ⊗ b ↦ (a ⊗ b) ⊗ q` is an isomorphism `(A ⊗_O Q) ⊗_O B ≅ (A ⊗_O B) ⊗_O Q` of D-modules,
natural in the three factors: on stalks it is linear over the functions and, by the Leibniz rule,
commutes with vector fields. It carries the unit of `A` to that of `A ⊗_O B` at `Q = O`.

## Main definitions

* `LanglandsSatake.tensorMiddleSwap`: the exchange.

## Main results

* `LanglandsSatake.stalkHom_operator_smul`: maps of stalks linear over functions and vector fields.
* `LanglandsSatake.stalkAb_map_tensorMiddleSwap`: the exchange on stalks.
* `LanglandsSatake.tensorMiddleSwap_naturality`, `LanglandsSatake.tensorFunctorUnit_middleSwap`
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

/-- A map of stalks that commutes with functions and with the vector fields of a chart commutes
with all operators. -/
theorem stalkHom_operator_smul {M N : SheafOfModules.{u} (differentialOperatorSheaf X)} {x : X.left}
    {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin n))
    (hxU : x ∈ U) (θ : stalkObj M.val x →+ stalkObj N.val x)
    (hc : ∀ (r : X.left.presheaf.stalk x) q,
      θ (stalkCoeff X x r • q) = stalkCoeff X x r • θ q)
    (ho : ∀ (i : Fin n) q, θ (stalkOp X hU c hxU i • q) = stalkOp X hU c hxU i • θ q)
    (P : OperatorStalk X x) (q : stalkObj M.val x) : θ (P • q) = P • θ q := by
  let Φ := stalkFrame X hU c hxU
  have hmon : ∀ (α : Fin n →₀ ℕ) q, θ (Φ.opMonomial α • q) = Φ.opMonomial α • θ q := fun α => by
    induction hd : α.degree generalizing α with
    | zero =>
      intro q
      rw [(Finsupp.degree_eq_zero_iff α).1 hd, Φ.opMonomial_zero, one_smul, one_smul]
    | succ d ih =>
      intro q
      obtain ⟨α, i, rfl⟩ := DifferentialFrame.exists_eq_add_single (α := α)
        (by rintro rfl; simp at hd)
      rw [map_add, Finsupp.degree_single] at hd
      rw [add_comm α, Φ.opMonomial_add, Φ.opMonomial_single, mul_smul, mul_smul, ← ih α (by omega)]
      exact ho i _
  induction P using Φ.operator_induction generalizing q with
  | add P Q hP hQ => rw [add_smul, add_smul, map_add, hP, hQ]
  | mono r α => rw [mul_smul, mul_smul, ← hmon]; exact hc r _

variable (A Q B : SheafOfModules.{u} (differentialOperatorSheaf X))

/-- The stalks of a triple tensor product over the functions. -/
def tensorTripleEquiv (x : X.left) :
    (StalkModule X A x ⊗[X.left.presheaf.stalk x] StalkModule X Q x) ⊗[X.left.presheaf.stalk x]
        StalkModule X B x ≃ₗ[X.left.presheaf.stalk x]
      StalkModule X (tensorOverFunctions (tensorOverFunctions A Q) B) x :=
  (TensorProduct.congr
      ({ tensorStalkEquiv A Q x with map_smul' := tensorStalkMap_smul A Q x } :
        StalkModule X A x ⊗[X.left.presheaf.stalk x] StalkModule X Q x ≃ₗ[X.left.presheaf.stalk x]
          StalkModule X (tensorOverFunctions A Q) x)
      (LinearEquiv.refl _ _)).trans
    { tensorStalkEquiv (tensorOverFunctions A Q) B x with
      map_smul' := tensorStalkMap_smul (tensorOverFunctions A Q) B x }

theorem tensorTripleEquiv_tmul (x : X.left) (a : StalkModule X A x) (q : StalkModule X Q x)
    (b : StalkModule X B x) :
    tensorTripleEquiv A Q B x ((a ⊗ₜ q) ⊗ₜ b) =
      tensorStalkMap (tensorOverFunctions A Q) B x (tensorStalkMap A Q x (a ⊗ₜ q) ⊗ₜ b) :=
  rfl

/-- The Leibniz rule for three factors. -/
theorem operatorGerm_smul_tensorTripleEquiv {U : X.left.Opens}
    {v : differentialOperatorsOn X U} (hv : IsVectorField v) {x : X.left} (hx : x ∈ U)
    (a : StalkModule X A x) (q : StalkModule X Q x) (b : StalkModule X B x) :
    operatorGerm X x hx v • (show stalkObj (tensorOverFunctions (tensorOverFunctions A Q) B).val x
        from tensorTripleEquiv A Q B x ((a ⊗ₜ q) ⊗ₜ b)) =
      tensorTripleEquiv A Q B x
        ((show StalkModule X A x from operatorGerm X x hx v • (show stalkObj A.val x from a)) ⊗ₜ q
            ⊗ₜ b +
          a ⊗ₜ (show StalkModule X Q x from operatorGerm X x hx v • (show stalkObj Q.val x from q))
            ⊗ₜ b +
          (a ⊗ₜ q) ⊗ₜ (show StalkModule X B x from
            operatorGerm X x hx v • (show stalkObj B.val x from b))) := by
  refine (operatorGerm_smul_tensorStalkMap (tensorOverFunctions A Q) B hv hx
    (tensorStalkMap A Q x (a ⊗ₜ q)) b).trans ?_
  rw [map_add (tensorTripleEquiv A Q B x), map_add (tensorTripleEquiv A Q B x), map_add]
  refine congrArg₂ (· + ·) ?_ rfl
  rw [operatorGerm_smul_tensorStalkMap A Q hv hx a q, map_add]
  exact (congrArg _ (TensorProduct.add_tmul _ _ _)).trans (map_add _ _ _)

/-- `(a ⊗ q) ⊗ b ↦ (a ⊗ b) ⊗ q` on stalks. -/
def middleSwapStalk (x : X.left) :
    stalkObj (tensorOverFunctions (tensorOverFunctions A Q) B).val x →+
      stalkObj (tensorOverFunctions (tensorOverFunctions A B) Q).val x :=
  ((tensorTripleEquiv A Q B x).symm.trans ((TensorProduct.rightComm _ _ _ _).trans
    (tensorTripleEquiv A B Q x))).toAddEquiv.toAddMonoidHom

theorem middleSwapStalk_tensorTripleEquiv (x : X.left)
    (t : (StalkModule X A x ⊗[X.left.presheaf.stalk x] StalkModule X Q x)
      ⊗[X.left.presheaf.stalk x] StalkModule X B x) :
    middleSwapStalk A Q B x (tensorTripleEquiv A Q B x t) =
      tensorTripleEquiv A B Q x (TensorProduct.rightComm _ _ _ _ t) :=
  congrArg (fun t' => tensorTripleEquiv A B Q x (TensorProduct.rightComm _ _ _ _ t'))
    ((tensorTripleEquiv A Q B x).symm_apply_apply t)

theorem middleSwapStalk_smul (x : X.left) (P : OperatorStalk X x)
    (q : stalkObj (tensorOverFunctions (tensorOverFunctions A Q) B).val x) :
    middleSwapStalk A Q B x (P • q) = P • middleSwapStalk A Q B x q := by
  obtain ⟨n, U, -, hxU, hU, ⟨c⟩⟩ := exists_coordinateChart (X := X) (U := ⊤) (x := x) trivial
  refine stalkHom_operator_smul hU c hxU _ (fun r q => ?_) (fun i q => ?_) P q
  · exact map_smul ((tensorTripleEquiv A Q B x).symm.trans ((TensorProduct.rightComm _ _ _ _).trans
      (tensorTripleEquiv A B Q x))) r q
  · obtain ⟨t, rfl⟩ := (tensorTripleEquiv A Q B x).surjective q
    induction t using TensorProduct.induction_on with
    | zero =>
      rw [map_zero]
      exact ((congrArg (middleSwapStalk A Q B x) (smul_zero (stalkOp X hU c hxU i))).trans
        (map_zero _)).trans ((congrArg (stalkOp X hU c hxU i • ·)
          (map_zero (middleSwapStalk A Q B x))).trans (smul_zero _)).symm
    | add t t' ht ht' => rw [map_add, smul_add, map_add, map_add, smul_add, ht, ht']
    | tmul w b =>
      induction w using TensorProduct.induction_on with
      | zero =>
        rw [TensorProduct.zero_tmul, map_zero]
        exact ((congrArg (middleSwapStalk A Q B x) (smul_zero (stalkOp X hU c hxU i))).trans
          (map_zero _)).trans ((congrArg (stalkOp X hU c hxU i • ·)
            (map_zero (middleSwapStalk A Q B x))).trans (smul_zero _)).symm
      | add w w' hw hw' =>
        rw [TensorProduct.add_tmul, map_add, smul_add, map_add, map_add, smul_add, hw, hw']
      | tmul a q =>
        have hv := isVectorField_op hU c i
        refine (congrArg (middleSwapStalk A Q B x)
          (operatorGerm_smul_tensorTripleEquiv A Q B hv hxU a q b)).trans ?_
        rw [middleSwapStalk_tensorTripleEquiv, middleSwapStalk_tensorTripleEquiv,
          TensorProduct.rightComm_tmul]
        refine Eq.trans ?_ (operatorGerm_smul_tensorTripleEquiv A B Q hv hxU a b q).symm
        simp only [map_add, TensorProduct.rightComm_tmul]
        abel

/-- Near each point the exchange carries the germs of a section to those of a section. -/
theorem exists_section_middleSwapStalk (x : X.left)
    (q : stalkObj (tensorOverFunctions (tensorOverFunctions A Q) B).val x) :
    ∃ (U : X.left.Opens) (hx : x ∈ U)
      (a : DSections (tensorOverFunctions (tensorOverFunctions A Q) B) U)
      (b : DSections (tensorOverFunctions (tensorOverFunctions A B) Q) U),
      moduleGerm _ U x hx a = q ∧
        ∀ y (hy : y ∈ U), moduleGerm _ U y hy b = middleSwapStalk A Q B y (moduleGerm _ U y hy a) := by
  let T := tensorOverFunctions (tensorOverFunctions A Q) B
  let T' := tensorOverFunctions (tensorOverFunctions A B) Q
  obtain ⟨t, rfl⟩ := (tensorTripleEquiv A Q B x).surjective q
  have hadd : ∀ t t' : stalkObj T.val x,
      (∃ (U : X.left.Opens) (hx : x ∈ U) (a : DSections T U) (b : DSections T' U),
        moduleGerm _ U x hx a = t ∧
          ∀ y (hy : y ∈ U), moduleGerm _ U y hy b = middleSwapStalk A Q B y (moduleGerm _ U y hy a)) →
      (∃ (U : X.left.Opens) (hx : x ∈ U) (a : DSections T U) (b : DSections T' U),
        moduleGerm _ U x hx a = t' ∧
          ∀ y (hy : y ∈ U), moduleGerm _ U y hy b = middleSwapStalk A Q B y (moduleGerm _ U y hy a)) →
      ∃ (U : X.left.Opens) (hx : x ∈ U) (a : DSections T U) (b : DSections T' U),
        moduleGerm _ U x hx a = t + t' ∧
          ∀ y (hy : y ∈ U), moduleGerm _ U y hy b =
            middleSwapStalk A Q B y (moduleGerm _ U y hy a) := by
    rintro _ _ ⟨U, hU, a, b, rfl, hb⟩ ⟨U', hU', a', b', rfl, hb'⟩
    refine ⟨U ⊓ U', ⟨hU, hU'⟩,
      restrictDSection T inf_le_left a + restrictDSection T inf_le_right a',
      restrictDSection T' inf_le_left b + restrictDSection T' inf_le_right b', ?_, fun y hy => ?_⟩
    · rw [map_add]
      exact congrArg₂ (· + ·) (DerivedTensor.moduleGerm_res inf_le_left _ a)
        (DerivedTensor.moduleGerm_res inf_le_right _ a')
    · rw [map_add, map_add, map_add]
      exact congrArg₂ (· + ·) (((DerivedTensor.moduleGerm_res inf_le_left _ b).trans
          (hb y hy.1)).trans (congrArg _ (DerivedTensor.moduleGerm_res inf_le_left hy a).symm))
        (((DerivedTensor.moduleGerm_res inf_le_right _ b').trans (hb' y hy.2)).trans
          (congrArg _ (DerivedTensor.moduleGerm_res inf_le_right hy a').symm))
  have hzero : ∃ (U : X.left.Opens) (hx : x ∈ U) (a : DSections T U) (b : DSections T' U),
      moduleGerm _ U x hx a = 0 ∧
        ∀ y (hy : y ∈ U), moduleGerm _ U y hy b = middleSwapStalk A Q B y (moduleGerm _ U y hy a) :=
    ⟨⊤, trivial, 0, 0, map_zero _, fun y _ => by rw [map_zero, map_zero, map_zero]⟩
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact hzero
  | add t t' ht ht' => rw [map_add]; exact hadd _ _ ht ht'
  | tmul w b =>
    induction w using TensorProduct.induction_on with
    | zero => rw [TensorProduct.zero_tmul, map_zero]; exact hzero
    | add w w' hw hw' => rw [TensorProduct.add_tmul, map_add]; exact hadd _ _ hw hw'
    | tmul a q =>
      obtain ⟨U₁, h₁, m₁, l, -, rfl, rfl, -⟩ := exists_two_germs A Q a q 0
      obtain ⟨U₂, h₂, n, rfl⟩ := DerivedTensor.exists_moduleGerm_eq (M := B.val) b
      let W := U₁ ⊓ U₂
      let m := restrictDSection A (inf_le_left : W ≤ U₁) m₁
      let l' := restrictDSection Q (inf_le_left : W ≤ U₁) l
      let n' := restrictDSection B (inf_le_right : W ≤ U₂) n
      have key : ∀ (A' Q' B' : SheafOfModules.{u} (differentialOperatorSheaf X)) (y : X.left)
          (hy : y ∈ W) (m : DSections A' W) (l : DSections Q' W) (n : DSections B' W),
          moduleGerm (tensorOverFunctions (tensorOverFunctions A' Q') B').val W y hy
              (sectionTensor (tensorOverFunctions A' Q') B' W (sectionTensor A' Q' W m l) n) =
            tensorTripleEquiv A' Q' B' y
              (((show StalkModule X A' y from moduleGerm A'.val W y hy m) ⊗ₜ
                (show StalkModule X Q' y from moduleGerm Q'.val W y hy l)) ⊗ₜ
                  (show StalkModule X B' y from moduleGerm B'.val W y hy n)) := fun A' Q' B' y hy m l n =>
        (tensorStalkMap_germ (tensorOverFunctions A' Q') B' hy _ n).symm.trans
          (congrArg (fun w : stalkObj (tensorOverFunctions A' Q').val y =>
            tensorStalkMap (tensorOverFunctions A' Q') B' y (w ⊗ₜ moduleGerm B'.val W y hy n))
            (tensorStalkMap_germ A' Q' hy m l).symm)
      refine ⟨W, ⟨h₁, h₂⟩, sectionTensor _ B W (sectionTensor A Q W m l') n',
        sectionTensor _ Q W (sectionTensor A B W m n') l', ?_, fun y hy => ?_⟩
      · refine (key A Q B x ⟨h₁, h₂⟩ m l' n').trans (congrArg _ ?_)
        refine congrArg₂ (fun u v => u ⊗ₜ v) (congrArg₂ (fun u v => u ⊗ₜ v) ?_ ?_) ?_
        · exact DerivedTensor.moduleGerm_res inf_le_left _ m₁
        · exact DerivedTensor.moduleGerm_res inf_le_left _ l
        · exact DerivedTensor.moduleGerm_res inf_le_right _ n
      · rw [key A Q B y hy m l' n', key A B Q y hy m n' l', middleSwapStalk_tensorTripleEquiv,
          TensorProduct.rightComm_tmul]

theorem exists_tensorMiddleSwap :
    ∃ f : ((tensorFunctor X).obj (((tensorFunctor X).obj A).obj Q)).obj B ⟶
        ((tensorFunctor X).obj (((tensorFunctor X).obj A).obj B)).obj Q,
      ∀ (U : X.left.Opens) (x : X.left) (hx : x ∈ U)
        (s : DSections (tensorOverFunctions (tensorOverFunctions A Q) B) U),
        moduleGerm _ U x hx (f.val.app (op U) s) = middleSwapStalk A Q B x
          (moduleGerm (tensorOverFunctions (tensorOverFunctions A Q) B).val U x hx s) :=
  exists_hom_of_stalkMaps (middleSwapStalk A Q B) (middleSwapStalk_smul A Q B)
    (exists_section_middleSwapStalk A Q B)

/-- **`(a ⊗ q) ⊗ b ↦ (a ⊗ b) ⊗ q`.** -/
def tensorMiddleSwap : ((tensorFunctor X).obj (((tensorFunctor X).obj A).obj Q)).obj B ⟶
    ((tensorFunctor X).obj (((tensorFunctor X).obj A).obj B)).obj Q :=
  (exists_tensorMiddleSwap A Q B).choose

/-- The exchange on stalks. -/
theorem stalkAb_map_tensorMiddleSwap (x : X.left)
    (t : (StalkModule X A x ⊗[X.left.presheaf.stalk x] StalkModule X Q x)
      ⊗[X.left.presheaf.stalk x] StalkModule X B x) :
    (stalkAb (differentialOperatorSheaf X) x).map (tensorMiddleSwap A Q B)
        (tensorTripleEquiv A Q B x t) =
      tensorTripleEquiv A B Q x (TensorProduct.rightComm _ _ _ _ t) := by
  obtain ⟨U, hx, s, hs⟩ := DerivedTensor.exists_moduleGerm_eq
    (M := (tensorOverFunctions (tensorOverFunctions A Q) B).val) (tensorTripleEquiv A Q B x t)
  rw [← middleSwapStalk_tensorTripleEquiv, ← hs]
  exact (TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx
    ((PresheafOfModules.toPresheaf _).map (tensorMiddleSwap A Q B).val) s).trans
      ((exists_tensorMiddleSwap A Q B).choose_spec U x hx s)

/-- The exchange is involutive. -/
theorem tensorMiddleSwap_tensorMiddleSwap :
    tensorMiddleSwap A Q B ≫ tensorMiddleSwap A B Q = 𝟙 _ :=
  hom_ext_stalkAb fun x => ConcreteCategory.hom_ext _ _ fun q => by
    obtain ⟨t, rfl⟩ := (tensorTripleEquiv A Q B x).surjective q
    rw [Functor.map_comp, CategoryTheory.Functor.map_id]
    refine (congrArg _ (stalkAb_map_tensorMiddleSwap A Q B x t)).trans
      ((stalkAb_map_tensorMiddleSwap A B Q x _).trans ?_)
    rw [← TensorProduct.rightComm_symm, LinearEquiv.symm_apply_apply]
    rfl

instance isIso_tensorMiddleSwap : IsIso (tensorMiddleSwap A Q B) :=
  ⟨tensorMiddleSwap A B Q, tensorMiddleSwap_tensorMiddleSwap A Q B,
    tensorMiddleSwap_tensorMiddleSwap A B Q⟩

variable {A Q B} {A' Q' B' : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- The maps of the three factors on stalks. -/
theorem stalkAb_map_tensorTriple (α : A ⟶ A') (β : Q ⟶ Q') (γ : B ⟶ B') (x : X.left)
    (t : (StalkModule X A x ⊗[X.left.presheaf.stalk x] StalkModule X Q x)
      ⊗[X.left.presheaf.stalk x] StalkModule X B x) :
    (stalkAb (differentialOperatorSheaf X) x).map
        (((tensorFunctor X).map (((tensorFunctor X).map α).app Q ≫
            ((tensorFunctor X).obj A').map β)).app B ≫
          ((tensorFunctor X).obj (((tensorFunctor X).obj A').obj Q')).map γ)
        (tensorTripleEquiv A Q B x t) =
      tensorTripleEquiv A' Q' B' x (TensorProduct.map (TensorProduct.map (stalkLinearMap α x)
        (stalkLinearMap β x)) (stalkLinearMap γ x) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul w b =>
    refine (tensorStalkEquiv_map (((tensorFunctor X).map α).app Q ≫ ((tensorFunctor X).obj A').map β)
      γ x ((show StalkModule X (((tensorFunctor X).obj A).obj Q) x from tensorStalkEquiv A Q x w)
        ⊗ₜ b)).trans ?_
    change _ = tensorStalkEquiv (((tensorFunctor X).obj A').obj Q') B' x
      ((show StalkModule X (((tensorFunctor X).obj A').obj Q') x from tensorStalkEquiv A' Q' x
        (TensorProduct.map (stalkLinearMap α x) (stalkLinearMap β x) w)) ⊗ₜ stalkLinearMap γ x b)
    rw [TensorProduct.map_tmul]
    exact congrArg (fun u : StalkModule X (((tensorFunctor X).obj A').obj Q') x =>
      tensorStalkEquiv (((tensorFunctor X).obj A').obj Q') B' x (u ⊗ₜ stalkLinearMap γ x b))
      (tensorStalkEquiv_map α β x w)

/-- **The exchange is natural.** -/
theorem tensorMiddleSwap_naturality (α : A ⟶ A') (β : Q ⟶ Q') (γ : B ⟶ B') :
    (((tensorFunctor X).map (((tensorFunctor X).map α).app Q ≫
          ((tensorFunctor X).obj A').map β)).app B ≫
        ((tensorFunctor X).obj (((tensorFunctor X).obj A').obj Q')).map γ) ≫
      tensorMiddleSwap A' Q' B' =
    tensorMiddleSwap A Q B ≫
      (((tensorFunctor X).map (((tensorFunctor X).map α).app B ≫
          ((tensorFunctor X).obj A').map γ)).app Q ≫
        ((tensorFunctor X).obj (((tensorFunctor X).obj A').obj B')).map β) :=
  hom_ext_stalkAb fun x => ConcreteCategory.hom_ext _ _ fun q => by
    obtain ⟨t, rfl⟩ := (tensorTripleEquiv A Q B x).surjective q
    rw [Functor.map_comp _ _ (tensorMiddleSwap A' Q' B'),
      Functor.map_comp _ (tensorMiddleSwap A Q B)]
    refine ((congrArg _ (stalkAb_map_tensorTriple α β γ x t)).trans
      (stalkAb_map_tensorMiddleSwap A' Q' B' x _)).trans ?_
    refine Eq.trans ?_ ((congrArg _ (stalkAb_map_tensorMiddleSwap A Q B x t)).trans
      (stalkAb_map_tensorTriple α γ β x _)).symm
    refine congrArg _ ?_
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add t t' ht ht' => simp only [map_add, ht, ht']
    | tmul w b =>
      induction w using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.zero_tmul, map_zero]
      | add w w' hw hw' => simp only [TensorProduct.add_tmul, map_add, hw, hw']
      | tmul a q => simp only [TensorProduct.map_tmul, TensorProduct.rightComm_tmul]

/-- **The exchange carries the unit of `A` to that of `A ⊗ B`.** -/
theorem tensorFunctorUnit_middleSwap :
    ((tensorFunctor X).map (tensorFunctorUnitHom A)).app B ≫
        tensorMiddleSwap A (structureModule X) B =
      tensorFunctorUnitHom (((tensorFunctor X).obj A).obj B) :=
  hom_ext_stalkAb fun x => ConcreteCategory.hom_ext _ _ fun q => by
    obtain ⟨t, rfl⟩ := (tensorStalkEquiv A B x).surjective q
    rw [Functor.map_comp]
    refine (congrArg _ (tensorStalkEquiv_map_left (tensorFunctorUnitHom A) B x t)).trans ?_
    refine Eq.trans ?_ (stalkAb_map_tensorFunctorUnit _ x _).symm
    induction t using TensorProduct.induction_on with
    | zero =>
      simp only [map_zero]
      exact (map_zero ((stalkAb (differentialOperatorSheaf X) x).map _).hom).trans
        ((congrArg _ (TensorProduct.zero_tmul _ _)).trans (map_zero _)).symm
    | add t t' ht ht' =>
      simp only [map_add]
      exact (map_add ((stalkAb (differentialOperatorSheaf X) x).map _).hom _ _).trans
        ((congrArg₂ (· + ·) ht ht').trans
          ((congrArg _ (TensorProduct.add_tmul _ _ _)).trans (map_add _ _ _)).symm)
    | tmul a b =>
      rw [LinearMap.rTensor_tmul]
      refine (congrArg (fun u => (stalkAb (differentialOperatorSheaf X) x).map
        (tensorMiddleSwap A (structureModule X) B) (tensorStalkEquiv _ B x (u ⊗ₜ b)))
          (stalkAb_map_tensorFunctorUnit A x a)).trans ?_
      exact stalkAb_map_tensorMiddleSwap A (structureModule X) B x ((a ⊗ₜ stalkOne X x) ⊗ₜ b)

end LanglandsSatake

end
