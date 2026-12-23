import Canon.ClassicalLanglands.DModule.ExternalProduct
import Canon.Lemmas.ClassicalLanglands.SixOperations.TensorPreservationExternalStalk
import Canon.Lemmas.ClassicalLanglands.SixOperations.TensorPreservationModules
import Canon.Lemmas.ClassicalLanglands.SixOperations.TensorPreservationPairing
import Canon.Lemmas.LanglandsSatake.ExteriorProduct.TensorStalkNatural
import Canon.Lemmas.LanglandsSatake.ExternalProduct.TensorModules

/-!
# The pairing of two D-modules by a bidifferential operator

Each bidifferential operator `Φ` on an open pairs the sections `m` and `n` of two D-modules to the
class `Φ ⊗ (m, n)` in their tensor product over the functions. An operator in one argument of `Φ`
acts on the section there, and the pairing commutes with restriction and with maps of modules.

## Main definitions

* `LanglandsSatake.operatorPairing`: `(m, n) ↦ Φ ⊗ (m, n)`.

## Main results

* `LanglandsSatake.operatorPairing_precomp`: `Φ (P ⊗ Q) ⊗ (m, n) = Φ ⊗ (P m, Q n)`.
* `LanglandsSatake.operatorPairing_restrict`, `LanglandsSatake.operatorPairing_map`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  HomologicalComplex ClassicalLanglands TensorProduct

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {M N : SheafOfModules.{u} (differentialOperatorSheaf X)} {U V : X.left.Opens}

/-- A section of a module as one of its complex in degree zero. -/
def complexSection (m : DSections M U) :
    (linearSections X U).obj (((single _ (ComplexShape.up ℤ) 0).obj M).X 0) :=
  ((singleObjXSelf (ComplexShape.up ℤ) 0 M).inv.val.app (op U)).hom m

/-- Two sections as one of the tensor product of the modules over the base field. -/
def sectionPair (m : DSections M U) (n : DSections N U) :
    (externalModuleOfPair M N).val.obj (op U) :=
  externalPairSection (singlePair M N).1 (singlePair M N).2 U
    (complexSection m ⊗ₜ[k] complexSection n)

/-- The class of a bidifferential operator tensored with two sections. -/
def operatorPairing (Φ : Bidifferential X U) (m : DSections M U) (n : DSections N U) :
    DSections ((bidifferentialBimodule X).sheafTensorOnSheaves.obj (externalModuleOfPair M N)) U :=
  toSheafTensor (externalModuleOfPair M N).val U
    ((bidifferentialBimodule X).tmul (U := U) ⟨U, le_rfl⟩ (bimoduleSection Φ) (sectionPair m n))

theorem operatorPairing_add (Φ Ψ : Bidifferential X U) (m : DSections M U) (n : DSections N U) :
    operatorPairing (Φ + Ψ) m n = operatorPairing Φ m n + operatorPairing Ψ m n := by
  refine Eq.trans (congrArg (toSheafTensor (externalModuleOfPair M N).val U) ?_) (map_add _ _ _)
  refine Eq.trans ?_ ((bidifferentialBimodule X).add_tmul _ _ _ _)
  exact congrArg (fun t => (bidifferentialBimodule X).tmul (U := U) ⟨U, le_rfl⟩ t (sectionPair m n))
    (map_add ((toBidifferentialSheaf X).app (op U)).hom Φ Ψ)

theorem operatorPairing_zero (m : DSections M U) (n : DSections N U) :
    operatorPairing (0 : Bidifferential X U) m n = 0 :=
  left_eq_add.1 ((congrArg (operatorPairing · m n) (add_zero 0).symm).trans
    (operatorPairing_add 0 0 m n))

/-- An operator acts on a section of the complex. -/
theorem complexSection_smul (P : differentialOperatorsOn X U) (m : DSections M U) :
    complexSection (operatorSMul M P m) =
      (linearOperator (show (differentialOperatorSheaf X).obj.obj (op U) from P)).app _
        (complexSection m) :=
  map_smul ((singleObjXSelf (ComplexShape.up ℤ) 0 M).inv.val.app (op U)).hom
    (show (differentialOperatorSheaf X).obj.obj (op U) from P) (show M.val.obj (op U) from m)

/-- A pair of operators acts on a pair of sections. -/
theorem sectionPair_smul (P Q : differentialOperatorsOn X U) (m : DSections M U)
    (n : DSections N U) :
    (show (biOperatorSheaf X).obj.obj (op U) from (toBiOperatorSheaf X).app (op U) (P ⊗ₜ[k] Q)) •
        sectionPair m n = sectionPair (operatorSMul M P m) (operatorSMul N Q n) := by
  let K := (singlePair M N).1
  let L := (singlePair M N).2
  refine (externalPairSection_action K L (P ⊗ₜ[k] Q) (complexSection m ⊗ₜ[k] complexSection n) _
    (pairSummand_pairOperator K L P Q _).symm).symm.trans (congrArg (externalPairSection K L U) ?_)
  rw [complexSection_smul, complexSection_smul]
  rfl

/-- **Operators in the arguments of a bidifferential operator act on the sections.** -/
theorem operatorPairing_precomp (Φ : Bidifferential X U) (P Q : differentialOperatorsOn X U)
    (m : DSections M U) (n : DSections N U) :
    operatorPairing (bidifferentialPrecomp U (P ⊗ₜ[k] Q) Φ) m n =
      operatorPairing Φ (operatorSMul M P m) (operatorSMul N Q n) := by
  refine congrArg (toSheafTensor (externalModuleOfPair M N).val U) ?_
  rw [← act_bimoduleSection, ← sectionPair_smul]
  exact (bidifferentialBimodule X).act_tmul (⟨U, le_rfl⟩ : RelativeBimodule.Nhds _ U) _ _ _

/-- The pairing commutes with restriction. -/
theorem operatorPairing_restrict (h : V ≤ U) (Φ : Bidifferential X U) (m : DSections M U)
    (n : DSections N U) :
    restrictDSection _ h (operatorPairing Φ m n) =
      operatorPairing (restrictBidifferential h Φ) (restrictDSection M h m)
        (restrictDSection N h n) := by
  let T := bidifferentialBimodule X
  let P := (externalModuleOfPair M N).val
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 (differentialOperatorSheaf X).obj)
  have hc : ∀ {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (m : DSections M U),
      complexSection (restrictDSection M h m) = (linearRestrict h).app _ (complexSection m) :=
    fun {M} m => PresheafOfModules.naturality_apply
      (singleObjXSelf (ComplexShape.up ℤ) 0 M).inv.val (homOfLE h).op m
  have hp : sectionPair (restrictDSection M h m) (restrictDSection N h n) =
      P.map (homOfLE h).op (sectionPair m n) := by
    refine Eq.trans (congrArg (externalPairSection (singlePair M N).1 (singlePair M N).2 V) ?_)
      (externalPairSection_restrict (singlePair M N).1 (singlePair M N).2 h
        (complexSection m ⊗ₜ[k] complexSection n))
    rw [hc, hc]
    rfl
  refine (PresheafOfModules.naturality_apply (adj.unit.app (T.tensor.obj P))
    (homOfLE h).op (T.tmul (M := P) (⟨U, le_rfl⟩ : RelativeBimodule.Nhds _ U)
      (bimoduleSection Φ) (sectionPair m n))).symm.trans ?_
  refine congrArg ((adj.unit.app (T.tensor.obj P)).app (op V)) ?_
  refine (T.restrict_tmul (M := P) (homOfLE h)
    (⟨U, le_rfl⟩ : RelativeBimodule.Nhds _ U) _ _).trans ?_
  rw [hp]
  refine Eq.trans ?_ (congrArg (fun t => T.tmul (M := P) (⟨V, le_rfl⟩ : RelativeBimodule.Nhds _ V) t
    (P.map (homOfLE h).op (sectionPair m n)))
      (ConcreteCategory.congr_hom ((toBidifferentialSheaf X).naturality (homOfLE h).op) Φ).symm)
  exact (T.tmul_map (M := P) (V := RelativeBimodule.nhdsMap (homOfLE h)
    (⟨U, le_rfl⟩ : RelativeBimodule.Nhds _ U))
    (V' := ⟨V, le_rfl⟩) (homOfLE h) _ _).symm

variable {M' N' : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- **The pairing commutes with maps of modules**, each in its own factor. -/
theorem operatorPairing_map (φ : M ⟶ M') (ψ : N ⟶ N') (Φ : Bidifferential X U) (m : DSections M U)
    (n : DSections N U) :
    ((tensorModules X).map ((φ, ψ) : (M, N) ⟶ (M', N'))).val.app (op U) (operatorPairing Φ m n) =
      operatorPairing Φ (φ.val.app (op U) m) (ψ.val.app (op U) n) := by
  let T := bidifferentialBimodule X
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 (differentialOperatorSheaf X).obj)
  let S := single (SheafOfModules.{u} (differentialOperatorSheaf X)) (ComplexShape.up ℤ) 0
  let g := ((externalTensor X).map
    (show (S.obj M, S.obj N) ⟶ (S.obj M', S.obj N') from (S.map φ, S.map ψ))).f 0
  have hc : ∀ {A B : SheafOfModules.{u} (differentialOperatorSheaf X)} (f : A ⟶ B)
      (a : DSections A U), ((S.map f).f 0).val.app (op U) (complexSection a) =
        complexSection (f.val.app (op U) a) := fun {A B} f a => by
    have h : (singleObjXSelf (ComplexShape.up ℤ) 0 A).inv ≫ (S.map f).f 0 =
        f ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 B).inv := by
      rw [single_map_f_self]; simp
    exact congrArg (fun r => r.val.app (op U) a) h
  have hp : g.val.app (op U) (sectionPair m n) =
      sectionPair (φ.val.app (op U) m) (ψ.val.app (op U) n) := by
    refine (externalPairSection_map (S.map φ) (S.map ψ) (complexSection m)
      (complexSection n)).trans ?_
    rw [hc, hc]
    rfl
  change (T.sheafTensorOnSheaves.map g).val.app (op U) (operatorPairing Φ m n) = _
  refine Eq.trans ?_ (congrArg (fun p => toSheafTensor (externalModuleOfPair M' N').val U
    (T.tmul (U := U) ⟨U, le_rfl⟩ (bimoduleSection Φ) p)) hp)
  refine Eq.trans ?_ (congrArg ((adj.unit.app (T.tensor.obj _)).app (op U))
    (T.tensorMapApp_tmul g.val (⟨U, le_rfl⟩ : RelativeBimodule.Nhds _ U) _ _))
  exact (congrArg (fun α => α.app (op U) (T.tmul (M := (externalModuleOfPair M N).val)
    (⟨U, le_rfl⟩ : RelativeBimodule.Nhds _ U) (bimoduleSection Φ) (sectionPair m n)))
      (adj.unit.naturality (T.tensor.map g.val))).symm

end LanglandsSatake

end
