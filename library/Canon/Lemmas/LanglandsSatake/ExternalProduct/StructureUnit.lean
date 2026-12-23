import Canon.Lemmas.LanglandsSatake.ExternalProduct.AsTensor
import Canon.Lemmas.LanglandsSatake.Fibre.TensorUnit
import Canon.Lemmas.LanglandsSatake.Pinning.TransferPullbackStalk
import Canon.Lemmas.LanglandsSatake.SmoothProduct
import Canon.Lemmas.LanglandsStatement.LatticeAmbientSmooth

/-!
# External products with the functions

The external product `M ⊠ O` is the inverse image of `M` along the projection: the pairing of `m`
with a function `b` goes to the pullback of `b` times `1 ⊗ m`.

## Main definitions

* `LanglandsSatake.externalProductStructureIso`: `M ⊠ O ≅ fst^* M`.

## Main results

* `LanglandsSatake.externalProductStructureIso_hom_externalPairing`: its values on the pairing.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  HomologicalComplex ClassicalLanglands LanglandsStatement TensorProduct

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k]

section Natural

variable {Z : Over (Spec (CommRingCat.of k))}
  {M M' N N' : SheafOfModules.{u} (differentialOperatorSheaf Z)}

theorem singleSection_map (φ : M ⟶ M') {W : Z.left.Opens} (m : DSections M W) :
    singleSection M' W (φ.val.app (op W) m) =
      (((single _ (ComplexShape.up ℤ) 0).map φ).f 0).val.app (op W) (singleSection M W m) := by
  have e : φ ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 M').inv =
      (singleObjXSelf (ComplexShape.up ℤ) 0 M).inv ≫
        ((single _ (ComplexShape.up ℤ) 0).map φ).f 0 := by
    rw [single_map_f_self]; simp
  exact congrArg (fun g => g.val.app (op W) m) e

/-- A natural pairing of sections of pairs of complexes followed by a natural map, on two maps of
modules in degree zero, for any functor equal to the composite. -/
theorem map_apply_of_eq_comp
    (Ψ : OperatorComplex Z × OperatorComplex Z ⥤
      CochainComplex (SheafOfModules.{u} (biOperatorSheaf Z)) ℤ)
    (G : SheafOfModules.{u} (biOperatorSheaf Z) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Z))
    {F : SheafOfModules.{u} (differentialOperatorSheaf Z) ×
      SheafOfModules.{u} (differentialOperatorSheaf Z) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Z)}
    (hF : F = (single _ (ComplexShape.up ℤ) 0).prod (single _ (ComplexShape.up ℤ) 0) ⋙ Ψ ⋙
      HomologicalComplex.eval _ (ComplexShape.up ℤ) 0 ⋙ G) {W : Z.left.Opens}
    (e : ∀ K L : OperatorComplex Z, sectionsPair K L W →+ ((Ψ.obj (K, L)).X 0).val.obj (op W))
    (t : ∀ A : SheafOfModules.{u} (biOperatorSheaf Z),
      A.val.obj (op W) →+ (G.obj A).val.obj (op W))
    (ht : ∀ {A A' : SheafOfModules.{u} (biOperatorSheaf Z)} (h : A ⟶ A') (a : A.val.obj (op W)),
      (G.map h).val.app (op W) (t A a) = t A' (h.val.app (op W) a))
    (he : ∀ {K K' L L' : OperatorComplex Z} (α : K ⟶ K') (β : L ⟶ L') (a : DSections (K.X 0) W)
      (b : DSections (L.X 0) W),
      ((Ψ.map (show (K, L) ⟶ (K', L') from (α, β))).f 0).val.app (op W)
          (e K L ((show (linearSections Z W).obj (K.X 0) from a) ⊗ₜ[k]
            (show (linearSections Z W).obj (L.X 0) from b))) =
        e K' L' ((show (linearSections Z W).obj (K'.X 0) from (α.f 0).val.app (op W) a) ⊗ₜ[k]
          (show (linearSections Z W).obj (L'.X 0) from (β.f 0).val.app (op W) b)))
    (φ : M ⟶ M') (ψ : N ⟶ N') (m : DSections M W) (n : DSections N W)
    {x : (F.obj (M, N)).val.obj (op W)} {y : (F.obj (M', N')).val.obj (op W)}
    (hx : HEq x (t ((Ψ.obj (singlePair M N)).X 0) (e (singlePair M N).1 (singlePair M N).2
      (singleSection M W m ⊗ₜ[k] singleSection N W n))))
    (hy : HEq y (t ((Ψ.obj (singlePair M' N')).X 0) (e (singlePair M' N').1 (singlePair M' N').2
      (singleSection M' W (φ.val.app (op W) m) ⊗ₜ[k]
        singleSection N' W (ψ.val.app (op W) n))))) :
    (F.map ((φ, ψ) : (M, N) ⟶ (M', N'))).val.app (op W) x = y := by
  subst hF
  cases eq_of_heq hx
  cases eq_of_heq hy
  rw [singleSection_map, singleSection_map]
  exact (ht _ _).trans (congrArg (t _) (he _ _ _ _))

/-- The tensor product of two maps on tensors of sections. -/
theorem tensorModules_map_sectionTensor (φ : M ⟶ M') (ψ : N ⟶ N') {W : Z.left.Opens}
    (m : DSections M W) (n : DSections N W) :
    ((tensorModules Z).map ((φ, ψ) : (M, N) ⟶ (M', N'))).val.app (op W)
        (sectionTensor M N W m n) =
      sectionTensor M' N' W (φ.val.app (op W) m) (ψ.val.app (op W) n) :=
  map_apply_of_eq_comp (externalTensor Z) (bidifferentialBimodule Z).sheafTensorOnSheaves
    (F := tensorModules Z) rfl (fun K L => externalPairSection K L W)
    (fun A => mulTensor A.val (le_refl W))
    (fun h a => (mulTensor_naturality (le_refl W) h.val a).symm)
    (fun α β a b => externalPairSection_map α β a b) φ ψ m n HEq.rfl HEq.rfl

variable [CharZero k] [Smooth Z.hom] {P Q : SheafOfModules.{u} (differentialOperatorSheaf Z)}
  (e : Q ≅ structureModule Z)

variable (P) in
/-- `P ⊗ Q` is `P` when `Q` is isomorphic to the functions. -/
def tensorStructureIso : (tensorModules Z).obj (P, Q) ≅ P :=
  (tensorModules Z).mapIso (Iso.prod (Iso.refl P) e) ≪≫ ((tensorFunctorUnit (X := Z)).app P).symm

/-- The tensor of `a` with a section that corresponds to a function `c` goes to `c a`. -/
theorem tensorStructureIso_hom_sectionTensor {W : Z.left.Opens} (a : DSections P W)
    (t : DSections Q W) (c : Γ(Z.left, W)) (ht : e.hom.val.app (op W) t = c) :
    (tensorStructureIso P e).hom.val.app (op W) (sectionTensor P Q W a t) =
      functionSMul P c a := by
  have hc : functionSMul (structureModule Z) c
      (show DSections (structureModule Z) W from (1 : Γ(Z.left, W))) = c := by
    show restrictSections Z le_rfl c * 1 = c
    rw [restrictSections_self, mul_one]
  have h : ((tensorModules Z).map ((𝟙 P, e.hom) : (P, Q) ⟶ (P, structureModule Z))).val.app (op W)
      (sectionTensor P Q W a t) =
      ((tensorFunctorUnit (X := Z)).hom.app P).val.app (op W) (functionSMul P c a) :=
    (tensorModules_map_sectionTensor _ _ _ _).trans
      ((congrArg (sectionTensor P (structureModule Z) W a) (ht.trans hc.symm)).trans
        ((sectionTensor_functionSMul_right c a _).trans
          (sectionTensor_functionSMul_left c a _).symm))
  refine (congrArg (((tensorFunctorUnit (X := Z)).inv.app P).val.app (op W)) h).trans ?_
  exact congrArg (fun g : P ⟶ P => g.val.app (op W) (functionSMul P c a))
    ((tensorFunctorUnit (X := Z)).hom_inv_id_app P)

variable (P) in
/-- `tensorStructureIso` at a module equal to the tensor product. -/
def structureIsoOfEq {A : SheafOfModules.{u} (differentialOperatorSheaf Z)}
    (hA : A = (tensorModules Z).obj (P, Q)) : A ≅ P :=
  eqToIso hA ≪≫ tensorStructureIso P e

/-- The tensor product of two modules. -/
private def tensorOf (P Q : SheafOfModules.{u} (differentialOperatorSheaf Z)) :
    SheafOfModules.{u} (differentialOperatorSheaf Z) :=
  (tensorModules Z).obj (P, Q)

variable (P) in
private def structureIsoOfEqTensorOf {A : SheafOfModules.{u} (differentialOperatorSheaf Z)}
    (hA : A = tensorOf P Q) : A ≅ P :=
  structureIsoOfEq P e hA

/-- `tensorStructureIso` on the values of the pairing of two maps into modules on `Z`. -/
theorem structureIsoOfEq_hom_pairing {X₁ X₂ : Over (Spec (CommRingCat.of k))}
    {p₁ : Z ⟶ X₁} {p₂ : Z ⟶ X₂} {M₁ : SheafOfModules.{u} (differentialOperatorSheaf X₁)}
    {M₂ : SheafOfModules.{u} (differentialOperatorSheaf X₂)} (f : DModuleMap p₁ M₁ P)
    (g : DModuleMap p₂ M₂ Q) {A : SheafOfModules.{u} (differentialOperatorSheaf Z)}
    (hA : A = (tensorModules Z).obj (P, Q)) (ψ : DModulePairing p₁ p₂ M₁ M₂ A)
    (hψ : HEq ψ (pairingOfMaps f g)) (U : X₁.left.Opens) (V : X₂.left.Opens)
    (m : DSections M₁ U) (n : DSections M₂ V) (c : Γ(Z.left, p₁.left ⁻¹ᵁ U ⊓ p₂.left ⁻¹ᵁ V))
    (hn : e.hom.val.app (op _) (restrictDSection Q inf_le_right (g.app V n)) = c) :
    (structureIsoOfEq P e hA).hom.val.app (op _) (ψ.app U V m n) =
      functionSMul P c (restrictDSection P inf_le_left (f.app U m)) := by
  subst hA
  cases hψ
  exact tensorStructureIso_hom_sectionTensor e _ _ c hn

private theorem structureIsoOfEq_hom_app {X₁ X₂ : Over (Spec (CommRingCat.of k))}
    {p₁ : Z ⟶ X₁} {p₂ : Z ⟶ X₂} {M₁ : SheafOfModules.{u} (differentialOperatorSheaf X₁)}
    {M₂ : SheafOfModules.{u} (differentialOperatorSheaf X₂)} (f : DModuleMap p₁ M₁ P)
    (g : DModuleMap p₂ M₂ Q) {A : SheafOfModules.{u} (differentialOperatorSheaf Z)}
    (hA : A = (tensorModules Z).obj (P, Q)) (ψ : DModulePairing p₁ p₂ M₁ M₂ A)
    (hψ : HEq ψ (pairingOfMaps f g)) (U : X₁.left.Opens) (V : X₂.left.Opens)
    (m : DSections M₁ U) (n : DSections M₂ V) {c : Γ(Z.left, p₁.left ⁻¹ᵁ U ⊓ p₂.left ⁻¹ᵁ V)}
    {x : DSections P (p₁.left ⁻¹ᵁ U ⊓ p₂.left ⁻¹ᵁ V)}
    (hn : e.hom.val.app (op _) (restrictDSection Q inf_le_right (g.app V n)) = c)
    (hm : restrictDSection P inf_le_left (f.app U m) = x) :
    (structureIsoOfEq P e hA).hom.val.app (op (p₁.left ⁻¹ᵁ U ⊓ p₂.left ⁻¹ᵁ V)) (ψ.app U V m n) =
      functionSMul P c x :=
  (structureIsoOfEq_hom_pairing e f g hA ψ hψ U V m n c hn).trans (congrArg (functionSMul P c) hm)

end Natural

variable [CharZero k] (X Y : Over (Spec (CommRingCat.of k))) [Smooth X.hom] [Smooth Y.hom]

attribute [local instance] smooth_prod

variable (M : SheafOfModules.{u} (differentialOperatorSheaf X))

omit [CharZero k] [Smooth X.hom] [Smooth Y.hom] in
/-- `externalProduct_obj_obj_eq` at the functions, with inverse images. -/
theorem externalProduct_obj_structureModule_eq :
    ((externalProduct X Y).obj M).obj (structureModule Y) = (tensorModules (X ⨯ Y)).obj
      (transferPullback (prod.fst : X ⨯ Y ⟶ X) M,
        transferPullback (prod.snd : X ⨯ Y ⟶ Y) (structureModule Y)) :=
  (externalProduct_obj_obj_eq M (structureModule Y)).trans
    (congrArg (fun p => (tensorModules (X ⨯ Y)).obj p) (Prod.ext rfl rfl))

omit [CharZero k] [Smooth X.hom] [Smooth Y.hom] in
private theorem externalProduct_obj_structureModule_eq_tensorOf :
    ((externalProduct X Y).obj M).obj (structureModule Y) = tensorOf
      (transferPullback (prod.fst : X ⨯ Y ⟶ X) M)
      (transferPullback (prod.snd : X ⨯ Y ⟶ Y) (structureModule Y)) :=
  externalProduct_obj_structureModule_eq X Y M

/-- **`M ⊠ O` is the inverse image of `M` along the projection.** -/
def externalProductStructureIso :
    ((externalProduct X Y).obj M).obj (structureModule Y) ≅
      transferPullback (prod.fst : X ⨯ Y ⟶ X) M :=
  structureIsoOfEqTensorOf (transferPullback (prod.fst : X ⨯ Y ⟶ X) M)
    (transferPullbackEvalIso (prod.snd : X ⨯ Y ⟶ Y))
    (externalProduct_obj_structureModule_eq_tensorOf X Y M)

theorem externalProductStructureIso_hom_eq : (externalProductStructureIso X Y M).hom =
    (structureIsoOfEq (transferPullback (prod.fst : X ⨯ Y ⟶ X) M)
      (transferPullbackEvalIso (prod.snd : X ⨯ Y ⟶ Y))
      (externalProduct_obj_structureModule_eq X Y M)).hom :=
  rfl

/-- **The pairing with a function goes to the multiple of `1 ⊗ m` by its pullback.** -/
theorem externalProductStructureIso_hom_externalPairing (U : X.left.Opens) (V : Y.left.Opens)
    (m : DSections M U) (b : Γ(Y.left, V)) :
    (externalProductStructureIso X Y M).hom.val.app
        (op ((prod.fst : X ⨯ Y ⟶ X).left ⁻¹ᵁ U ⊓ (prod.snd : X ⨯ Y ⟶ Y).left ⁻¹ᵁ V))
        ((externalPairing X Y M (structureModule Y)).app U V m b) =
      functionSMul (transferPullback (prod.fst : X ⨯ Y ⟶ X) M)
        (pullbackSections (prod.snd : X ⨯ Y ⟶ Y) inf_le_right b)
        (transferUnitOn (prod.fst : X ⨯ Y ⟶ X) M inf_le_left m) := by
  rw [externalProductStructureIso_hom_eq]
  exact structureIsoOfEq_hom_app (transferPullbackEvalIso (prod.snd : X ⨯ Y ⟶ Y))
    (transferUnit (prod.fst : X ⨯ Y ⟶ X) M)
    (transferUnit (prod.snd : X ⨯ Y ⟶ Y) (structureModule Y))
    (externalProduct_obj_structureModule_eq X Y M) (externalPairing X Y M (structureModule Y))
    (externalPairing_heq M (structureModule Y)) U V m b
    ((congrArg _ (restrict_transferUnitOn (prod.snd : X ⨯ Y ⟶ Y) (structureModule Y) le_rfl
        inf_le_right b)).trans
      (transferPullbackEval_transferUnitOn (prod.snd : X ⨯ Y ⟶ Y) inf_le_right b))
    (restrict_transferUnitOn (prod.fst : X ⨯ Y ⟶ X) M le_rfl inf_le_left m)

end LanglandsSatake

end
