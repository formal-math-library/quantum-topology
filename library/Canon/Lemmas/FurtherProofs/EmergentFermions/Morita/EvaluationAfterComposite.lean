/-
The evaluation of a composite of module 2-functors along a module 2-functor.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.AssociatorPentagon
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.EvaluationAfter
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.EvaluationComposite

/-!
# Evaluation of a composite along a module 2-functor

Let `E` be a module 2-functor to the acting 2-category. Evaluating the composite of two module
2-functors `F` and `K` along `E` is evaluating them in succession.

* `HigherFusion.ModuleTwoFunctor.evalAfterComp`: the comparison.
* `HigherFusion.ModuleTwoFunctor.evalAfterComp_hom_app`: its components.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄ w₅ v₅ u₅

open CategoryTheory Bicategory FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.ModuleTwoFunctor

section Plain

variable {D : Type u₁} [Bicategory.{w₁, v₁} D] {R : Type u₂} [Bicategory.{w₂, v₂} R] (K : D ⥤ᵖ R)

/-- The padding of a composite is dropped. -/
theorem core_evalAfterComp {o : R} {a b : D} (k : o ⟶ K.obj a) (f : a ⟶ b) :
    ((α_ (k ≫ K.map f) (𝟙 _) (𝟙 _)).hom ≫ (k ≫ K.map f) ◁ (trivComp (Iso.refl _) (trivComp
        (Iso.refl _) (trivMap K (Iso.refl (𝟙 b)))) ≪≫ (trivComp (Iso.refl _)
          (Iso.refl (𝟙 (K.obj b)))).symm).inv ≫ (α_ _ _ _).inv ≫
      (𝟙 _ ≫ (ρ_ (k ≫ K.map f)).hom ≫ 𝟙 _) ▷ (𝟙 _ ≫ K.map (𝟙 b)) ≫ (α_ _ _ _).hom ≫
      k ◁ ((α_ _ _ _).inv ≫ ((ρ_ (K.map f)).hom ≫ (λ_ _).inv) ▷ K.map (𝟙 b) ≫ (α_ _ _ _).hom ≫
        𝟙 _ ◁ (K.mapComp f (𝟙 b)).inv) ≫ (α_ _ _ _).inv) ≫
      (ρ_ k).hom ▷ K.map (f ≫ 𝟙 b) ≫ k ◁ K.map₂ (ρ_ f).hom = (ρ_ _).hom ≫ (ρ_ _).hom := by
  have e : trivMap K (Iso.refl (𝟙 b)) = K.mapId b :=
    Iso.ext ((congrArg (· ≫ (K.mapId b).hom) (K.map₂_id _)).trans (Category.id_comp _))
  rw [e]
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, Iso.refl_inv, id_whiskerRight,
    K.map₂_right_unitor, Iso.trans_hom, whiskerRightIso_hom, Iso.refl_hom,
    Bicategory.whiskerLeft_comp, Category.assoc]
  calc
    _ = 𝟙 _ ⊗≫ k ◁ K.map f ◁ (K.mapId b).inv ⊗≫
          k ◁ ((K.mapComp f (𝟙 b)).inv ≫ (K.mapComp f (𝟙 b)).hom) ⊗≫
            k ◁ K.map f ◁ (K.mapId b).hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ k ◁ K.map f ◁ ((K.mapId b).inv ≫ (K.mapId b).hom) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]
      bicategory
    _ = _ := by
      rw [Iso.inv_hom_id]
      bicategory

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {P : Type u₄} [Bicategory.{w₄, v₄} P] {Q : Type u₅} [Bicategory.{w₅, v₅} Q]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {D : ModuleTwoCategory MC P}
  {R : ModuleTwoCategory MC Q}
  (E : ModuleTwoFunctor R (ModuleTwoCategory.regular MC)) (F : ModuleTwoFunctor A B)
  (K : ModuleTwoFunctor B D) (x : M)

/-- **The evaluation of a composite along a module 2-functor is that of its factors.** -/
def evalAfterComp :
    evalAfter E (F.comp K) x ≫
        (assocTransformationInv (E.comp (A.freeFunctor x)) F K :
          (E.comp (A.freeFunctor x)).comp (F.comp K) ⟶ _) ≅
      evalAfter E K (F.obj x) ≫ postTransformation (evalAfter E F x) K :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (pentagonInvIso E (A.freeFunctor x) F K).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso ((preWhiskerCompIso E _ _).symm ≪≫
      (preFunctor E _ _).mapIso (evalHomComp F K x) ≪≫ preWhiskerCompIso E _ _) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (prePostInvIso E (F.evalHom x) K) _ ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso _ (postWhiskerCompIso _ _ K).symm) ≪≫ (α_ _ _ _).symm

/-- The components of the comparison. -/
theorem evalAfterComp_hom_app (n : Q) :
    (evalAfterComp E F K x).hom.1.as.app n ≫
        (ρ_ (K.χApp (E.obj n) (F.obj x))).hom ▷ K.map (F.χApp (E.obj n) x ≫ 𝟙 _) ≫
          K.χApp (E.obj n) (F.obj x) ◁ K.map₂ (ρ_ (F.χApp (E.obj n) x)).hom =
      (ρ_ _).hom ≫ (ρ_ _).hom :=
  core_evalAfterComp K.toPseudofunctor (K.χApp (E.obj n) (F.obj x)) (F.χApp (E.obj n) x)

end HigherFusion.ModuleTwoFunctor

end
