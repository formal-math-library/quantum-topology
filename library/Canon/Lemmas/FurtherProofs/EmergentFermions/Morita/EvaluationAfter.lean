/-
The comparison of free module 2-functors along a module 2-functor, after a module 2-functor.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.CentreCellClosure
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.HomCategory
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.AssociatorNaturality
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.EvaluationNaturality

/-!
# Evaluation after a module 2-functor

Let `E` be a module 2-functor into the regular module 2-category and `F` a module 2-functor from `A`
to `B`. For an object `x` of `A` the 1-morphisms `E n ▷ F x ⟶ F (E n ▷ x)` form a module
transformation. It is natural in `x` and in `F`.

* `HigherFusion.ModuleTwoFunctor.evalAfter`: the module transformation.
* `HigherFusion.ModuleTwoFunctor.evalAfterMap`: the naturality in the object.
* `HigherFusion.ModuleTwoFunctor.evalAfterNat`: the naturality in the module 2-functor.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄

open CategoryTheory Bicategory FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.ModuleTwoFunctor

section Plain

variable {Q : Type u₁} [Bicategory.{w₁, v₁} Q]

/-- A component between padded 1-morphisms. -/
theorem core_afterSquare {o p q r : Q} {f : o ⟶ p} {g : p ⟶ r} {h : o ⟶ q} {l : q ⟶ r}
    (e : f ≫ g ≅ h ≫ l) :
    ((α_ f g (𝟙 r)).inv ≫ (𝟙 _ ≫ e.hom ≫ 𝟙 _) ▷ 𝟙 r ≫ (α_ h l (𝟙 r)).hom ≫
        h ◁ ((ρ_ l).hom ≫ (λ_ l).inv) ≫ (α_ h (𝟙 q) l).inv) ≫ (ρ_ h).hom ▷ l =
      f ◁ (ρ_ g).hom ≫ e.hom := by
  simp

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {P : Type u₄} [Bicategory.{w₄, v₄} P]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {D : ModuleTwoCategory MC P}
  (E : ModuleTwoFunctor D (ModuleTwoCategory.regular MC)) (F : ModuleTwoFunctor A B)

/-- The comparison of free module 2-functors along `F`, after a module 2-functor `E`. -/
def evalAfter (x : M) :
    E.comp (B.freeFunctor (F.obj x)) ⟶ (E.comp (A.freeFunctor x)).comp F :=
  preTransformation E (F.evalHom x) ≫ assocTransformationInv E (A.freeFunctor x) F

variable {x x' : M}

/-- It is natural in the object. -/
def evalAfterMap (g : x ⟶ x') :
    preTransformation E (B.freeMap (F.map g)) ≫ evalAfter E F x' ≅
      evalAfter E F x ≫ postTransformation (preTransformation E (A.freeMap g)) F :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso ((preWhiskerCompIso E _ _).symm ≪≫
      (preFunctor E _ _).mapIso (F.evalHomMap g) ≪≫ preWhiskerCompIso E _ _) _ ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (prePostInvIso E (A.freeMap g) F) ≪≫ (α_ _ _ _).symm

/-- The components of the naturality in the object. -/
theorem evalAfterMap_hom_app (g : x ⟶ x') (n : P) :
    (evalAfterMap E F g).hom.1.as.app n ≫
        (ρ_ (F.χApp (E.obj n) x)).hom ▷ F.map (A.actHom (𝟙 (E.obj n)) g) =
      B.actHom (𝟙 (E.obj n)) (F.map g) ◁ (ρ_ (F.χApp (E.obj n) x')).hom ≫
        (F.χNat (𝟙 (E.obj n)) g).hom :=
  core_afterSquare (Q := N) (F.χNat (𝟙 (E.obj n)) g)

variable {F} {F' : ModuleTwoFunctor A B} (θ : F ⟶ F')

/-- It is natural in the module 2-functor. -/
def evalAfterNat (x : M) :
    preTransformation E (B.freeMap (θ.trans.app x)) ≫ evalAfter E F' x ≅
      evalAfter E F x ≫ preTransformation (E.comp (A.freeFunctor x)) θ :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso ((preWhiskerCompIso E _ _).symm ≪≫
      (preFunctor E _ _).mapIso (evalHomNat θ x) ≪≫ preWhiskerCompIso E _ _) _ ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (prePreInvIso E (A.freeFunctor x) θ) ≪≫ (α_ _ _ _).symm

/-- The components of the naturality in the module 2-functor. -/
theorem evalAfterNat_hom_app (x : M) (n : P) :
    (evalAfterNat E θ x).hom.1.as.app n ≫
        (ρ_ (F.χApp (E.obj n) x)).hom ▷ θ.trans.app (A.actObj (E.obj n) x) =
      B.actHom (𝟙 (E.obj n)) (θ.trans.app x) ◁ (ρ_ (F'.χApp (E.obj n) x)).hom ≫
        (θ.comparison (E.obj n) x).inv :=
  core_afterSquare (Q := N) (θ.comparison (E.obj n) x).symm

end HigherFusion.ModuleTwoFunctor

end
