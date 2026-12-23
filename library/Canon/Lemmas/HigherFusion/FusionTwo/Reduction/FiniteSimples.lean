/-
Finitely many simple objects in the dual of a module with a free retraction.
-/
import Canon.Lemmas.Bicategory.Presemisimple.ZeroObject
import Canon.Lemmas.Bicategory.SimpleObjectFiniteness.Finite
import Canon.Lemmas.HigherFusion.FusionTwo.Components
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.LinearEndHom
import Canon.Lemmas.HigherFusion.FusionTwo.Sums

/-!
# Finitely many simple duals

Every simple linear module endofunctor of a module with a free retraction receives a nonzero
module transformation from the composite of `forget` with the free module 2-functor at a sum of
all simple objects, so there are finitely many of them up to equivalence.

* `HigherFusion.ModuleTwoFunctor.isZero_iff`: a module transformation is zero when its components
  are.
* `HigherFusion.ModuleTwoFunctor.isZero_of_isZero_unit`: detection out of the regular module.
* `HigherFusion.Reduction.FreeRetraction.finite_simple_linearEnd`: finiteness.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion

namespace ModuleTwoFunctor

open ModuleTwoFunctorData ActionData

variable (k : Type w) [Field k] {C : Type u₁} [Bicategory.{w₁, v₁} C]
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  [∀ a b : N, Preadditive (a ⟶ b)] [∀ a b : N, Linear k (a ⟶ b)] [LocallyLinear k N]

/-- A module transformation is zero when all its components are. -/
theorem isZero_iff {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} [B.IsLinear k]
    {F G : ModuleTwoFunctor A B} (θ : F ⟶ G) :
    IsZero θ ↔ ∀ m, IsZero (θ.trans.app m) := by
  let := fun F G : ModuleTwoFunctor A B => homPreadditive k A B F G
  simp only [IsZero.iff_id_eq_zero]
  exact ⟨fun h m => congrArg (fun Γ => Γ.1.as.app m) h, fun h => modification_ext h⟩

variable {B : ModuleTwoCategory MC N} [B.IsLinear k]

include k in
/-- A 1-morphism out of a value of a module 2-functor on the regular module is zero if the
module transformations into it at the unit of every 1-morphism from `X` kill it, `X` covering
the value at the unit. -/
theorem isZero_of_isZero_unit {K H : ModuleTwoFunctor (ModuleTwoCategory.regular MC) B} {X : N}
    {e : K.obj MC.tensorUnit.unit ⟶ X} (he : IsEquivalence e)
    (D : SimpleSummands (H.obj MC.tensorUnit.unit))
    (hX : ∀ i, ∃ (a : D.obj i ⟶ X) (b : X ⟶ D.obj i), Nonempty (a ≫ b ≅ 𝟙 (D.obj i)))
    (hK : ∀ g : X ⟶ H.obj MC.tensorUnit.unit,
      ∃ θ : K ⟶ H, Nonempty (θ.trans.app MC.tensorUnit.unit ≅ e ≫ g))
    {c : C} {y : N} (r : H.obj c ⟶ y) (hr : ∀ θ : K ⟶ H, IsZero (θ.trans.app c ≫ r)) :
    IsZero r := by
  let I := MC.tensorUnit.unit
  let z : B.actObj c (H.obj I) ⟶ y := H.χApp c I ≫ H.map (MC.tensorUnit.rApp c) ≫ r
  have hθ (θ : K ⟶ H) : IsZero (B.actHom (𝟙 c) (θ.trans.app I) ≫ z) := by
    have h₁ : IsZero (θ.trans.app (MC.tensorObj c I) ≫ H.map (MC.tensorUnit.rApp c) ≫ r) :=
      (isZero_comp_right k (K.map (MC.tensorUnit.rApp c)) (hr θ)).of_iso
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (θ.trans.naturality (MC.tensorUnit.rApp c)).symm r ≪≫
          α_ _ _ _)
    exact (isZero_comp_right k (K.χApp c I) h₁).of_iso
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (θ.comparison c I).symm _ ≪≫ α_ _ _ _)
  have hg (g : X ⟶ H.obj I) : IsZero (B.actHom (𝟙 c) g ≫ z) := by
    obtain ⟨θ, ⟨i⟩⟩ := hK g
    obtain ⟨e', ⟨η⟩, ⟨ε⟩⟩ := he
    refine (isZero_comp_right k (B.actHom (𝟙 c) e') (hθ θ)).of_iso ?_
    refine whiskerRightIso (B.actHomIso (Iso.refl _)
        ((λ_ g).symm ≪≫ whiskerRightIso ε.symm g ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso e' i.symm)) z ≪≫
      whiskerRightIso (B.mergeRight c e' (θ.trans.app I)).symm z ≪≫ α_ _ _ _
  let G : (H.obj I ⟶ H.obj I) ⥤ (B.actObj c (H.obj I) ⟶ y) :=
    { obj := fun f => B.actHom (𝟙 c) f ≫ z
      map := fun η => B.actHom₂ (𝟙 (𝟙 c)) η ▷ z
      map_id := fun f => by
        change B.act.map₂ (𝟙 (𝟙 c ×ₘ f)) ▷ z = _
        rw [B.act.map₂_id, id_whiskerRight]
      map_comp := fun η η' => by
        refine Eq.trans ?_ (comp_whiskerRight _ _ z)
        refine congrArg (· ▷ z) (Eq.trans ?_ (B.act.map₂_comp _ _))
        exact congrArg B.act.map₂ (Prod.ext (Category.comp_id _).symm rfl) }
  have hadd {f f' : H.obj I ⟶ H.obj I} (η η' : f ⟶ f') :
      G.map (η + η') = G.map η + G.map η' :=
    (congrArg (· ▷ z) (actHom₂_add k B (𝟙 (𝟙 c)) η η')).trans
      (LocallyLinear.add_whiskerRight (k := k) _ _ z)
  have : G.Additive := ⟨fun {_ _ _ _} => hadd _ _⟩
  have hz : IsZero z := by
    refine (D.isZero_map_id G fun i => ?_).of_iso
      ((λ_ z).symm ≪≫ whiskerRightIso (B.actIdIso c _).symm z)
    obtain ⟨a, b, ⟨ab⟩⟩ := hX i
    exact (isZero_comp_right k (B.actHom (𝟙 c) (D.ρ i ≫ a)) (hg (b ≫ D.ι i))).of_iso
      (whiskerRightIso (B.actHomIso (Iso.refl _)
          (whiskerLeftIso (D.ρ i) ((λ_ _).symm ≪≫ whiskerRightIso ab.symm _ ≪≫ α_ _ _ _) ≪≫
            (α_ _ _ _).symm) ≪≫
        (B.mergeRight c (D.ρ i ≫ a) (b ≫ D.ι i)).symm) z ≪≫ α_ _ _ _)
  obtain ⟨χ', -, ⟨ε⟩⟩ := H.isEquivalence_χApp c I
  obtain ⟨q, -, ⟨ε'⟩⟩ := (isEquivalence_rApp (MC := MC) c).map' H.toPseudofunctor
  exact (isZero_comp_right k q (isZero_comp_right k χ' hz)).of_iso
    ((λ_ r).symm ≪≫ whiskerRightIso ε'.symm r ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso q ((λ_ _).symm ≪≫ whiskerRightIso ε.symm _ ≪≫ α_ _ _ _))

end ModuleTwoFunctor

namespace Reduction.FreeRetraction

open ModuleTwoFunctor

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u₁} [Bicategory.{w₁, v₁} C]
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, Linear k (a ⟶ b)] [LocallyLinear k M] {A : ModuleTwoCategory MC M} [A.IsLinear k]
  (R : FreeRetraction k A) (hM : IsFiniteSemisimpleTwoCategory M k)

include R hM in
/-- **The dual has finitely many simple objects.** It is enough that 1-morphisms from an object
`X` to values at the unit extend to module transformations out of one linear module 2-functor on
the regular module. -/
theorem finite_simple_linearEnd
    (hadj : ∀ {F G : LinearModuleEnd k A} (f : F ⟶ G), HasAdjoints f)
    (hK : ∀ X : M, ∃ K : ModuleTwoFunctor (ModuleTwoCategory.regular MC) A,
      K.toPseudofunctor.IsLinear k ∧ ∃ e : K.obj MC.tensorUnit.unit ⟶ X, IsEquivalence e ∧
        ∀ (H : ModuleTwoFunctor (ModuleTwoCategory.regular MC) A)
          (g : X ⟶ H.obj MC.tensorUnit.unit),
          ∃ θ : K ⟶ H, Nonempty (θ.trans.app MC.tensorUnit.unit ≅ e ≫ g)) :
    Finite (Quot fun F G : {F : LinearModuleEnd k A // Simple (𝟙 F)} =>
      Nonempty (Bicategory.Equivalence F.1 G.1)) := by
  classical
  have := hM.finite_equivalenceClasses
  have := R.locallyLinear_linearEnd hM.isFiniteSemisimple
  let rel := fun x y : {x : M // Simple (𝟙 x)} => Nonempty (Bicategory.Equivalence x.1 y.1)
  let eq := Finite.equivFin (Quot rel)
  obtain ⟨X, D, hn, hD⟩ := exists_simpleSummands_family hM
    (fun i => (eq.symm i).out.1) fun i => (eq.symm i).out.2
  have hX (y : M) (hy : Simple (𝟙 y)) : ∃ (a : y ⟶ X) (b : X ⟶ y), Nonempty (a ≫ b ≅ 𝟙 y) := by
    obtain ⟨i, hi⟩ : ∃ i : Fin (Nat.card (Quot rel)), eq.symm i = Quot.mk rel ⟨y, hy⟩ :=
      ⟨eq _, eq.symm_apply_apply _⟩
    have h : _root_.Equivalence rel := ⟨fun x => ⟨Bicategory.Equivalence.id _⟩,
      fun ⟨e⟩ => ⟨.mkOfAdjointifyCounit e.counit.symm e.unit.symm⟩,
      fun {x y z} ⟨e⟩ ⟨e'⟩ => by
        obtain ⟨E, -⟩ := (isEquivalence_iff_exists_equivalence (e.hom ≫ e'.hom)).1
          (IsEquivalence.comp ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩ ⟨e'.inv, ⟨e'.unit⟩, ⟨e'.counit⟩⟩)
        exact ⟨E⟩⟩
    obtain ⟨e⟩ : rel ⟨y, hy⟩ (eq.symm i).out :=
      h.eqvGen_iff.1 (Quot.eqvGen_exact ((Quot.out_eq _).trans hi).symm)
    let j : Fin D.n := Fin.cast hn.symm i
    obtain ⟨f, hf⟩ := hD j
    obtain ⟨e', -⟩ := (isEquivalence_iff_exists_equivalence f).1 hf
    exact ⟨e.hom ≫ e'.inv ≫ D.ι j, D.ρ j ≫ e'.hom ≫ e.inv,
      ⟨α_ _ _ _ ≪≫ whiskerLeftIso e.hom (α_ _ _ _ ≪≫ whiskerLeftIso e'.inv
        ((α_ _ _ _).symm ≪≫ whiskerRightIso (D.unit j) _ ≪≫ λ_ _) ≪≫
          (α_ _ _ _).symm ≪≫ whiskerRightIso e'.counit e.inv ≪≫ λ_ _) ≪≫ e.unit.symm⟩⟩
  obtain ⟨K, hKl, e, he, hext⟩ := hK X
  let a : LinearModuleEnd k A := ⟨R.forget.comp K, isLinear_comp k R.forget_isLinear hKl⟩
  refine finite_equivalenceClasses_of_forall_exists_hom
    (R.isFiniteSemisimple_linearEnd_hom hM.isFiniteSemisimple) hadj a fun F hF => ?_
  by_contra! hall
  let := fun F G : ModuleTwoFunctor A A => ModuleTwoFunctor.homPreadditive k A A F G
  have hretr : IsZero (R.retrFrom F.1) := by
    refine (ModuleTwoFunctor.isZero_iff k _).2 fun m => ?_
    obtain ⟨D'⟩ := exists_simpleSummands hM ((R.free.comp F.1).obj MC.tensorUnit.unit)
    refine isZero_of_isZero_unit k he D' (fun i => hX _ (D'.simple i)) (hext _)
      ((R.retrFrom F.1).trans.app m) fun θ => ?_
    let t : a.1 ⟶ F.1 := preTransformation R.forget θ ≫ R.retrFrom F.1
    have ht : IsZero t := (IsZero.iff_id_eq_zero t).2 (congrArg InducedBicategory.Hom₂.hom
      ((IsZero.iff_id_eq_zero _).1 (hall (InducedBicategory.mkHom t : a ⟶ F))))
    exact (ModuleTwoFunctor.isZero_iff k t).1 ht m
  have hid : IsZero (𝟙 F.1) := isZero_of_retract
    ⟨R.unitIncl F.1, R.unitProj F.1, R.unitIncl_unitProj F.1⟩
    ((ModuleTwoFunctor.isZero_iff k _).2 fun m =>
      isZero_comp_right k ((R.sectTo F.1).trans.app m)
        ((ModuleTwoFunctor.isZero_iff k _).1 hretr m))
  exact Simple.not_isZero (𝟙 F) ((IsZero.iff_id_eq_zero _).2
    (InducedBicategory.hom₂_ext ((IsZero.iff_id_eq_zero _).1 hid)))

end Reduction.FreeRetraction

end HigherFusion
