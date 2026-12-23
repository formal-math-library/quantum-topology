import Canon.ClassicalLanglands.StackLineBundle.Sections
import Canon.Lemmas.ClassicalLanglands.StackLineBundle
import Canon.Lemmas.FurtherNotions.PullbackCoherence.Identity
import Mathlib.CategoryTheory.Action.Basic

/-!
# Modules on stacks as modules with descent data

On a stack with a universal point the modules are the modules at that point. On the classifying
stack of a group they are the modules on which the group acts.

## Main definitions

* `FurtherNotions.StackDescent.value`: the value of a module at a point.
* `FurtherNotions.StackDescent.actionEquivalence`: modules on a classifying stack.

## Main results

* `FurtherNotions.StackDescent.isEquivalence_value`: stacks with a universal point.
-/

noncomputable section

universe u v w

open CategoryTheory Limits AlgebraicGeometry StackModule

namespace FurtherNotions.StackDescent

open Scheme.Modules hiding pullback

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B}

section Restriction

variable (L L' : StackModule π) {a b c : Y}

/-- The map of modules at the source of an arrow that is given by a map at its target. -/
def restrict (f : a ⟶ b) (m : L.obj b ⟶ L'.obj b) : L.obj a ⟶ L'.obj a :=
  inv (L.map f) ≫ (Scheme.Modules.pullback (π.map f).left).map m ≫ L'.map f

variable {L L'}

/-- The maps at the source and the target of an arrow are compatible with the comparison maps. -/
theorem map_comp_restrict (f : a ⟶ b) (m : L.obj b ⟶ L'.obj b) :
    (Scheme.Modules.pullback (π.map f).left).map m ≫ L'.map f = L.map f ≫ restrict L L' f m :=
  (IsIso.hom_inv_id_assoc _ _).symm

/-- A map of modules on a stack is given at the source of an arrow by its value at the target. -/
theorem restrict_app (φ : L ⟶ L') (f : a ⟶ b) : restrict L L' f (φ.app b) = φ.app a :=
  (IsIso.inv_comp_eq _).2 (φ.naturality f)

/-- The map given along an identity. -/
theorem restrict_id (m : L.obj a ⟶ L'.obj a) : restrict L L' (𝟙 a) m = m := by
  rw [restrict, IsIso.inv_comp_eq, L.map_id, L'.map_id]
  simp

/-- The map given along a composite. -/
theorem restrict_restrict {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} (e : f ≫ g = h)
    (m : L.obj c ⟶ L'.obj c) : restrict L L' f (restrict L L' g m) = restrict L L' h m := by
  rw [restrict, IsIso.inv_comp_eq,
    ← cancel_epi ((Scheme.Modules.pullback (π.map f).left).map (L.map g)),
    ← Functor.map_comp_assoc, ← map_comp_restrict, Functor.map_comp_assoc, map_map_eq L' e,
    ← Category.assoc ((Scheme.Modules.pullback (π.map f).left).map (L.map g)), map_map_eq L e,
    Category.assoc, ← map_comp_restrict]
  exact ((pullbackComp (π.map f).left (π.map g).left).hom ≫
    (pullbackCongr _).hom).naturality_assoc m _

end Restriction

section Universal

variable (π) in
/-- The value of the modules on a stack at a point. -/
@[simps]
def value (t : Y) : StackModule π ⥤ (π.obj t).left.Modules where
  obj L := L.obj t
  map φ := φ.app t

variable {t : Y} (ht : IsTerminal t) (L L' : StackModule π)

include ht

/-- Maps of modules on a stack with a universal point are the maps of their values there. -/
theorem bijective_app : Function.Bijective fun α : L ⟶ L' => α.app t := by
  refine ⟨fun α β h => StackModule.hom_ext fun y => ?_, fun a => ⟨⟨fun y =>
    restrict L L' (ht.from y) a, fun {y z} f => ?_⟩, ?_⟩⟩
  · rw [← restrict_app α (ht.from y), ← restrict_app β (ht.from y)]
    exact congrArg _ h
  · rw [map_comp_restrict, restrict_restrict (ht.comp_from f)]
  · exact (congrArg (restrict L L' · a) (ht.hom_ext (ht.from t) (𝟙 t))).trans (restrict_id a)

/-- On a stack with a universal point the modules are the quasi-coherent modules at that point. -/
theorem isEquivalence_value : (ObjectProperty.lift (fun M : (π.obj t).left.Modules =>
    M.IsQuasicoherent) (value π t) fun L => L.isQuasicoherent t).IsEquivalence where
  faithful := ⟨fun h => (bijective_app ht _ _).1 congr($(h).hom)⟩
  full := ⟨fun a => (bijective_app ht _ _).2 a.hom |>.imp fun _ h => ObjectProperty.hom_ext _ h⟩
  essSurj := ⟨fun ⟨M, hM⟩ =>
    have h : (π.map (ht.from t)).left = 𝟙 _ := by rw [ht.hom_ext (ht.from t) (𝟙 t)]; simp
    ⟨ofQuasicoherent (fun y => π.map (ht.from y)) (fun f => by rw [← π.map_comp, ht.comp_from]) M,
      ⟨ObjectProperty.isoMk _ ((pullbackCongr h).app M ≪≫ (pullbackId _).app M)⟩⟩⟩

end Universal

section Action

variable (B) (G : Type v) [Group G]

/-- The projection of the classifying stack of a group over `B`, at the trivial torsor on `B`. -/
abbrev classifying : SingleObj G ⥤ Over B :=
  (Functor.const (SingleObj G)).obj (Over.mk (𝟙 B))

/-- The laws of a module on the classifying stack, for comparison maps `θ g` out of the inverse
image along the identity. -/
theorem laws_iff {M : B.Modules} (θ : G → ((Scheme.Modules.pullback (𝟙 B)).obj M ⟶ M))
    (g h : G) :
    (Scheme.Modules.pullback (𝟙 B)).map (θ g) ≫ θ h =
        (pullbackComp (𝟙 B) (𝟙 B)).hom.app M ≫
          (pullbackCongr (Category.comp_id (𝟙 B))).hom.app M ≫ θ (g * h) ↔
      ((pullbackId B).inv.app M ≫ θ g) ≫ (pullbackId B).inv.app M ≫ θ h =
        (pullbackId B).inv.app M ≫ θ (g * h) := by
  rw [PullbackCoherence.map_comp_iff, Category.assoc]
  exact (cancel_epi _).symm

variable {B G}

/-- The comparison map of the unit, on the module at the point. -/
theorem inv_comp_map_one (L : StackModule (classifying B G)) :
    (pullbackId B).inv.app (L.obj (SingleObj.star G)) ≫
      L.map (a := SingleObj.star G) (b := SingleObj.star G) (1 : G) = 𝟙 _ := by
  refine (congrArg (_ ≫ ·) (L.map_id (SingleObj.star G))).trans ?_
  simp [pullbackCongr]

/-- The action on the module at the point, given by a module on the classifying stack. -/
@[simps]
def toAction (L : StackModule (classifying B G)) : Action B.Modules G where
  V := L.obj (SingleObj.star G)
  ρ :=
    { toFun g := (pullbackId B).inv.app (L.obj (SingleObj.star G)) ≫
        L.map (a := SingleObj.star G) (b := SingleObj.star G) (g⁻¹ : G)
      map_one' := by
        rw [inv_one]
        exact inv_comp_map_one L
      map_mul' g h := by
        rw [mul_inv_rev]
        exact ((laws_iff B G (M := L.obj (SingleObj.star G))
          (fun g => L.map (a := SingleObj.star G) (b := SingleObj.star G) g) h⁻¹ g⁻¹).1
            (L.map_comp (a := SingleObj.star G) (b := SingleObj.star G) (c := SingleObj.star G)
              g⁻¹ h⁻¹)).symm }

instance (L : StackModule (classifying B G)) : (toAction L).V.IsQuasicoherent :=
  L.isQuasicoherent (SingleObj.star G)

/-- The module on the classifying stack given by an action on a quasi-coherent module. -/
@[simps]
def ofAction (X : Action B.Modules G) [X.V.IsQuasicoherent] : StackModule (classifying B G) where
  obj _ := X.V
  map g := (pullbackId B).hom.app X.V ≫ X.ρ (show G from g)⁻¹
  isIso_map g :=
    IsIso.comp_isIso' ((pullbackId B).app X.V).isIso_hom (X.ρAut (show G from g)⁻¹).isIso_hom
  map_comp {a b c} g h := by
    refine (laws_iff B G (M := X.V) (fun g => (pullbackId B).hom.app X.V ≫ X.ρ g⁻¹) h g).2 ?_
    have hi (f : X.V ⟶ X.V) : (pullbackId B).inv.app X.V ≫ (pullbackId B).hom.app X.V ≫ f = f :=
      ((pullbackId B).app X.V).inv_hom_id_assoc f
    rw [hi, hi, hi, mul_inv_rev]
    exact (X.ρ.map_mul _ _).symm

/-- The module given by the action that belongs to a module on the classifying stack. -/
theorem ofAction_toAction_map (L : StackModule (classifying B G)) {a b : SingleObj G} (g : a ⟶ b) :
    (ofAction (toAction L)).map g = L.map g := by
  refine (((pullbackId B).app (L.obj (SingleObj.star G))).hom_inv_id_assoc _).trans ?_
  rw [inv_inv]

/-- The action that belongs to the module given by an action. -/
theorem toAction_ofAction_ρ (X : Action B.Modules G) [X.V.IsQuasicoherent] (g : G) :
    (toAction (ofAction X)).ρ g = X.ρ g := by
  refine (((pullbackId B).app X.V).inv_hom_id_assoc _).trans ?_
  rw [inv_inv]

/-- The modules on the classifying stack of a group are the quasi-coherent modules with an action of
the group. -/
def actionEquivalence : StackModule (classifying B G) ≌
    ObjectProperty.FullSubcategory fun X : Action B.Modules G => X.V.IsQuasicoherent where
  functor :=
    { obj L := ⟨toAction L, L.isQuasicoherent (SingleObj.star G)⟩
      map {L L'} φ := ObjectProperty.homMk
        { hom := φ.app (SingleObj.star G)
          comm g := by
            refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _))
            refine (congrArg (_ ≫ ·) (φ.naturality (a := SingleObj.star G)
              (b := SingleObj.star G) (g⁻¹ : G)).symm).trans ((Category.assoc _ _ _).symm.trans ?_)
            exact congrArg (· ≫ _) ((pullbackId B).inv.naturality _).symm } }
  inverse :=
    { obj X := @ofAction _ _ _ X.obj X.property
      map {X X'} ψ :=
        { app _ := ψ.hom.hom
          naturality g := by
            refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
            refine (congrArg (· ≫ _) ((pullbackId B).hom.naturality ψ.hom.hom)).trans
              ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (ψ.hom.comm _).symm)) } }
  unitIso := NatIso.ofComponents
    (fun L => isoMk (fun _ => Iso.refl _) fun {_ b} g =>
      ((congrArg (· ≫ _) ((Scheme.Modules.pullback (𝟙 B)).map_id (L.obj b))).trans
        (Category.id_comp _)).trans ((ofAction_toAction_map L g).trans (Category.comp_id _).symm))
    fun φ => StackModule.hom_ext fun y =>
      (Category.comp_id (φ.app y)).trans (Category.id_comp (φ.app y)).symm
  counitIso := NatIso.ofComponents
    (fun X => ObjectProperty.isoMk _ (Action.mkIso (Iso.refl _) fun g =>
      (Category.comp_id _).trans
        ((@toAction_ofAction_ρ _ _ _ X.obj X.property g).trans (Category.id_comp _).symm)))
    fun ψ => ObjectProperty.hom_ext _ (Action.Hom.ext
      ((Category.comp_id ψ.hom.hom).trans (Category.id_comp ψ.hom.hom).symm))
  functor_unitIso_comp L :=
    ObjectProperty.hom_ext _ (Action.Hom.ext (Category.comp_id (𝟙 (L.obj (SingleObj.star G)))))

end Action

end FurtherNotions.StackDescent
