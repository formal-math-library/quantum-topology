import Canon.LanglandsStatement.SatakeTorus.Crystals
import Canon.Lemmas.DerivedGeometry.ModuleDescentBaseChange
import Mathlib.CategoryTheory.Yoneda

/-!
# Quasi-coherent modules on an affine functor of points

A point that maps uniquely to every other point determines a quasi-coherent module: a map of such
modules is the same as a linear map of the values there.  For the functor corepresented by an
algebra `B` this point is the identity of `B`, and every `B`-module occurs, by base change.  So
quasi-coherent modules on `Spec B` are the `B`-modules.

## Main results

* `bijective_valueMap_of_initialPoint`: maps are determined by the value at an initial point.
* `bijective_valueMap_affine`, `exists_value_affine`: quasi-coherent modules on the functor
  corepresented by `B` are `B`-modules.
-/

noncomputable section

universe u w

open CategoryTheory Opposite TensorProduct
open scoped ChangeOfRings

namespace StatementNotions.SatakeTorus.AffineFunctor

variable {k : Type u} [CommRing k]

/-- **An initial point determines the module**: if one point maps uniquely to each point, maps of
quasi-coherent modules are the linear maps of their values there. -/
theorem bijective_valueMap_of_initialPoint {G : CommAlgCat.{u} k ⥤ Type w}
    {X₀ : ((G.Elements)ᵒᵖ)ᵒᵖ} (hX₀ : Limits.IsInitial X₀) (A C : QuasicoherentModule G) :
    Function.Bijective fun φ : A ⟶ C => φ.hom.app X₀ := by
  let adj {Y : ((G.Elements)ᵒᵖ)ᵒᵖ} :=
    ModuleCat.extendRestrictScalarsAdj ((affineRing G).map (hX₀.to Y)).hom
  have det : ∀ {Y} (N : ModuleCat ((affineRing G).obj Y))
      (p q : A.obj.obj Y ⟶ N),
      A.obj.map (hX₀.to Y) ≫ (ModuleCat.restrictScalars _).map p =
        A.obj.map (hX₀.to Y) ≫ (ModuleCat.restrictScalars _).map q → p = q := by
    intro Y N p q h
    have := A.property (hX₀.to Y)
    refine (cancel_epi ((adj.homEquiv _ _).symm (A.obj.map (hX₀.to Y)))).1 ?_
    rw [← Adjunction.homEquiv_naturality_right_symm, ← Adjunction.homEquiv_naturality_right_symm]
    exact congrArg _ h
  constructor
  · intro φ ψ h
    refine ObjectProperty.hom_ext _ (PresheafOfModules.Hom.ext (funext fun Y => det _ _ _ ?_))
    exact (φ.hom.naturality (hX₀.to Y)).trans
      ((congrArg (fun z => z ≫ _) h).trans (ψ.hom.naturality (hX₀.to Y)).symm)
  · intro g
    have := fun Y => A.property (hX₀.to Y)
    let lift : ∀ Y, A.obj.obj Y ⟶ C.obj.obj Y := fun Y =>
      inv ((adj.homEquiv _ _).symm (A.obj.map (hX₀.to Y))) ≫
        (adj.homEquiv _ _).symm (g ≫ C.obj.map (hX₀.to Y))
    have hlift : ∀ Y, A.obj.map (hX₀.to Y) ≫ (ModuleCat.restrictScalars _).map (lift Y) =
        g ≫ C.obj.map (hX₀.to Y) := fun Y => by
      apply (adj.homEquiv _ _).symm.injective
      refine (Adjunction.homEquiv_naturality_right_symm adj _ _).trans ?_
      exact IsIso.hom_inv_id_assoc _ _
    have natBase : ∀ {Y Z} (f : Y ⟶ Z) (a : A.obj.obj X₀),
        lift Z (A.obj.map f (A.obj.map (hX₀.to Y) a)) =
          C.obj.map f (lift Y (A.obj.map (hX₀.to Y) a)) := by
      intro Y Z f a
      have e := hX₀.hom_ext (hX₀.to Y ≫ f) (hX₀.to Z)
      have hY := congrArg (fun z => z.hom a) (hlift Y)
      have hZ := congrArg (fun z => z.hom a) (hlift Z)
      refine (congrArg (lift Z) ((A.obj.congr_map_apply e.symm a).trans
        (A.obj.map_comp_apply (hX₀.to Y) f a)).symm).trans ?_
      refine hZ.trans ?_
      refine ((C.obj.congr_map_apply e.symm (g a)).trans
        (C.obj.map_comp_apply (hX₀.to Y) f (g a))).trans ?_
      exact congrArg (C.obj.map f) hY.symm
    refine ⟨ObjectProperty.homMk { app := lift, naturality := fun {Y Z} f => ?_ }, ?_⟩
    · refine det (N := (ModuleCat.restrictScalars _).obj (C.obj.obj Z)) _ _ ?_
      exact ModuleCat.hom_ext (LinearMap.ext fun a => natBase f a)
    · refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
      have h := congrArg (fun z => z.hom a) (hlift X₀)
      have e : hX₀.to X₀ = 𝟙 _ := hX₀.hom_ext _ _
      refine Eq.trans (congrArg (lift _) ?_) (h.trans ?_)
      · exact ((A.obj.congr_map_apply e a).trans (by simp; rfl)).symm
      · exact (C.obj.congr_map_apply e (g a)).trans (by simp; rfl)

section BaseChange

variable {B R S : Type u} [CommRing B] [CommRing R] [CommRing S]

/-- The comparison of base change in two steps with base change fixes the members `1 ⊗ m`. -/
theorem baseChangeIso_one_tmul (p : B →+* R) (f : R →+* S) (q : B →+* S) (h : f.comp p = q)
    (M : ModuleCat.{u} B) (m : M) :
    (DerivedGeometry.baseChangeIso h.symm M).hom ((1 : S) ⊗ₜ[R,f] ((1 : R) ⊗ₜ[B,p] m)) =
      (1 : S) ⊗ₜ[B,q] m := by
  subst h
  refine (congrArg _ (ModuleCat.extendScalarsComp_hom_app_one_tmul p f M m).symm).trans ?_
  exact congrArg (fun z => z.hom ((1 : S) ⊗ₜ[B,f.comp p] m))
    (((ModuleCat.extendScalarsComp p f).app M).hom_inv_id)

end BaseChange

variable {B : CommAlgCat.{u} k}

/-- The point `𝟙 B` of the functor corepresented by `B`. -/
def univPoint (B : CommAlgCat.{u} k) : (((coyoneda.obj (op B)).Elements)ᵒᵖ)ᵒᵖ :=
  op (op ⟨B, 𝟙 B⟩)

/-- The universal point maps uniquely to every point. -/
def univPointIsInitial (B : CommAlgCat.{u} k) : Limits.IsInitial (univPoint B) :=
  Limits.IsInitial.ofUniqueHom
    (fun Y => Quiver.Hom.op (Quiver.Hom.op
      ⟨Y.unop.unop.2, Category.id_comp (Y.unop.unop.2 : B ⟶ _)⟩))
    fun _ f => Quiver.Hom.unop_inj (Quiver.Hom.unop_inj (CategoryOfElements.ext _ _ _
      ((Category.id_comp _).symm.trans f.unop.unop.2)))

/-- The map `B → R` of a point of the functor corepresented by `B`. -/
def pointMap (X : (((coyoneda.obj (op B)).Elements)ᵒᵖ)ᵒᵖ) :
    B →+* (affineRing (coyoneda.obj (op B))).obj X :=
  ((forget₂ (CommAlgCat.{u} k) CommRingCat.{u}).map (X.unop.unop.2 : B ⟶ _)).hom

theorem pointMap_comp {X Y : (((coyoneda.obj (op B)).Elements)ᵒᵖ)ᵒᵖ} (f : X ⟶ Y) :
    ((affineRing (coyoneda.obj (op B))).map f).hom.comp (pointMap X) = pointMap Y :=
  congrArg (fun g : B ⟶ Y.unop.unop.1 =>
    ((forget₂ (CommAlgCat.{u} k) CommRingCat.{u}).map g).hom) f.unop.unop.2

/-- The transition map of the base changes of a module along a map of points. -/
def baseChangeMap (M : ModuleCat.{u} B) {X Y : (((coyoneda.obj (op B)).Elements)ᵒᵖ)ᵒᵖ}
    (f : X ⟶ Y) :
    (ModuleCat.extendScalars (pointMap X)).obj M ⟶
      (ModuleCat.restrictScalars ((affineRing (coyoneda.obj (op B))).map f).hom).obj
        ((ModuleCat.extendScalars (pointMap Y)).obj M) :=
  (ModuleCat.extendRestrictScalarsAdj ((affineRing (coyoneda.obj (op B))).map f).hom).homEquiv _ _
    (DerivedGeometry.baseChangeIso (pointMap_comp f).symm M).hom

theorem baseChangeMap_one_tmul (M : ModuleCat.{u} B)
    {X Y : (((coyoneda.obj (op B)).Elements)ᵒᵖ)ᵒᵖ} (f : X ⟶ Y) (m : M) :
    (baseChangeMap M f).hom
        ((1 : (affineRing (coyoneda.obj (op B))).obj X) ⊗ₜ[B,pointMap X] m) =
      (1 : (affineRing (coyoneda.obj (op B))).obj Y) ⊗ₜ[B,pointMap Y] m :=
  baseChangeIso_one_tmul _ _ _ (pointMap_comp f) M m

/-- The family of base changes of a `B`-module. -/
def baseChangeModules (M : ModuleCat.{u} B) : AffineModules (coyoneda.obj (op B)) where
  obj X := ((ModuleCat.extendScalars (pointMap X)).obj M :)
  map f := baseChangeMap M f
  map_id X := ModuleCat.ExtendScalars.hom_ext fun m => baseChangeMap_one_tmul M (𝟙 X) m
  map_comp f g := ModuleCat.ExtendScalars.hom_ext fun m =>
    (baseChangeMap_one_tmul M (f ≫ g) m).trans ((baseChangeMap_one_tmul M g m).symm.trans
      (congrArg (baseChangeMap M g).hom (baseChangeMap_one_tmul M f m).symm))

theorem isCartesian_baseChangeModules (M : ModuleCat.{u} B) :
    IsCartesianModule _ (baseChangeModules M) := fun X Y f => by
  change IsIso (((ModuleCat.extendRestrictScalarsAdj _).homEquiv _ _).symm (baseChangeMap M f))
  rw [baseChangeMap, Equiv.symm_apply_apply]
  infer_instance

/-- **Affine base**: on the functor corepresented by `B` a map of quasi-coherent modules is the
same as a map of the values at the universal point. -/
theorem bijective_valueMap_affine (A C : QuasicoherentModule (coyoneda.obj (op B))) :
    Function.Bijective fun φ : A ⟶ C => φ.hom.app (univPoint B) :=
  bijective_valueMap_of_initialPoint (univPointIsInitial B) A C

/-- **Affine base**: every `B`-module is the value at the universal point of a quasi-coherent
module on the functor corepresented by `B`. -/
theorem exists_value_affine (M : ModuleCat.{u} B) :
    ∃ A : QuasicoherentModule (coyoneda.obj (op B)),
      Nonempty (A.obj.obj (univPoint B) ≅ M) :=
  ⟨⟨baseChangeModules M, isCartesian_baseChangeModules M⟩,
    ⟨(ModuleCat.extendScalarsId B).app M⟩⟩

end StatementNotions.SatakeTorus.AffineFunctor

end
