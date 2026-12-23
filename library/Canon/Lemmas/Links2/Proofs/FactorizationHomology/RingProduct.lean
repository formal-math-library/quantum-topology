/-
The product of two rings in two layers is the functor of the operation that glues them.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.RingLayers
import Canon.Lemmas.Links2.OperationFunctor.TwoInputs
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# The product of two rings

In two layers on an overlap the proofs of the theorems on factorization homology glue two rings, for
instance two annuli, one around the other.  This gives the functor of two variables
`RingLayers.mul`.  It is the official functor of the operation that glues the two rings.

## Main results

* `Published2.Links.FactorizationHomology.toPseudofunctor`: the values as a pseudofunctor.
* `Published2.Links.FactorizationHomology.isOperationFunctor_iff_nonempty_mul_iso`
-/

universe v u vC uC w

open CategoryTheory Bicategory FactorizationHomology FactorizationHomology.Bridge

noncomputable section

namespace Published2.Links.FactorizationHomology

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop}

section Laws

variable (F : DiskFunctor.{v, u} hC P) {D₀ D₁ D₂ D₃ : {D : C // P D}}

theorem app_associator (f : D₀.1 ⟶ D₁.1) (g : D₁.1 ⟶ D₂.1) (h : D₂.1 ⟶ D₃.1)
    {e e' : D₀.1 ⟶ D₃.1} (w : (f ≫ g) ≫ h = e) (w' : f ≫ g ≫ h = e') (x : F.obj D₀) :
    (F.mapComp _ h e w).hom.app x ≫ (F.app h).map ((F.mapComp f g _ rfl).hom.app x) ≫
      𝟙 _ ≫ (F.mapComp g h _ rfl).inv.app ((F.app f).obj x) ≫ (F.mapComp f _ e' w').inv.app x =
        eqToHom (by rw [← w, ← w', Category.assoc]) := by
  obtain rfl : e = e' := w.symm.trans ((Category.assoc _ _ _).trans w')
  rw [Category.id_comp, reassoc_of% F.mapComp_assoc f g h _ _ _ rfl rfl w w' x]
  simp

theorem app_leftUnitor (f : D₀.1 ⟶ D₁.1) {e : D₀.1 ⟶ D₁.1} (w : 𝟙 _ ≫ f = e) (x : F.obj D₀) :
    (F.mapComp _ f e w).hom.app x ≫ (F.app f).map ((F.mapId D₀).hom.app x) ≫ 𝟙 _ =
      eqToHom (by rw [← w, Category.id_comp]; rfl) := by
  obtain rfl : f = e := (Category.id_comp _).symm.trans w
  exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans (F.mapId_comp f x)

theorem app_rightUnitor (f : D₀.1 ⟶ D₁.1) {e : D₀.1 ⟶ D₁.1} (w : f ≫ 𝟙 _ = e) (x : F.obj D₀) :
    (F.mapComp f _ e w).hom.app x ≫ (F.mapId D₁).hom.app ((F.app f).obj x) ≫ 𝟙 _ =
      eqToHom (by rw [← w, Category.comp_id]; rfl) := by
  obtain rfl : f = e := (Category.comp_id _).symm.trans w
  exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans (F.mapComp_id f x)

/-- The categories of the objects and the functors of the morphisms, as a pseudofunctor. -/
def toPseudofunctor : LocallyDiscrete (ObjectProperty.FullSubcategory P) ⥤ᵖ Cat.{v, u} :=
  let s (D : ObjectProperty.FullSubcategory P) : {D : C // P D} := ⟨D.1, D.2⟩
  LocallyDiscrete.mkPseudofunctor (B₀ := ObjectProperty.FullSubcategory P) (C := Cat.{v, u})
    (fun D => F.obj (s D)) (fun {a b} f => (F.app (X := s a) (Y := s b) f.hom).toCatHom)
    (fun D => Cat.Hom.isoMk (F.mapId (s D)))
    (fun {a b c} f g => Cat.Hom.isoMk
      (F.mapComp (D := s a) (D' := s b) (D'' := s c) f.hom g.hom _ rfl))
    (fun {a b c d} f g h => Cat.Hom₂.ext (NatTrans.ext (funext fun x =>
      (app_associator F (D₀ := s a) (D₁ := s b) (D₂ := s c) (D₃ := s d) f.hom g.hom h.hom rfl rfl
        x).trans (Cat.eqToHom_app _ _ _ x).symm)))
    (fun {a b} f => Cat.Hom₂.ext (NatTrans.ext (funext fun x =>
      (app_leftUnitor F (D₀ := s a) (D₁ := s b) f.hom rfl x).trans
        (Cat.eqToHom_app _ _ _ x).symm)))
    (fun {a b} f => Cat.Hom₂.ext (NatTrans.ext (funext fun x =>
      (app_rightUnitor F (D₀ := s a) (D₁ := s b) f.hom rfl x).trans
        (Cat.eqToHom_app _ _ _ x).symm)))

end Laws

/-- An object as an object of the source of the pseudofunctor. -/
abbrev sourceObj (D : {D : C // P D}) : LocallyDiscrete (ObjectProperty.FullSubcategory P) :=
  ⟨⟨D.1, D.2⟩⟩

/-- A morphism as a morphism of the source of the pseudofunctor. -/
abbrev sourceHom {D D' : {D : C // P D}} (f : D.1 ⟶ D'.1) : sourceObj D ⟶ sourceObj D' :=
  Quiver.Hom.toLoc (ObjectProperty.homMk f)

/-- The functor of two variables that `H` gives on pairs, for an equivalence `Q` with pairs. -/
theorem nonempty_curry_inv_comp_iso_iff {X Y Z V : Type*} [Category X] [Category Y] [Category Z]
    [Category V] (Q : Z ⥤ X × Y) [Q.IsEquivalence] (H : Z ⥤ V) (T : X ⥤ Y ⥤ V) :
    Nonempty (Functor.curry.obj (Q.inv ⋙ H) ≅ T) ↔ Nonempty (Q ⋙ Functor.uncurry.obj T ≅ H) :=
  ⟨fun ⟨i⟩ => ⟨Functor.isoWhiskerLeft Q (Functor.uncurry.mapIso i.symm ≪≫
      Functor.currying.counitIso.app (Q.inv ⋙ H)) ≪≫
        Functor.isoWhiskerRight Q.asEquivalence.unitIso.symm H⟩,
    fun ⟨i⟩ => ⟨Functor.curry.mapIso (Functor.isoWhiskerLeft Q.inv i.symm ≪≫
      Functor.isoWhiskerRight Q.asEquivalence.counitIso (Functor.uncurry.obj T)) ≪≫
        Functor.currying.unitIso.symm.app T⟩⟩

variable {F : DiskFunctor.{w, w + 1} hC P} {G : DiskFunctor.RingOverlap F}

/-- **The product of two rings is the official functor of the operation that glues them.**  A
functor `T` of two rings is the functor `⊗_f` of the morphism `f` that glues two rings if and only
if it is isomorphic to `RingLayers.mul`. -/
theorem isOperationFunctor_iff_nonempty_mul_iso (L : DiskFunctor.RingLayers G)
    (T : F.obj G.ring ⥤ F.obj G.ring ⥤ F.obj G.ring) :
    IsOperationFunctor (toPseudofunctor F)
        (fun b => sourceHom (bif b then L.pairRings.snd else L.pairRings.fst))
        (sourceHom L.glueRings)
        ((Pi.eval _ false).prod' (Pi.eval _ true) ⋙ Functor.uncurry.obj T) ↔
      Nonempty (L.mul ≅ T) :=
  (isOperationFunctor_bool_iff (toPseudofunctor F) (Z := fun _ => sourceObj G.ring)
    (fun b => sourceHom (bif b then L.pairRings.snd else L.pairRings.fst)) (sourceHom L.glueRings)
    T).trans ((and_iff_right L.pairRings.isEquivalence).trans
      (nonempty_curry_inv_comp_iso_iff ((F.app L.pairRings.fst).prod' (F.app L.pairRings.snd))
        (F.app L.glueRings) T).symm)

end Published2.Links.FactorizationHomology

end
