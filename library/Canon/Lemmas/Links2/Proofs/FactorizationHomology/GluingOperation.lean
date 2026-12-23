/-
Gluing an object of a disc functor to another is the functor of an operation.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.RingOverlap
import Canon.Lemmas.Links2.OperationFunctor.TwoInputs
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-!
# Gluing as the functor of an operation

The proofs of the theorems on factorization homology read a map as categories for the objects,
functors for their morphisms and natural isomorphisms for the paths of morphisms. Without the paths
this is a pseudofunctor, and the functors of two variables that the proofs get by gluing are the
official functors of the operations.

## Main definitions

* `Published2.Links.FactorizationHomology.diskPseudofunctor`: the pseudofunctor of a disc functor.

## Main results

* `Published2.Links.FactorizationHomology.isOperationFunctor_iff_along`: the functor of two
  variables of a morphism out of a pair.
* `Published2.Links.FactorizationHomology.isOperationFunctor_iff_actIn`: the ring glued to the
  marked object, on an overlap.
-/

universe v u vC uC

open CategoryTheory Bicategory FactorizationHomology.Bridge

noncomputable section

namespace Published2.Links.FactorizationHomology

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} (F : DiskFunctor.{v, u} hC P)

section Comparison

variable {W X Y Z : {D : C // P D}} (e : W.1 ⟶ X.1) (f : X.1 ⟶ Y.1) (g : Y.1 ⟶ Z.1)

/-- The comparisons of a composite under two names. -/
theorem mapComp_hom_app_eq {h h' : X.1 ⟶ Z.1} (w : f ≫ g = h) (w' : f ≫ g = h') (x : F.obj X) :
    (F.mapComp f g h w).hom.app x =
      eqToHom (by rw [← w, ← w']) ≫ (F.mapComp f g h' w').hom.app x := by
  subst w w'
  exact (Category.id_comp _).symm

/-- The comparisons of three composites are associative. -/
theorem mapComp_assoc_eqToHom (x : F.obj W) :
    (F.mapComp (e ≫ f) g _ rfl).hom.app x ≫ (F.app g).map ((F.mapComp e f _ rfl).hom.app x) ≫
      (F.mapComp f g _ rfl).inv.app ((F.app e).obj x) ≫ (F.mapComp e (f ≫ g) _ rfl).inv.app x =
        eqToHom (by rw [Category.assoc]) := by
  have h := F.mapComp_assoc e f g _ _ _ rfl rfl rfl (Category.assoc _ _ _).symm x
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  rw [mapComp_hom_app_eq F e (f ≫ g) _ rfl]
  simp

/-- The comparison of a composite with an identity before it. -/
theorem mapId_comp_eqToHom (x : F.obj X) :
    (F.mapComp (𝟙 X.1) f _ rfl).hom.app x ≫ (F.app f).map ((F.mapId X).hom.app x) =
      eqToHom (by rw [Category.id_comp]; rfl) := by
  rw [mapComp_hom_app_eq F (𝟙 X.1) f rfl (Category.id_comp f), Category.assoc, F.mapId_comp,
    Category.comp_id]

/-- The comparison of a composite with an identity after it. -/
theorem mapComp_id_eqToHom (x : F.obj X) :
    (F.mapComp f (𝟙 Y.1) _ rfl).hom.app x ≫ (F.mapId Y).hom.app ((F.app f).obj x) =
      eqToHom (by rw [Category.comp_id]; rfl) := by
  rw [mapComp_hom_app_eq F f (𝟙 Y.1) rfl (Category.comp_id f), Category.assoc, F.mapComp_id]
  exact Category.comp_id _

end Comparison

/-- The pseudofunctor of a disc functor, which forgets the paths of morphisms. -/
def diskPseudofunctor : LocallyDiscrete (ObjectProperty.FullSubcategory P) ⥤ᵖ Cat.{v, u} :=
  LocallyDiscrete.mkPseudofunctor (fun D => F.obj ⟨D.obj, D.property⟩)
    (fun {D D'} f => (F.app (X := ⟨D.obj, D.property⟩) (Y := ⟨D'.obj, D'.property⟩) f.hom).toCatHom)
    (fun D => Cat.Hom.isoMk (F.mapId _))
    (fun {D D' D''} f g => Cat.Hom.isoMk (F.mapComp (D := ⟨D.obj, D.property⟩)
      (D' := ⟨D'.obj, D'.property⟩) (D'' := ⟨D''.obj, D''.property⟩) f.hom g.hom (f ≫ g).hom rfl))
    (fun {D₀ D₁ D₂ D₃} f g h => by
      ext x
      refine Eq.trans ?_ (Cat.eqToHom_app _ _ _ x).symm
      exact (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.id_comp _))).trans
        (mapComp_assoc_eqToHom F (W := ⟨D₀.obj, D₀.property⟩) (X := ⟨D₁.obj, D₁.property⟩)
          (Y := ⟨D₂.obj, D₂.property⟩) (Z := ⟨D₃.obj, D₃.property⟩) f.hom g.hom h.hom x))
    (fun {D D'} f => by
      ext x
      refine Eq.trans ?_ (Cat.eqToHom_app _ _ _ x).symm
      exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans
        (mapId_comp_eqToHom F (X := ⟨D.obj, D.property⟩) (Y := ⟨D'.obj, D'.property⟩) f.hom x))
    (fun {D D'} f => by
      ext x
      refine Eq.trans ?_ (Cat.eqToHom_app _ _ _ x).symm
      exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans
        (mapComp_id_eqToHom F (X := ⟨D.obj, D.property⟩) (Y := ⟨D'.obj, D'.property⟩) f.hom x))

/-- An object of a disc functor, as one of its pseudofunctor. -/
abbrev diskObj (X : {D : C // P D}) : LocallyDiscrete (ObjectProperty.FullSubcategory P) :=
  ⟨⟨X.1, X.2⟩⟩

/-- A morphism of a disc functor, as one of its pseudofunctor. -/
abbrev diskHom {X Y : {D : C // P D}} (f : X.1 ⟶ Y.1) : diskObj X ⟶ diskObj Y :=
  ⟨ObjectProperty.homMk f⟩

variable {F} {X Y Z V : {D : C // P D}}

/-- The two morphisms that make an object a pair. -/
def pairingHom (π : F.Pairing X Y Z) : ∀ b, diskObj Z ⟶ diskObj (cond b Y X)
  | false => diskHom π.fst
  | true => diskHom π.snd

/-- **Gluing is the functor of an operation.** Let `Z` be the pair of `X` and `Y` for a disc
functor. The official functors of the operation `h : Z ⟶ V`, for the two morphisms from `Z` to `X`
and to `Y`, are exactly those isomorphic to the functor of two variables `π.along h` of the
proofs. -/
theorem isOperationFunctor_iff_along (π : F.Pairing X Y Z) (h : Z.1 ⟶ V.1)
    (T : (∀ b, (diskPseudofunctor F).obj (diskObj (cond b Y X))) ⥤
      (diskPseudofunctor F).obj (diskObj V)) :
    IsOperationFunctor (diskPseudofunctor F) (pairingHom π) (diskHom h) T ↔
      Nonempty (T ≅ (Pi.eval (fun b =>
          (diskPseudofunctor F).obj (diskObj (cond b Y X))) false).prod' (Pi.eval _ true) ⋙
        Functor.uncurry.obj (π.along h)) := by
  let Q := (F.app π.fst).prod' (F.app π.snd)
  obtain ⟨hP, ⟨i₀⟩⟩ := (isOperationFunctor_bool_iff (diskPseudofunctor F) (pairingHom π) (diskHom h)
    (π.along h)).2 ⟨π.isEquivalence, ⟨Functor.isoWhiskerLeft Q
      (Functor.currying.counitIso.app (Q.inv ⋙ F.app h)) ≪≫
        Functor.isoWhiskerRight Q.asEquivalence.unitIso.symm (F.app h)⟩⟩
  exact ⟨fun ⟨_, ⟨i⟩⟩ => ⟨((Functor.whiskeringLeft _ _ _).obj _).preimageIso (i ≪≫ i₀.symm)⟩,
    fun ⟨i⟩ => ⟨hP, ⟨Functor.isoWhiskerLeft _ i ≪≫ i₀⟩⟩⟩

/-- **The action on an overlap is the functor of an operation.** On every overlap of two gluings,
the functor `RingOverlap.actIn`, which glues the ring to the marked object, is up to isomorphism the
official functor of the operation that attaches the ring. -/
theorem isOperationFunctor_iff_actIn (G : DiskFunctor.RingOverlap F)
    (T : (∀ b, (diskPseudofunctor F).obj (diskObj (cond b G.ring G.right₀))) ⥤
      (diskPseudofunctor F).obj (diskObj G.right₀)) :
    IsOperationFunctor (diskPseudofunctor F) (pairingHom G.pairIn) (diskHom G.attachIn) T ↔
      Nonempty (T ≅ (Pi.eval (fun b =>
          (diskPseudofunctor F).obj (diskObj (cond b G.ring G.right₀))) false).prod'
            (Pi.eval _ true) ⋙
        Functor.uncurry.obj G.actIn) :=
  isOperationFunctor_iff_along G.pairIn G.attachIn T

end Published2.Links.FactorizationHomology

end
