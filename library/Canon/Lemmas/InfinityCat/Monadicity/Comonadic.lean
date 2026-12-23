/-
The comonadic half of Barr–Beck–Lurie from the monadic half for the opposite adjunction.
-/
import Canon.InfinityCat.Comonad
import Canon.Lemmas.CobordismGeneral.Localisation.NatEquiv
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.Monadicity.OppositeAdjunction
import Canon.Lemmas.InfinityCat.Monadicity.OppositeLimits
import Canon.Lemmas.InfinityCat.Monadicity.OppositeSplit

/-!
# Comonadicity by opposites

A functor with a right adjoint is comonadic when its opposite, which has a left adjoint, is
monadic: comonads and comodules are monads and modules on the opposite, conservativity is
self-dual and split cosimplicial objects with preserved limits become split simplicial objects
with preserved colimits.

## Main results

* `InfinityCat.comonadic_conditions_iff_opposite`
* `InfinityCat.exists_comonadComodules_iff`
* `InfinityCat.natEquiv_comonadEndofunctor`
* `InfinityCat.comonadic_of_monadic_opposite`
-/

universe u

open CategoryTheory SSet Simplicial
open CobordismGeneral.Localisation

namespace InfinityCat

variable {C D X Y : SSet.{u}}

/-- Reversing twice is natural. -/
theorem map_map_doubleOp (f : X ⟶ Y) :
    opFunctor.map (opFunctor.map f) ≫ (opFunctorCompOpFunctorIso.app Y).hom =
      (opFunctorCompOpFunctorIso.app X).hom ≫ f :=
  opFunctorCompOpFunctorIso.hom.naturality f

/-- Natural equivalence of maps of quasicategories passes to the opposite maps. -/
theorem natEquiv_opFunctor_map [Quasicategory X] [Quasicategory Y] {f g : X ⟶ Y}
    (h : NatEquiv f g) : NatEquiv (opFunctor.map f) (opFunctor.map g) :=
  have : Quasicategory X.op := JoyalHorn.quasicategory_op
  have : Quasicategory Y.op := JoyalHorn.quasicategory_op
  natEquiv_symm (natEquiv_of_areNaturallyEquivalent (areNaturallyEquivalent_of_natEquiv h).op)

/-- The map to an opposite has, reversed, the source reversed as its source. -/
theorem comp_doubleOp_eq (f : X.op ⟶ Y) :
    opFunctor.map ((opFunctorCompOpFunctorIso.app X).inv ≫ opFunctor.map f) ≫
      (opFunctorCompOpFunctorIso.app Y).hom = f := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_
  rfl

/-- A functor is conservative and has preserved totalisations of the cosimplicial objects that it
splits exactly when its opposite is conservative and has preserved realisations of the simplicial
objects that it splits. -/
theorem comonadic_conditions_iff_opposite [Quasicategory C] [Quasicategory D] (F : C ⟶ D) :
    (IsConservative F ∧
        ∀ V : CosimplicialObjectIn C, IsFSplit F V → HasPreservedTotalization F V) ↔
      (IsConservative (opFunctor.map F) ∧ ∀ V : SimplicialObjectIn C.op,
        IsGSplit (opFunctor.map F) V → HasPreservedRealization (opFunctor.map F) V) := by
  refine and_congr (isConservative_opFunctor_map_iff F).symm ⟨fun h V hV => ?_, fun h V hV => ?_⟩
  · obtain ⟨V, rfl⟩ := opSimplicialObject_surjective V
    exact (hasPreservedTotalization_iff_opposite F V).1
      (h V ((isGSplit_opSimplicialObject_iff F V).1 hV))
  · exact (hasPreservedTotalization_iff_opposite F V).2
      (h _ ((isGSplit_opSimplicialObject_iff F V).2 hV))

/-- A functor exhibits its source as comodules over a comonad exactly when its opposite exhibits
the opposite as modules over a monad. -/
theorem exists_comonadComodules_iff [Quasicategory C] [Quasicategory D] (F : C ⟶ D) :
    (∃ (T : (comonads D) _⦋0⦌) (e : C ⟶ comonadComodules D T),
        IsEquivalence e ∧ NatEquiv (e ≫ comonadComodulesForget D T) F) ↔
      ∃ (T : (monads D.op) _⦋0⦌) (e : C.op ⟶ monadModules D.op T),
        IsEquivalence e ∧ NatEquiv (e ≫ monadModulesForget D.op T) (opFunctor.map F) := by
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  have : Quasicategory D.op := JoyalHorn.quasicategory_op
  constructor
  · rintro ⟨T, e, he, heF⟩
    refine ⟨opObjEquiv T, opFunctor.map e ≫ (opFunctorCompOpFunctorIso.app _).hom,
      by simpa using he.op.iso_comp_iso (Iso.refl _) (opFunctorCompOpFunctorIso.app _), ?_⟩
    have h := natEquiv_opFunctor_map heF
    exact (congrArg (fun f => NatEquiv f (opFunctor.map F))
      ((opFunctor.map_comp _ _).trans ((congrArg (opFunctor.map e ≫ ·)
        ((opFunctor.map_comp _ _).trans (map_map_doubleOp _))).trans
          (Category.assoc _ _ _).symm))).mp h
  · rintro ⟨T, e, he, heF⟩
    have : Quasicategory (monadModules D.op T) := he.2.1
    refine ⟨opObjEquiv.symm T, (opFunctorCompOpFunctorIso.app C).inv ≫ opFunctor.map e,
      ?_, ?_⟩
    · exact (congrArg IsEquivalence (congrArg (_ ≫ ·) (Category.comp_id _))).mp
        (he.op.iso_comp_iso (opFunctorCompOpFunctorIso.app C).symm (Iso.refl _))
    have h := natEquiv_comp_right
      (natEquiv_comp_left (opFunctorCompOpFunctorIso.app C).inv (natEquiv_opFunctor_map heF))
      (opFunctorCompOpFunctorIso.app D).hom
    exact h

/-- If every monad that exhibits the opposite of `F` as monadic has endofunctor the opposite of
`G ≫ F`, every comonad that exhibits `F` as comonadic has endofunctor `G ≫ F`. -/
theorem natEquiv_comonadEndofunctor [Quasicategory C] [Quasicategory D] (F : C ⟶ D) (G : D ⟶ C)
    (h : ∀ (T : (monads D.op) _⦋0⦌) (e : C.op ⟶ monadModules D.op T),
      IsEquivalence e → NatEquiv (e ≫ monadModulesForget D.op T) (opFunctor.map F) →
        NatEquiv (monadEndofunctor D.op T) (opFunctor.map G ≫ opFunctor.map F))
    (T : (comonads D) _⦋0⦌) (e : C ⟶ comonadComodules D T) (he : IsEquivalence e)
    (heF : NatEquiv (e ≫ comonadComodulesForget D T) F) :
    NatEquiv (comonadEndofunctor D T) (G ≫ F) := by
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  have : Quasicategory D.op := JoyalHorn.quasicategory_op
  have h' := natEquiv_opFunctor_map heF
  have h'' := h (opObjEquiv T) (opFunctor.map e ≫ (opFunctorCompOpFunctorIso.app _).hom)
    (by simpa using he.op.iso_comp_iso (Iso.refl _) (opFunctorCompOpFunctorIso.app _))
    ((congrArg (fun f => NatEquiv f (opFunctor.map F))
      ((opFunctor.map_comp _ _).trans ((congrArg (opFunctor.map e ≫ ·)
        ((opFunctor.map_comp _ _).trans (map_map_doubleOp _))).trans
          (Category.assoc _ _ _).symm))).mp h')
  have key := natEquiv_comp_left (opFunctorCompOpFunctorIso.app D).inv
    (natEquiv_comp_right (natEquiv_opFunctor_map h'') (opFunctorCompOpFunctorIso.app D).hom)
  have e₂ : (opFunctorCompOpFunctorIso.app D).inv ≫
      opFunctor.map (opFunctor.map G ≫ opFunctor.map F) ≫
        (opFunctorCompOpFunctorIso.app D).hom = G ≫ F :=
    (congrArg (fun f => _ ≫ opFunctor.map f ≫ _) (opFunctor.map_comp G F).symm).trans
      ((congrArg (_ ≫ ·) (map_map_doubleOp (G ≫ F))).trans (Iso.inv_hom_id_assoc _ _))
  rw [comonadEndofunctor]
  exact (congrArg (NatEquiv _) e₂).mp key

/-- The comonadicity theorem for a functor `F` with a right adjoint `G` is the monadicity theorem
for `Fᵒᵖ`, whose left adjoint is `Gᵒᵖ`. -/
theorem comonadic_of_monadic_opposite {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (adj : Adjunction F G)
    (h : ∀ {C' D' : SSet.QCat.{u}} {F' : C' ⟶ D'} {G' : D' ⟶ C'}, Adjunction F' G' →
      ((IsConservative G'.hom ∧
            ∀ V : SimplicialObjectIn D'.obj, IsGSplit G'.hom V →
              HasPreservedRealization G'.hom V) ↔
          ∃ (T : (monads C'.obj) _⦋0⦌) (e : D'.obj ⟶ monadModules C'.obj T),
            IsEquivalence e ∧ SSet.NatEquiv (e ≫ monadModulesForget C'.obj T) G'.hom) ∧
        ∀ (T : (monads C'.obj) _⦋0⦌) (e : D'.obj ⟶ monadModules C'.obj T),
          IsEquivalence e → SSet.NatEquiv (e ≫ monadModulesForget C'.obj T) G'.hom →
            SSet.NatEquiv (monadEndofunctor C'.obj T) (F'.hom ≫ G'.hom)) :
    ((∃ (T : (comonads D.obj) _⦋0⦌) (e : C.obj ⟶ comonadComodules D.obj T),
          IsEquivalence e ∧ SSet.NatEquiv (e ≫ comonadComodulesForget D.obj T) F.hom) ↔
        IsConservative F.hom ∧
          ∀ V : CosimplicialObjectIn C.obj, IsFSplit F.hom V → HasPreservedTotalization F.hom V) ∧
      ∀ (T : (comonads D.obj) _⦋0⦌) (e : C.obj ⟶ comonadComodules D.obj T),
        IsEquivalence e → SSet.NatEquiv (e ≫ comonadComodulesForget D.obj T) F.hom →
          SSet.NatEquiv (comonadEndofunctor D.obj T) (G.hom ≫ F.hom) := by
  have : Quasicategory C.obj := C.property
  have : Quasicategory D.obj := D.property
  obtain ⟨h₁, h₂⟩ := h adj.op
  exact ⟨(exists_comonadComodules_iff F.hom).trans
      (h₁.symm.trans (comonadic_conditions_iff_opposite F.hom).symm),
    natEquiv_comonadEndofunctor F.hom G.hom h₂⟩

end InfinityCat
