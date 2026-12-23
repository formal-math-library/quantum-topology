import Canon.Lemmas.FurtherNotions.AssociatedMap.Actions

/-!
# Restriction of strict actions

A natural action on a fibration over the nerve of a category restricts along functors to the
category.

## Main definitions

* `FurtherNotions.AssociatedMap.StrictAction.restrict`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

noncomputable section

namespace FurtherNotions.AssociatedMap

variable {I I' : Type u} [Category.{0} I] [Category.{0} I'] {G : I ⥤ CatObj.{u}} {X : SSet.{u}}
  {q : X ⟶ (nerve I : SSet.{u})} (τ : StrictAction G q) (c : I' ⥤ I)

/-- The maps out of an index of the source act on the base change. -/
def StrictAction.restrictAct (i : I') :
    (G.obj (c.obj i)).carrier ⊗ nerve (Under i) ⟶ pullback q (nerveMap c) :=
  pullback.lift ((G.obj (c.obj i)).carrier ◁ nerveMap (Under.post c) ≫ τ.act (c.obj i))
    (snd _ _ ≫ nerveMap (Under.forget i)) (by
      rw [Category.assoc, τ.act_proj]
      rfl)

/-- The action of the maps in the source. -/
theorem StrictAction.restrictAct_fst (i : I') : τ.restrictAct c i ≫ pullback.fst _ _ =
    (G.obj (c.obj i)).carrier ◁ nerveMap (Under.post c) ≫ τ.act (c.obj i) :=
  pullback.lift_fst _ _ _

/-- The action of the maps in the source lies over them. -/
theorem StrictAction.restrictAct_snd (i : I') : τ.restrictAct c i ≫ pullback.snd _ _ =
    snd _ _ ≫ nerveMap (Under.forget i) :=
  pullback.lift_snd _ _ _

/-- Maps out of an index are sent forward compatibly with composition. -/
theorem post_map {i j : I'} (f : i ⟶ j) :
    Under.post (X := j) c ⋙ Under.map (c.map f) = Under.map f ⋙ Under.post c := by
  have h₀ : ∀ φ, (Under.post (X := j) c ⋙ Under.map (c.map f)).obj φ =
      (Under.map f ⋙ Under.post c).obj φ := fun φ =>
    congrArg Under.mk (c.map_comp f φ.hom).symm
  refine CategoryTheory.Functor.ext h₀ fun φ ψ h => Under.UnderMorphism.ext ?_
  rw [Under.comp_right, Under.comp_right, Under.eqToHom_right, Under.eqToHom_right]
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- **Actions restrict along functors.** -/
def StrictAction.restrict : StrictAction (c ⋙ G) (pullback.snd q (nerveMap c)) where
  act := τ.restrictAct c
  act_proj := τ.restrictAct_snd c
  act_natural {i j} f := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, τ.restrictAct_fst, τ.restrictAct_fst]
      refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_
      refine (τ.act_map (c.map f) x.1 ((nerveMap (Under.post c)).app n x.2)).trans ?_
      exact congrArg (fun L : Under j ⥤ Under (c.obj i) => (τ.act (c.obj i)).app n
        (x.1, (nerveMap L).app n x.2)) (post_map c f)
    · rw [Category.assoc, Category.assoc, τ.restrictAct_snd, τ.restrictAct_snd]
      rfl
  isCoCartesianEdge_act i x v hx := by
    refine IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback q (nerveMap c)) ?_
    refine (congrArg (IsCoCartesianEdge q) (congrArg
      (fun φ : (G.obj (c.obj i)).carrier ⊗ nerve (Under i) ⟶ X => φ.app _ (x, v))
        (τ.restrictAct_fst c i))).mpr ?_
    exact τ.isCoCartesianEdge_act (c.obj i) x _ hx
  exists_isEquivalence i := by
    obtain ⟨J, hJ, hJ'⟩ := τ.exists_isEquivalence (c.obj i)
    obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback (IsPullback.of_hasPullback q (nerveMap c))
      (s := nerveEquiv.symm i) (v := nerveEquiv.symm (c.obj i)) (ComposableArrows.ext₀ rfl)
    have := hJ.2.1
    have hi : e.inv ≫ (fibre (pullback.snd q (nerveMap c)) (nerveEquiv.symm i)).ι ≫
        pullback.fst _ _ = (fibre q _).ι := by
      rw [← he, Iso.inv_hom_id_assoc]
    have h₁ : (nerveMap (Under.post c)).app (op ⦋0⦌) (nerveEquiv.symm (Under.mk (𝟙 i))) =
        (nerveEquiv.symm (Under.mk (𝟙 (c.obj i))) : (nerve (Under (c.obj i))) _⦋0⦌) :=
      ComposableArrows.ext₀ (congrArg Under.mk (c.map_id i))
    refine ⟨J ≫ e.inv, hJ.comp (isEquivalence_of_isIso e.inv), pullback.hom_ext ?_ ?_⟩
    · refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
        ((congrArg (J ≫ ·) hi).trans (hJ'.trans (Eq.trans ?_ (Category.assoc _ _ _).symm))))
      refine Eq.trans ?_ (congrArg (_ ≫ ·) (τ.restrictAct_fst c i)).symm
      rw [← h₁]
      rfl
    · refine (Category.assoc _ _ _).trans (((congrArg ((J ≫ e.inv) ≫ ·) (fibre_ι_comp _ _)).trans
        (SSet.comp_const _ _)).trans (Eq.trans ?_ ((congrArg (_ ≫ ·)
          (τ.restrictAct_snd c i)).symm.trans (Category.assoc _ _ _).symm)))
      exact ((lift_snd_assoc _ _ _).trans ((SSet.const_comp _ _).trans
        (congrArg SSet.const (ComposableArrows.ext₀ rfl)))).symm

/-- Restricted actions commute with the base change of a map that the actions commute with. -/
theorem StrictAction.restrict_natural {G' : I ⥤ CatObj.{u}} {X' : SSet.{u}}
    {q' : X' ⟶ (nerve I : SSet.{u})} (τ' : StrictAction G' q') {f : X ⟶ X'}
    {F : pullback q (nerveMap c) ⟶ pullback q' (nerveMap c)}
    (h₁ : F ≫ pullback.fst _ _ = pullback.fst _ _ ≫ f)
    (h₂ : F ≫ pullback.snd _ _ = pullback.snd _ _) (i : I')
    {d : (G.obj (c.obj i)).carrier ⟶ (G'.obj (c.obj i)).carrier}
    (hd : d ▷ nerve (Under (c.obj i)) ≫ τ'.act (c.obj i) = τ.act (c.obj i) ≫ f) :
    d ▷ nerve (Under i) ≫ (τ'.restrict c).act i = (τ.restrict c).act i ≫ F := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (τ'.restrictAct_fst c i)).trans
      (Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) (τ.restrictAct_fst c i))))).symm))
    exact congrArg ((G.obj (c.obj i)).carrier ◁ nerveMap (Under.post c) ≫ ·) hd
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (τ'.restrictAct_snd c i)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (τ.restrictAct_snd c i))).symm)

end FurtherNotions.AssociatedMap

end
