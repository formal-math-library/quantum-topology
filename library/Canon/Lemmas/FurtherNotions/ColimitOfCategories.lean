import Canon.HigherFusion.GappedBoundary.FusionTensorCocomplete
import Canon.Lemmas.FurtherNotions.FunctorCategorySpace
import Mathlib.CategoryTheory.WithTerminal.Basic

/-!
# Colimits of diagrams in a category

Two small categories `J` and `C` are regarded as 1-uple simplicial spaces with discrete levels. A
cocone on a diagram `F : J ⥤ C` is a diagram on `J` with a terminal object added; it is a colimit
cocone in the sense of `HigherFusion.IsColimitCocone` exactly when it is a colimit of `F`.

## Main results

* `FurtherNotions.FunctorCategorySpace.isColimitCocone_iff_bijective`: colimit cocones along any functor
  of shapes.
* `FurtherNotions.FunctorCategorySpace.isColimitCocone_iff_isColimit`: colimits in a category.
-/

namespace FurtherNotions.FunctorCategorySpace

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace HigherFusion HigherFusion.BoolOrder

noncomputable section

variable {J J' C : Type} [SmallCategory J] [SmallCategory J'] [SmallCategory C]

/-- The diagonal of a constant chain of functors. -/
theorem diagonal_const {n : ℕ} (G : J ⥤ C) (x : ComposableArrows J n) :
    diagonal ((Functor.const _).obj G) x = x ⋙ G :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq (Category.id_comp _)

/-- The diagram of a functor, as an object of the space of diagrams. -/
theorem functorObj_functorMap (G : J ⥤ C) :
    functorObj (coherentNat.ofNatTrans (functorMap G)) =
      objMap (ofFunctors J C) (ComposableArrows.mk₀ G) := by
  refine (coherentNat.precomp_ofNatTrans _ _).trans (congrArg coherentNat.ofNatTrans ?_)
  ext d Δ ⟨x, ⟨f⟩⟩
  induction f using Quot.ind with | _ f
  exact (diagonal_const G x).symm

/-- The constant diagram is the constant functor. -/
theorem functorObj_constDiagram (q : C) :
    functorObj (constDiagram (catSpace J) (catSpace C) (ComposableArrows.mk₀ q)) =
      objMap (ofFunctors J C) (ComposableArrows.mk₀ ((Functor.const J).obj q)) := by
  refine (coherentNat.precomp_ofNatTrans _ _).trans (congrArg coherentNat.ofNatTrans ?_)
  ext1
  funext d
  refine discrete_hom_ext ?_
  rintro ⟨x, ⟨f⟩⟩
  induction f using Quot.ind with | _ f
  refine Eq.trans ?_ (diagonal_const ((Functor.const J).obj q) x).symm
  exact const_app_zero_eq _ _

/-- A commuting square with two isomorphisms compares the maps of spaces of arrows. -/
theorem isWeakEquivalence_homSpaceMap_iff_of_comp_eq {X Y Y' Z : NUpleSimplicialSpace.{0} 1}
    {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'} {g' : Y' ⟶ Z} (hf : IsIso f) (hg : IsIso g')
    (h : f ≫ g = f' ≫ g') (a b : X.Obj) :
    IsWeakEquivalence ((homSpaceMap g (objMap f a) (objMap f b)).app (op (zeroIndex 0))) ↔
      IsWeakEquivalence ((homSpaceMap f' a b).app (op (zeroIndex 0))) := by
  have e := congrArg (fun R => IsWeakEquivalence ((homSpaceMap R a b).app (op (zeroIndex 0)))) h
  simp only [homSpaceMap_comp, NatTrans.comp_app] at e
  have h₁ : IsWeakEquivalence ((homSpaceMap f a b).app (op (zeroIndex 0))) :=
    have := @isIso_homSpaceMap 0 _ _ f hf a b
    isWeakEquivalence_of_isIso _
  have h₂ : IsWeakEquivalence ((homSpaceMap g' (objMap f' a) (objMap f' b)).app
      (op (zeroIndex 0))) :=
    have := @isIso_homSpaceMap 0 _ _ g' hg (objMap f' a) (objMap f' b)
    isWeakEquivalence_of_isIso _
  exact ⟨fun h' => IsWeakEquivalence.of_comp_right h₂ (e.mp (h₁.comp h')),
    fun h' => IsWeakEquivalence.of_comp_left h₁ (e.mpr (h'.comp h₂))⟩

/-- A cocone of a diagram in a category is a colimit cocone exactly when the transformations from
it to each constant diagram correspond to those from its restriction. -/
theorem isColimitCocone_iff_bijective (i : J ⥤ J') (G : J' ⥤ C) :
    IsColimitCocone (functorMap i) (coherentNat.ofNatTrans (functorMap G)) ↔
      ∀ q : C, Function.Bijective fun α : G ⟶ (Functor.const J').obj q =>
        Functor.whiskerLeft i α := by
  have key : ∀ q : C, IsDwyerKanEquivalence (homSpaceMap (restrict i C)
      (functorObj (coherentNat.ofNatTrans (functorMap G)))
      (functorObj (constDiagram (catSpace J') (catSpace C) (ComposableArrows.mk₀ q)))) ↔
      Function.Bijective fun α : G ⟶ (Functor.const J').obj q => Functor.whiskerLeft i α := by
    intro q
    rw [functorObj_functorMap, functorObj_constDiagram]
    exact (isWeakEquivalence_homSpaceMap_iff_of_comp_eq isIso_ofFunctors isIso_ofFunctors
      (ofFunctors_restrict i) _ _).trans
        (discreteSpace.isWeakEquivalence_homSpaceMap_nerveMap_iff _ _ _)
  constructor
  · exact fun h q => (key q).1 (h (ComposableArrows.mk₀ q))
  · intro h q
    obtain ⟨q, rfl⟩ := nerveEquiv.symm.surjective q
    exact (key q).2 (h q)

/-- The diagram of a cocone on the shape with a terminal object added. -/
abbrev coconeFunctor {F : J ⥤ C} (t : Limits.Cocone F) : WithTerminal J ⥤ C :=
  WithTerminal.lift F t.ι.app fun _ _ f => t.w f

/-- A transformation from the diagram of a cocone to a constant diagram, from its value at the
tip. -/
def coconeTrans {F : J ⥤ C} (t : Limits.Cocone F) {q : C} (m : t.pt ⟶ q) :
    coconeFunctor t ⟶ (Functor.const (WithTerminal J)).obj q where
  app
    | .of j => t.ι.app j ≫ m
    | .star => m
  naturality X Y f :=
    match X, Y, f with
    | .of _, .of _, f => (t.w_assoc (WithTerminal.down f) m).trans (Category.comp_id _).symm
    | .of _, .star, _ => (Category.comp_id _).symm
    | .star, .star, _ => (Category.id_comp m).trans (Category.comp_id m).symm

/-- A transformation to a constant diagram is determined by its value at the tip. -/
theorem app_of_eq {F : J ⥤ C} (t : Limits.Cocone F) {q : C}
    (α : coconeFunctor t ⟶ (Functor.const (WithTerminal J)).obj q) (j : J) :
    α.app (.of j) = t.ι.app j ≫ α.app .star :=
  ((α.naturality (WithTerminal.starTerminal.from (.of j))).trans (Category.comp_id _)).symm

/-- **Colimits in a category.** A cocone on a diagram in a category is a colimit cocone exactly when
it is a colimit in the usual sense. -/
theorem isColimitCocone_iff_isColimit {F : J ⥤ C} (t : Limits.Cocone F) :
    IsColimitCocone (functorMap (WithTerminal.incl (C := J)))
        (coherentNat.ofNatTrans (functorMap (coconeFunctor t))) ↔
      Nonempty (Limits.IsColimit t) := by
  rw [isColimitCocone_iff_bijective]
  constructor
  · intro h
    have key : ∀ s : Limits.Cocone F, ∃! m : t.pt ⟶ s.pt, ∀ j, t.ι.app j ≫ m = s.ι.app j := by
      intro s
      obtain ⟨α, hα⟩ := (h s.pt).2
        { app := fun j => s.ι.app j
          naturality := fun _ _ f => s.ι.naturality f }
      refine ⟨α.app .star, fun j => ?_, fun m hm => ?_⟩
      · exact (app_of_eq t α j).symm.trans (congrArg (fun β => β.app j) hα)
      · refine congrArg (fun β => β.app .star) ((h s.pt).1 (a₁ := coconeTrans t m) (a₂ := α) ?_)
        ext j
        exact (hm j).trans (congrArg (fun β => β.app j) hα).symm
    exact ⟨Limits.IsColimit.ofExistsUnique key⟩
  · rintro ⟨h⟩ q
    refine ⟨fun α β e => ?_, fun γ => ?_⟩
    · have hs : α.app .star = β.app .star := h.hom_ext fun j =>
        (app_of_eq t α j).symm.trans ((congrArg (fun δ => δ.app j) e).trans (app_of_eq t β j))
      ext X
      match X with
      | .of j => exact (app_of_eq t α j).trans ((congrArg _ hs).trans (app_of_eq t β j).symm)
      | .star => exact hs
    · let s : Limits.Cocone F := ⟨q, { app := fun j => γ.app j
                                       naturality := fun _ _ f => γ.naturality f }⟩
      refine ⟨coconeTrans t (h.desc s), ?_⟩
      ext j
      exact h.fac s j

end

end FurtherNotions.FunctorCategorySpace
