import Canon.Lemmas.InfinityCat.HoAdjunctionRecognition

/-!
# Transpositions along a unit and a counit with invertible triangles

For endofunctors `F` and `G` of a quasicategory with a unit and a counit whose two composites are
invertible on homotopy categories, transposition along either of them is bijective.

## Main results

* `InfinityCat.HoCat.bijective_transpose_unit`: along the unit.
* `InfinityCat.HoCat.bijective_transpose_counit`: along the counit.
* `InfinityCat.HoCat.IsTransposing`: both.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat.HoCat

variable {A : SSet.QCat.{u}} {F G : A ⟶ A} (u c : A.obj ⊗ Δ[1] ⟶ A.obj)
  (u₀ : ι₀ ≫ u = (𝟙 A : A ⟶ A).hom) (u₁ : ι₁ ≫ u = (F ≫ G).hom)
  (c₀ : ι₀ ≫ c = (G ≫ F).hom) (c₁ : ι₁ ≫ c = (𝟙 A : A ⟶ A).hom)
  (hl : ∀ x, IsIso ((functor F).map (component u u₀ u₁ x) ≫
    component c c₀ c₁ (F.hom.app _ x)))
  (hr : ∀ y, IsIso (component u u₀ u₁ (G.hom.app _ y) ≫
    (functor G).map (component c c₀ c₁ y)))

include hl hr

/-- Transposition along the unit is bijective. -/
theorem bijective_transpose_unit (z : A.obj _⦋0⦌)
    (W : ((truncation 2).obj A.obj).HomotopyCategory) :
    Function.Bijective fun m : (functor F).obj (Truncated.HomotopyCategory.mk z) ⟶ W =>
      component u u₀ u₁ z ≫ (functor G).map m := by
  obtain ⟨a, ha⟩ := Adjunction.exists_of_isIso_components u c u₀ u₁ c₀ c₁ hl hr
  have := (a.homotopyCategoryAdjunction.homEquiv (Truncated.HomotopyCategory.mk z) W).bijective
  refine (congrArg Function.Bijective (funext fun m => ?_)).mp this
  subst ha
  exact a.homotopyCategoryAdjunction.homEquiv_unit _ _ m

/-- Transposition along the counit is bijective. -/
theorem bijective_transpose_counit (w : A.obj _⦋0⦌)
    (Z : ((truncation 2).obj A.obj).HomotopyCategory) :
    Function.Bijective fun m : Z ⟶ (functor G).obj (Truncated.HomotopyCategory.mk w) =>
      (functor F).map m ≫ component c c₀ c₁ w := by
  obtain ⟨z, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Z
  let i := component u u₀ u₁ (G.hom.app _ w) ≫ (functor G).map (component c c₀ c₁ w)
  have : IsIso i := hr w
  have hcomp : Function.Bijective fun m : Truncated.HomotopyCategory.mk z ⟶
      (functor G).obj (Truncated.HomotopyCategory.mk w) => m ≫ i :=
    ⟨fun m n e => (cancel_mono i).1 e, fun m => ⟨m ≫ @inv _ _ _ _ i this,
      (Category.assoc _ _ _).trans ((congrArg (m ≫ ·) (@IsIso.inv_hom_id _ _ _ _ i this)).trans
        (Category.comp_id m))⟩⟩
  have := A.property
  refine (Function.Bijective.of_comp_iff'
    (bijective_transpose_unit u c u₀ u₁ c₀ c₁ hl hr z _) _).1 ?_
  refine (congrArg Function.Bijective (funext fun m => ?_)).mp hcomp
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq m
  refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (component_natural (f := 𝟙 A) (g := F ≫ G) u u₀ u₁ e)).trans (Category.assoc _ _ _))).trans ?_
  exact congrArg (component u u₀ u₁ z ≫ ·) ((functor G).map_comp
    ((functor F).map (Truncated.HomotopyCategory.homMk e.toTruncated))
    (component c c₀ c₁ w)).symm

omit hl hr in
/-- A unit and a counit with bijective transpositions. -/
structure IsTransposing (F G : A ⟶ A) (u c : A.obj ⊗ Δ[1] ⟶ A.obj) : Prop where
  ι₀_unit : ι₀ ≫ u = (𝟙 A : A ⟶ A).hom
  ι₁_unit : ι₁ ≫ u = (F ≫ G).hom
  ι₀_counit : ι₀ ≫ c = (G ≫ F).hom
  ι₁_counit : ι₁ ≫ c = (𝟙 A : A ⟶ A).hom
  bijective_counit : ∀ (w : A.obj _⦋0⦌) (Z : ((truncation 2).obj A.obj).HomotopyCategory),
    Function.Bijective fun m : Z ⟶ (functor G).obj (Truncated.HomotopyCategory.mk w) =>
      (functor F).map m ≫ component (f := G ≫ F) (g := 𝟙 A) c ι₀_counit ι₁_counit w
  bijective_unit : ∀ (z : A.obj _⦋0⦌) (W : ((truncation 2).obj A.obj).HomotopyCategory),
    Function.Bijective fun m : (functor F).obj (Truncated.HomotopyCategory.mk z) ⟶ W =>
      component (f := 𝟙 A) (g := F ≫ G) u ι₀_unit ι₁_unit z ≫ (functor G).map m

omit hl hr in
/-- Invertible composites of component edges give bijective transpositions. -/
theorem isTransposing
    (hl : ∀ x, IsIso (Truncated.HomotopyCategory.homMk
        ((TwoCells.componentEdge u u₀ u₁ x).map F.hom).toTruncated ≫
      Truncated.HomotopyCategory.homMk
        (TwoCells.componentEdge c c₀ c₁ (F.hom.app _ x)).toTruncated))
    (hr : ∀ y, IsIso (Truncated.HomotopyCategory.homMk
        (TwoCells.componentEdge u u₀ u₁ (G.hom.app _ y)).toTruncated ≫
      Truncated.HomotopyCategory.homMk
        ((TwoCells.componentEdge c c₀ c₁ y).map G.hom).toTruncated)) :
    IsTransposing F G u c :=
  ⟨u₀, u₁, c₀, c₁, bijective_transpose_counit u c u₀ u₁ c₀ c₁ hl hr,
    bijective_transpose_unit u c u₀ u₁ c₀ c₁ hl hr⟩

end InfinityCat.HoCat
