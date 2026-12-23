import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Canon.Lemmas.InfinityCat.Exchange
import Canon.Lemmas.InfinityCat.HoTwoCells

/-!
# Mates and universal arrows

A transformation of left adjoints is invertible at an object exactly when its mate, a transformation
of right adjoints, carries the universal arrow out of this object to a universal arrow.

## Main results

* `CategoryTheory.Adjunction.isIso_app_iff_isUniversalArrowTo`
* `FurtherTheory.isIso_mateEquiv_symm_app_iff`: the same for quasicategories.
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat

namespace CategoryTheory.Adjunction

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  {G : A ⥤ C} {H : B ⥤ D} {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C}

/-- A transformation of left adjoints is invertible at an object exactly when its mate pushes the
universal arrow out of it to a universal arrow. -/
theorem isIso_app_iff_isUniversalArrowTo (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (β : G ⋙ L₂ ⟶ L₁ ⋙ H) (v : A) :
    IsIso (β.app v) ↔ R₂.IsUniversalArrowTo (N := H.obj (L₁.obj v))
      (G.map (adj₁.unit.app v) ≫ adj₂.unit.app (G.obj (R₁.obj (L₁.obj v))) ≫
        R₂.map (β.app (R₁.obj (L₁.obj v))) ≫ R₂.map (H.map (adj₁.counit.app (L₁.obj v)))) := by
  rw [adj₂.isUniversalArrowTo_iff]
  refine iff_of_eq (congrArg (fun m : L₂.obj (G.obj v) ⟶ H.obj (L₁.obj v) => IsIso m) ?_)
  refine ((Equiv.symm_apply_eq _).2 ((adj₂.homEquiv_unit _ _ _).trans ?_).symm).symm
  have hn := β.naturality (adj₁.unit.app v)
  have hu := adj₂.unit.naturality (G.map (adj₁.unit.app v))
  dsimp at hn hu
  rw [reassoc_of% hu, ← R₂.map_comp_assoc, hn, ← R₂.map_comp, Category.assoc,
    ← H.map_comp, adj₁.left_triangle_components, H.map_id, Category.comp_id]

end CategoryTheory.Adjunction

namespace FurtherTheory

attribute [local instance] TwoCells.homCategoryQCat

open TwoCells Truncated.HomotopyCategory

variable {a b c d : SSet.QCat.{u}} {g : a ⟶ c} {h : b ⟶ d} {l₁ : a ⟶ b} {r₁ : b ⟶ a}
  {l₂ : c ⟶ d} {r₂ : d ⟶ c}

/-- **The mate of a transformation of right adjoints** is invertible at an object exactly when the
transformation carries the unit at this object to a universal arrow. -/
theorem isIso_mateEquiv_symm_app_iff (adj₁ : InfinityCat.Adjunction l₁ r₁)
    (adj₂ : InfinityCat.Adjunction l₂ r₂) (γ : r₁ ≫ g ⟶ h ≫ r₂) (v : a.obj _⦋0⦌) :
    IsIso ((toHo.map ((Bicategory.mateEquiv adj₁.twoCellAdjunction
        adj₂.twoCellAdjunction).symm γ)).app (mk v)) ↔
      (HoCat.functor r₂).IsUniversalArrowTo (N := (HoCat.functor h).obj (mk (l₁.hom.app _ v)))
        ((HoCat.functor g).map (adj₁.homotopyCategoryAdjunction.unit.app (mk v)) ≫
          (toHo.map γ).app (mk (l₁.hom.app _ v))) := by
  let A₁ := adj₁.homotopyCategoryAdjunction
  let A₂ := adj₂.homotopyCategoryAdjunction
  let β := (Bicategory.mateEquiv adj₁.twoCellAdjunction adj₂.twoCellAdjunction).symm γ
  have h₁ := toHo_mateEquiv_app adj₁.twoCellAdjunction adj₂.twoCellAdjunction β (l₁.hom.app _ v)
  rw [Equiv.apply_symm_apply] at h₁
  have hu : ∀ x, (toHo.map adj₂.twoCellAdjunction.unit).app (mk x) = A₂.unit.app (mk x) :=
    fun x => toHo_twoCell_app adj₂.unit adj₂.ι₀_unit adj₂.ι₁_unit x
  have hc : ∀ x, (toHo.map adj₁.twoCellAdjunction.counit).app (mk x) = A₁.counit.app (mk x) :=
    fun x => toHo_twoCell_app adj₁.counit adj₁.ι₀_counit adj₁.ι₁_counit x
  let β' : HoCat.functor g ⋙ HoCat.functor l₂ ⟶ HoCat.functor l₁ ⋙ HoCat.functor h :=
    { app := fun x => (toHo.map β).app x
      naturality := fun {x y} m => by
        refine (congrArg (· ≫ (toHo.map β).app y) (functor_comp_map g l₂ m).symm).trans ?_
        exact ((toHo.map β).naturality m).trans
          (congrArg ((toHo.map β).app x ≫ ·) (functor_comp_map l₁ h m)) }
  have h₂ := h₁.trans (congrArg₂ (· ≫ ·) (hu _)
    (congrArg (_ ≫ ·)
      (congrArg (fun t => (HoCat.functor r₂).map ((HoCat.functor h).map t)) (hc _))))
  refine (A₁.isIso_app_iff_isUniversalArrowTo A₂ β' (mk v)).trans (iff_of_eq ?_)
  exact congrArg (fun t => (HoCat.functor r₂).IsUniversalArrowTo
    (N := (HoCat.functor h).obj (mk (l₁.hom.app _ v)))
    ((HoCat.functor g).map (A₁.unit.app (mk v)) ≫ t)) h₂.symm

end FurtherTheory
