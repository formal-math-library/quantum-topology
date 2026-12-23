import Canon.Lemmas.InfinityCat.SpanDiagram.Functor
import Canon.Lemmas.InfinityCat.SpanDiagram.Values

/-!
# Values of restricted sections

The value of a restricted section at an interval is the value of the section at the image of the
interval.

## Main results

* `InfinityCat.SpanShape.restrictSections_valueAt`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat.Monadicity

noncomputable section

namespace InfinityCat.SpanShape

variable {O : Type (u + 1)} [Category.{u} O] {F : O ⥤ SSet.{u}} {m n : SimplexCategory}
  {D : SpanShape.{u} n.len ⥤ O} {D' : SpanShape.{u} m.len ⥤ O}

/-- **The value of a restriction** at an interval is the value at its image. -/
theorem restrictSections_valueAt (θ : m ⟶ n) (h : map θ ⋙ D = D') (z : SpanShape.{u} m.len) :
    restrictSections F θ h ≫ valueAt F D' z =
      valueAt F D ((map θ).obj z) ≫ F.map (eqToHom (Functor.congr_obj h z)) := by
  subst h
  have : Mono (valueIncl (D ⋙ F) ((map θ).obj z)) := by
    obtain ⟨Φ, hΦ⟩ := RelativeNerve.exists_fibreIso (D ⋙ F) ((map θ).obj z)
    rw [← hΦ]
    infer_instance
  rw [eqToHom_refl, F.map_id]
  refine Eq.trans ?_ (Category.comp_id _).symm
  rw [← cancel_mono (valueIncl (D ⋙ F) ((map θ).obj z)), valueAt_valueIncl, Category.assoc,
    ← RelativeNerve.valueIncl_reindex (map θ) z (D ⋙ F)]
  refine (congrArg (restrictSections F θ rfl ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ RelativeNerve.reindex (map θ) (D ⋙ F))
      (valueAt_valueIncl F (map θ ⋙ D) z)))).trans ?_
  have hr : RelativeNerve.reindex (map θ) (D ⋙ F) = reindexTo (map θ) D rfl :=
    (Category.id_comp _).symm
  rw [hr, Category.assoc, comp_lift_const_assoc,
    ← Category.assoc _ _ (reindexTo (map θ) D rfl), ← MonoidalClosed.uncurry_natural_left,
    uncurry_restrictSections, lift_whiskerRight_assoc]
  refine congrArg (fun y => lift y _ ≫ _) ((SSet.const_comp _ _).trans (congrArg SSet.const ?_))
  exact ComposableArrows.ext₀ rfl

end InfinityCat.SpanShape
