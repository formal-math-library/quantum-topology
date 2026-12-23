import Canon.Lemmas.InfinityCat.Generation.DiscreteCoproducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Coproducts preserved on homotopy categories

A map out of a cocomplete quasicategory that preserves colimits of discrete diagrams preserves
coproducts on homotopy categories, these being given by such colimits.

## Main results

* `InfinityCat.DiscreteDiagram.preservesCoproducts`: the functor on homotopy categories
  preserves small coproducts.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.DiscreteDiagram

variable {C D : SSet.{u}} [Quasicategory C] [Quasicategory D] (F : C ⟶ D)

/-- A map that preserves the colimit cocone of a discrete diagram preserves the coproduct it
gives in the homotopy category. -/
theorem preservesColimit_discrete {S : Type u} {h : sset S ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌}
    (hh : IsColimitCocone h x) (hh' : IsColimitCocone (h ≫ F) (F.app _ x)) :
    PreservesColimit (Discrete.functor fun s : (sset S) _⦋0⦌ =>
      Truncated.HomotopyCategory.mk (V := (truncation 2).obj C) ((ι₀ ≫ h).app _ s))
      (Truncated.mapHomotopyCategory ((truncation 2).map F)) := by
  obtain ⟨L⟩ := nonempty_isColimit_cofan hh
  obtain ⟨L'⟩ := nonempty_isColimit_cofan hh'
  refine preservesColimit_of_preserves_colimit_cocone L
    ((isColimitMapCoconeCofanMkEquiv _ _ _).symm ?_)
  exact L'.ofIsoColimit (Cocone.ext (Iso.refl _) fun _ => Category.comp_id _)

/-- A map out of a cocomplete quasicategory that preserves colimits of small discrete diagrams
preserves small coproducts on homotopy categories. -/
theorem preservesCoproducts [UnivLE.{w, u}] (hC : SSet.IsCocomplete.{w} C)
    (hF : ∀ S : Type u, Small.{w} S → InfinityCat.PreservesColimitsOfShape (sset S) F)
    (J : Type w) :
    Limits.PreservesColimitsOfShape (Discrete J)
      (Truncated.mapHomotopyCategory ((truncation 2).map F)) := by
  have : Limits.PreservesColimitsOfShape (Discrete (Shrink.{u} J))
      (Truncated.mapHomotopyCategory ((truncation 2).map F)) := by
    refine ⟨fun {K} => ?_⟩
    choose y hy using fun s : Shrink.{u} J => Truncated.HomotopyCategory.mk_surjective (K.obj ⟨s⟩)
    have hS : Small.{w} (Shrink.{u} J) := small_map (equivShrink J).symm
    obtain ⟨c, hc⟩ := hC (sset (Shrink.{u} J)) (fun _ => hS) (hom y)
    have hh := isColimitCocone_of_sset hc
    have := preservesColimit_discrete F hh (hF _ hS _ _ hh)
    refine preservesColimit_of_iso_diagram _ (Discrete.natIso fun s => eqToIso ?_ :
      Discrete.functor (fun s : (sset (Shrink.{u} J)) _⦋0⦌ =>
        Truncated.HomotopyCategory.mk (V := (truncation 2).obj C)
          ((ι₀ ≫ coconeCylinder c).app _ s)) ≅ K)
    refine Eq.trans (congrArg Truncated.HomotopyCategory.mk ?_) (hy s.as)
    exact (congrArg (fun φ => φ.app (op ⦋0⦌) s.as) (ι₀_coconeCylinder c)).trans (hom_app_zero y _)
  exact preservesColimitsOfShape_of_equiv (Discrete.equivalence (equivShrink J)).symm _

end InfinityCat.DiscreteDiagram
