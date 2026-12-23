import Canon.InfinityCat.LeftModuleFamily
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.MonoidNerveEdges
import Canon.Lemmas.InfinityCat.SelfTensored

/-!
# The edges of a natural transformation between functors of two variables

A natural transformation between functors out of `C × D` gives a map from the product of the
nerves to the edges.  Its ends are the two functors, and it commutes with composing by functors
on either side.

## Main results

* `InfinityCat.nervePairArrow_arrowEnd_zero`, `InfinityCat.nervePairArrow_arrowEnd_one`.
* `InfinityCat.ihomEdge_nervePairArrow`: the edge at a pair of objects is the component.
* `InfinityCat.nervePairArrow_map`, `InfinityCat.whiskerLeft_nervePairArrow`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C C' D E E' : Type u} [Category.{0} C] [Category.{0} C'] [Category.{0} D]
  [Category.{0} E] [Category.{0} E'] {F G : C × D ⥤ E} (α : F ⟶ G)

/-- The map of a functor of two variables out of the product of the nerves, the second variable
first. -/
noncomputable abbrev nervePairMap (F : C × D ⥤ E) : nerve D ⊗ nerve C ⟶ nerve E :=
  lift (snd _ _) (fst _ _) ≫ nervePair C D ≫ nerveMap F

/-- The sources of the edges are the values of the first functor. -/
theorem nervePairArrow_arrowEnd_zero :
    nervePairArrow α ≫ arrowEnd _ 0 = nervePairMap F := by
  rw [nervePairArrow, curry_arrowEnd, nervePairMap, ← ι₀_nerveHomotopy α]
  rfl

/-- The targets of the edges are the values of the second functor. -/
theorem nervePairArrow_arrowEnd_one :
    nervePairArrow α ≫ arrowEnd _ 1 = nervePairMap G := by
  rw [nervePairArrow, curry_arrowEnd, nervePairMap, ← ι₁_nerveHomotopy α]
  rfl

/-- The edges followed by the nerve of a functor are those of the whiskered transformation. -/
theorem nervePairArrow_map (P : E ⥤ E') :
    nervePairArrow α ≫ (ihom (Δ[1] : SSet.{u})).map (nerveMap P) =
      nervePairArrow (Functor.whiskerRight α P) := by
  refine (MonoidalClosed.curry_natural_right _ _).symm.trans (congrArg MonoidalClosed.curry ?_)
  rw [Category.assoc, nerveHomotopy_comp_nerveMap_eq_whiskerRight]

/-- The edges after the nerve of a functor in the first variable are those of the whiskered
transformation. -/
theorem whiskerLeft_nervePairArrow (A : C' ⥤ C) :
    (nerve D ◁ nerveMap A) ≫ nervePairArrow α =
      nervePairArrow (Functor.whiskerLeft (A.prod (𝟭 D)) α) := by
  refine (MonoidalClosed.curry_natural_left _ _).symm.trans (congrArg MonoidalClosed.curry ?_)
  rw [← whiskerRight_nerveMap_comp_nerveHomotopy]
  rfl

/-- The edge at a pair of objects is the component of the transformation. -/
theorem ihomEdge_nervePairArrow (c : C) (d : D) :
    ihomEdge ((nervePairArrow α).app (op ⦋0⦌) (nerveEquiv.symm d, nerveEquiv.symm c)) =
      ComposableArrows.mk₁ (α.app (c, d)) := by
  have h : nervePairArrow α = (lift (snd _ _) (fst _ _) ≫ nervePair C D) ≫
      MonoidalClosed.curry (lift (snd _ _) (fst _ _) ≫ nerveHomotopy α) := by
    refine Eq.trans ?_ (MonoidalClosed.curry_natural_left _ _)
    rw [nervePairArrow]
    refine congrArg MonoidalClosed.curry ?_
    rfl
  have hv : (lift (snd _ _) (fst _ _) ≫ nervePair C D).app (op ⦋0⦌)
      (nerveEquiv.symm d, nerveEquiv.symm c) = nerveEquiv.symm (c, d) :=
    ComposableArrows.ext₀ rfl
  rw [h]
  exact (congrArg (fun v => ihomEdge ((MonoidalClosed.curry
    (lift (snd _ _) (fst _ _) ≫ nerveHomotopy α)).app (op ⦋0⦌) v)) hv).trans
    (ihomEdge_curry_nerveHomotopy α (c, d))

end InfinityCat
