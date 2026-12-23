import Canon.InfinityCat.LinearAdjunction
import Canon.Lemmas.InfinityCat.FibreMapPullback
import Canon.Lemmas.InfinityCat.LinearPrecomposition
import Canon.Lemmas.InfinityCat.RelativeAdjoint.PullbackBase

/-!
# The underlying adjunction of an adjunction of linear functors

An adjunction of linear functors is an adjunction over the monoidal infinity-category, so it
restricts to the fibres over `[0]`: the underlying functors are adjoint (Lurie, *Higher algebra*,
Proposition 7.3.2.5).

## Main results

* `InfinityCat.IsLinearAdjunction.nonempty_underlyingAdjunction`: the underlying adjunction.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite

namespace InfinityCat

/-- **An adjunction of linear functors restricts to the underlying infinity-categories.** -/
theorem IsLinearAdjunction.nonempty_underlyingAdjunction {A : SSet.{u}} {M N : SSet.QCat.{u}}
    {p : A ⟶ NDelta.{u} 1} {r : M.obj ⟶ A} {r' : N.obj ⟶ A} {F : M ⟶ N} {G : N ⟶ M}
    {adj : Adjunction F G} (h : IsLinearAdjunction p r r' adj)
    [hM : Quasicategory (tensoredUnderlying p r : SSet.{u})]
    [hN : Quasicategory (tensoredUnderlying p r' : SSet.{u})] :
    Nonempty (Adjunction (C := ⟨tensoredUnderlying p r, hM⟩) (D := ⟨tensoredUnderlying p r', hN⟩)
      (ObjectProperty.homMk h.1.underlying) (ObjectProperty.homMk h.2.1.underlying)) := by
  obtain ⟨F', G', adj', hover, hF, hG⟩ := h.isOver.exists_of_isPullback
    (C' := ⟨tensoredUnderlying p r, hM⟩) (D' := ⟨tensoredUnderlying p r', hN⟩)
    (isPullback_fibreMap_ι r rfl (NDelta.pt fun _ => ⦋0⦌))
    (isPullback_fibreMap_ι r' rfl (NDelta.pt fun _ => ⦋0⦌))
  have hF' : F' = ObjectProperty.homMk h.1.underlying := ObjectProperty.hom_ext _ (by
    rw [← cancel_mono (tensoredUnderlying p r').ι, ObjectProperty.homMk_hom,
      IsLinearFunctor.underlying, fibreMap, Subcomplex.lift_ι]
    exact hF)
  have hG' : G' = ObjectProperty.homMk h.2.1.underlying := ObjectProperty.hom_ext _ (by
    rw [← cancel_mono (tensoredUnderlying p r).ι, ObjectProperty.homMk_hom,
      IsLinearFunctor.underlying, fibreMap, Subcomplex.lift_ι]
    exact hG.1)
  subst hF' hG'
  exact ⟨adj'⟩

end InfinityCat
