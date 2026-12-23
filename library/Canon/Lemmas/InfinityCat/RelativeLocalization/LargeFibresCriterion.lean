import Canon.Lemmas.FurtherTheory.InfinityCat.LocalizationOfFibres

/-!
# Localizations of large opfibrations are tested on their fibres

Let `p : D ⥤ I` be an opfibration whose morphisms lie in the universe below that of its objects,
and `W` a class of vertical morphisms that is stable under cocartesian transport.  A map from the
nerve of `D` to a coCartesian fibration over the nerve of `I` that keeps cocartesian lifts is the
localization at `W` exactly when it is one on every fibre (Hinich, *Dwyer–Kan localization
revisited*, 2.1.4).

## Main results

* `InfinityCat.RelativeLocalization.isLocalizationAt_iff_large_fibres`
-/

universe u

open CategoryTheory Simplicial Opposite SSet

namespace InfinityCat.RelativeLocalization

set_option maxHeartbeats 6400000 in
/-- **A localization of an opfibration is tested on its fibres.** -/
theorem isLocalizationAt_iff_large_fibres {D I : Type (u + 1)} [Category.{u} D] [Category.{u} I]
    {p : D ⥤ I} {W : MorphismProperty D} {Q : SSet.{u + 1}} {q : Q ⟶ nerve I} {Λ : nerve D ⟶ Q}
    (hp : ∀ (d : D) {i : I} (f : p.obj d ⟶ i),
      ∃ (d' : D) (φ : d ⟶ d'), p.IsStronglyCocartesian f φ ∧
        IsCoCartesianEdge q (Λ.app (op ⦋1⦌) (ComposableArrows.mk₁ φ)))
    (hW : IsStableVertical p W) (hq : IsCoCartesianFibration q) (hΛ : Λ ≫ q = nerveMap p) :
    IsLocalizationAt (nerveEdges W) Λ ↔
      ∀ i, IsLocalizationAt (nerveEdges (W.inverseImage Functor.Fiber.fiberInclusion))
        (fibreLift hΛ i) := by
  have := hq.1
  have : Quasicategory Q := quasicategory_of_innerFibration q
  have hp' : ∀ (d : D) {i : I} (f : p.obj d ⟶ i),
      ∃ (d' : D) (φ : d ⟶ d'), p.IsStronglyCocartesian f φ :=
    fun d _ f => (hp d f).imp fun _ ⟨φ, h, _⟩ => ⟨φ, h⟩
  refine ⟨isLocalizationAt_fibreLift hp' hW hΛ, fun h => ?_⟩
  exact FurtherTheory.isLocalizationAt_of_large_fibres hp hW hq hΛ h

end InfinityCat.RelativeLocalization
