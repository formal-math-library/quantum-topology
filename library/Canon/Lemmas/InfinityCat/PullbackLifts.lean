/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.LiftSquares

/-!
# Lifts along a map over maps, as lifts along a base change

Let a map over the maps out of `T` lie over composition with `π`.  If `y` is a base change of `π`,
lifts along it are lifts of maps out of the product with `T` along `y`.

## Main definition and results

* `InfinityCat.mapOver.toPullbackLifts`
* `InfinityCat.mapOver.isWeakEquivalence_toPullbackLifts`
* `InfinityCat.mapOver.toPullbackLifts_naturality`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open MonoidalClosed (uncurry)
open HigherCat (IsWeakEquivalence)

noncomputable section

namespace InfinityCat

variable {A A' T T' B B' B₀ X X' Y Y' D D' E E' : SSet.{u}}

/-- Lifts along the left side of a pullback square are lifts along the right side. -/
theorem mapOver.isIso_alongSquare {r : Y ⟶ X} {y : Y ⟶ B₀} {π : X ⟶ B} {k : B₀ ⟶ B}
    (sq : IsPullback r y π k) (β : A ⟶ B₀) : IsIso (alongSquare sq.w (rfl : β ≫ k = _)) :=
  inferInstanceAs (IsIso (mapOverIsoOfIsPullback sq β).hom)

section

variable {q : E ⟶ D} {π : X ⟶ B} {e : E ⟶ (ihom T).obj X}
  {d : D ⟶ (ihom T).obj B} (w : e ≫ (ihom T).map π = q ≫ d) {c : A ⟶ D} {r : Y ⟶ X} {y : Y ⟶ B₀}
  {k : B₀ ⟶ B} (sq : IsPullback r y π k) {β : A ⊗ T ⟶ B₀}
  (hb : (β_ A T).hom ≫ uncurry (c ≫ d) = β ≫ k)

/-- Lifts along a map over the maps out of `T`, as lifts along a base change of maps out of the
product with `T`. -/
def mapOver.toPullbackLifts : mapOver c q ⟶ mapOver β y :=
  have := isIso_alongSquare sq β
  toLifts w hb ≫ inv (alongSquare sq.w rfl)

/-- The lifts, evaluated. -/
@[reassoc]
theorem mapOver.whiskerLeft_toPullbackLifts_ev :
    (A ⊗ T) ◁ toPullbackLifts w sq hb ≫ ev β y ≫ r =
      (β_ A T).hom ▷ _ ≫ (α_ T A _).hom ≫ uncurry (ev c q ≫ e) := by
  have := isIso_alongSquare sq β
  rw [← whiskerLeft_alongSquare_ev sq.w rfl, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    toPullbackLifts, Category.assoc, IsIso.inv_hom_id, Category.comp_id, whiskerLeft_toLifts_ev]

/-- The lifts are a weak equivalence when the square keeps lifts. -/
theorem mapOver.isWeakEquivalence_toPullbackLifts (h : KeepsLifts e q ((ihom T).map π) d) :
    IsWeakEquivalence (toPullbackLifts h.w sq hb) :=
  have := isIso_alongSquare sq β
  (isWeakEquivalence_toLifts hb h).comp (HigherCat.isWeakEquivalence_of_isIso _)

/-- The lifts are natural. -/
theorem mapOver.toPullbackLifts_naturality {q' : E' ⟶ D'} {π' : X' ⟶ B'}
    {e' : E' ⟶ (ihom T').obj X'} {d' : D' ⟶ (ihom T').obj B'}
    (w' : e' ≫ (ihom T').map π' = q' ≫ d') {c' : A' ⟶ D'} {r' : Y' ⟶ X'} {y' : Y' ⟶ B₀}
    {k' : B₀ ⟶ B'} (sq' : IsPullback r' y' π' k') {β' : A' ⊗ T' ⟶ B₀}
    (hb' : (β_ A' T').hom ≫ uncurry (c' ≫ d') = β' ≫ k') (f : A' ⟶ A) (t : T' ⟶ T) (g : E ⟶ E')
    (x : X ⟶ X') (z : Y ⟶ Y') (hz : z ≫ r' = r ≫ x)
    (hg : g ≫ e' = e ≫ (ihom T).map x ≫ (MonoidalClosed.pre t).app X')
    (φ : mapOver c q ⟶ mapOver c' q') (hφ : A' ◁ φ ≫ ev c' q' = f ▷ _ ≫ ev c q ≫ g)
    (ψ : mapOver β y ⟶ mapOver β' y') (hψ : (A' ⊗ T') ◁ ψ ≫ ev β' y' = (f ⊗ₘ t) ▷ _ ≫ ev β y ≫ z) :
    φ ≫ toPullbackLifts w' sq' hb' = toPullbackLifts w sq hb ≫ ψ := by
  have := isIso_alongSquare sq' β'
  rw [← cancel_mono (alongSquare sq'.w rfl)]
  apply hom_ext
  have h' : uncurry (A' ◁ φ ≫ ev c' q' ≫ e') =
      T' ◁ f ▷ _ ≫ t ▷ _ ≫ uncurry (ev c q ≫ e) ≫ x := by
    rw [← MonoidalClosed.uncurry_natural_right, ← MonoidalClosed.uncurry_pre_app,
      ← MonoidalClosed.uncurry_natural_left, Category.assoc, Category.assoc,
      ← hg, ← Category.assoc, hφ, Category.assoc, Category.assoc]
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_alongSquare_ev,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_toPullbackLifts_ev,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_alongSquare_ev,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, reassoc_of% hψ, hz,
    whisker_exchange_assoc, whisker_exchange_assoc, associator_naturality_right_assoc,
    ← MonoidalClosed.uncurry_natural_left, h', whiskerLeft_toPullbackLifts_ev_assoc]
  rfl

end

end InfinityCat

end
