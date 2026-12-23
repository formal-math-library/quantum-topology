import Canon.AlgebraicTopology.Quasicategory.Comma.WeakHomotopyPullback
import Canon.Lemmas.FoundationalLemmas.WeakPullback.Comparison
import Canon.Lemmas.InfinityCat.PrLLimits.ArrowEnds
import Canon.Lemmas.SSet.IsofibrationExamples

/-!
# Strict pullbacks along isofibrations are weak homotopy pullbacks

For quasi-categories `E`, `F`, `B` and an isofibration `q : F ⟶ B`, a pullback square of simplicial
sets over `p : E ⟶ B` and `q` is a weak homotopy pullback.

## Main results

* `FoundationalLemmas.WeakPullback.isWeakHomotopyPullback_of_isPullback`: the theorem.
* `ComplementaryLemmas.WeakPullback.isIsofibration_toUnit`, `ComplementaryLemmas.WeakPullback.isIsofibration_fst`:
  the map to the point and the projection of a product are isofibrations.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet

namespace FoundationalLemmas.WeakPullback

open ComplementaryLemmas.WeakPullback

variable {P E F B : SSet.{u}} {p : E ⟶ B} {q : F ⟶ B} {π₁ : P ⟶ E} {π₂ : P ⟶ F}

/-- **The theorem**: a pullback square of simplicial sets over a cospan of quasi-categories whose
right leg is an isofibration is a weak homotopy pullback. -/
theorem isWeakHomotopyPullback_of_isPullback [Quasicategory E]
    (hq : InfinityCat.IsIsofibration q) (sq : IsPullback π₁ π₂ p q) :
    IsWeakHomotopyPullback p q π₁ π₂ :=
  have := hq.1
  have := hq.2.1
  ⟨inferInstance, hq, quasicategory_corner hq.2.2.1 sq, sq.w, existsUnique_obj sq,
    exists_hom hq.2.2.1 sq, isIso_hom hq.2.2.1 sq⟩

end FoundationalLemmas.WeakPullback

namespace ComplementaryLemmas.WeakPullback

/-- The map from a quasi-category to the point is an isofibration. -/
theorem isIsofibration_toUnit (X : SSet.{u}) [X.Quasicategory] :
    InfinityCat.IsIsofibration (toUnit X) :=
  have : (𝟙_ SSet.{u}).Quasicategory := ⟨fun _ _ _ _ _ ↦ ⟨toUnit _, toUnit_unique _ _⟩⟩
  (isIsofibration_iff_infinityCat _).1
    ((isIsofibration_iff_quasicategory_of_isTerminal isTerminalTensorUnit _).2 inferInstance)

/-- The projection of a product of quasi-categories to its first factor is an isofibration. -/
theorem isIsofibration_fst (X Y : SSet.{u}) [X.Quasicategory] [Y.Quasicategory] :
    InfinityCat.IsIsofibration (fst X Y) :=
  have : (X ⊗ Y).Quasicategory := InfinityCat.quasicategory_tensorObj _ _
  braiding_hom_snd X Y ▸
    (InfinityCat.isIsofibration_isoMap (β_ X Y).hom).trans (InfinityCat.isIsofibration_snd Y X)

end ComplementaryLemmas.WeakPullback
