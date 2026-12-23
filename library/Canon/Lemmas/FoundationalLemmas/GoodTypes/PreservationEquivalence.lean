import Canon.InfinityCat.GoodMonoidal
import Canon.Lemmas.FoundationalLemmas.GoodTypes.PreservesEquivalent
import Canon.Lemmas.FoundationalLemmas.MonoidalTensorUnique
import Canon.Lemmas.InfinityCat.MonoidalTensorExists

/-!
# One tensor product suffices for goodness

As naturally equivalent functors preserve the same colimits and any two tensor products of a
monoidal infinity-category are naturally equivalent, a monoidal infinity-category is
good as soon as one of its tensor products preserves the small sifted colimits.

## Main results

* `FoundationalLemmas.GoodTypes.isGoodMonoidal_iff_exists_isMonoidalProduct`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory InfinityCat

namespace FoundationalLemmas.GoodTypes

/-- A monoidal infinity-category is good exactly when its underlying infinity-category has the
colimits of the small sifted shapes and some tensor product preserves them. -/
theorem isGoodMonoidal_iff_exists_isMonoidalProduct {V : SSet.{u + 1}}
    {p : V ⟶ NDelta.{u + 1} 1} :
    IsGoodMonoidal p ↔ IsDeltaMonoidal 1 p ∧
      (∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) → IsSifted K →
        HasColimitsOfShape K (deltaUnderlying 1 p : SSet.{u + 1})) ∧
      ∃ T, IsMonoidalProduct p T ∧
        ∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) → IsSifted K →
          PreservesColimitsOfShape K T := by
  constructor
  · intro h
    obtain ⟨T, hT⟩ := h.1.exists_isMonoidalProduct
    exact ⟨h.1, fun K hK hs => (h.2 K hK hs).1, T, hT, fun K hK hs => (h.2 K hK hs).2 T hT⟩
  · rintro ⟨hp, hc, T, hT, hpres⟩
    have := hp.isCoCartesianFibration.1
    exact ⟨hp, fun K hK hs => ⟨hc K hK hs, fun T' hT' =>
      (preservesColimitsOfShape_iff_of_areNaturallyEquivalent
        (MonoidalTensor.areNaturallyEquivalent_of_isMonoidalProduct hT hT')).1 (hpres K hK hs)⟩⟩

end FoundationalLemmas.GoodTypes
