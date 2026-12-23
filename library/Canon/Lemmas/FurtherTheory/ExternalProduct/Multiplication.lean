import Canon.FurtherTheory.ExternalProduct
import Canon.Lemmas.FurtherTheory.ExternalProduct.Entries
import Canon.Lemmas.FurtherTheory.ModuleAlong.ActionFormula
import Canon.Lemmas.FurtherTheory.RelativeTensor.LocalizedBar
import Canon.Lemmas.FurtherTheory.RelativeTensor.SelfTensorProduct
import Canon.Lemmas.InfinityCat.MonoidalTensorExists

/-!
# The multiplication of a monoidal infinity-category exists

Every monoidal infinity-category `E` has a multiplication `E ×_E E ⟶ E` out of the bar construction
of its two actions on itself.

## Main results

* `FurtherTheory.exists_isBarMultiplication`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat

namespace FurtherTheory

variable {E : SSet.{u}} {q : E ⟶ NDelta.{u} 1}

/-- **The multiplication exists.** -/
theorem exists_isBarMultiplication (hq : IsDeltaMonoidal 1 q) : ∃ m, IsBarMultiplication q m := by
  obtain ⟨T, hT⟩ := hq.exists_isMonoidalProduct
  obtain ⟨m, hm, h⟩ := exists_selfTensorProduct hq
  obtain ⟨R, hR, -⟩ := UnitBar.exists_isEquivalence_rightSource hq hq (Category.id_comp q)
  have hL := ModuleAlong.fibreSource_ι (Category.id_comp q) 0
  exact ⟨m, fun _ he => isInvertibleEdge_of_isLocalization hm he, T, _, hT, entries_eq hR hL,
    (Category.assoc (barEnds q _ _) _ T).symm ▸ h hR hL hT⟩

end FurtherTheory
