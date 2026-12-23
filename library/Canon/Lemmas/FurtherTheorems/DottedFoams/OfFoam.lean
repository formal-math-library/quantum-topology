/-
Data of foams without dots.
-/
import Canon.Lemmas.FurtherTheorems.DottedFoams.FewerDots
import Canon.FurtherTheorems.DottedFoams.DottedCobordism

/-!
# Foams without dots

On a foam without dots nothing is cut down: data for the foam are data for it as a foam with dots,
and the maps of chains are equal.

## Main results

* `FurtherTheorems.DottedFoams.exists_data_ofFoam`: the data.
* `FurtherTheorems.DottedFoams.chainMap_ofFoam`: the maps of chains.
-/

open InstantonWeb

namespace FurtherTheorems.DottedFoams

variable {K₀ K₁ : Web} {F : Foam K₀ K₁} {a : SharpData K₀} {b : SharpData K₁}

private theorem isEmpty_dots_ofFoam (F : Foam K₀ K₁) : IsEmpty (DottedFoam.ofFoam F).dots :=
  Set.isEmpty_coe_sort.2 rfl

/-- **Data for a foam** are data for the foam without dots. -/
theorem exists_data_ofFoam (C : CobordismData F a b) :
    ∃ D : DottedCobordismData (.ofFoam F) a b, D.toCobordismData = C := by
  have := isEmpty_dots_ofFoam F
  obtain ⟨D⟩ := nonempty_dotCut_iff (X := C.cobordism) (δ := (DottedFoam.ofFoam F).point) |>.2
    C.goodCobordism.2.1
  exact ⟨⟨C, D⟩, rfl⟩

/-- **Without dots** the map of chains is that of the foam. -/
theorem chainMap_ofFoam (D : DottedCobordismData (.ofFoam F) a b) :
    D.cut.chainMap = D.toCobordismData.cobordism.chainMap :=
  have := isEmpty_dots_ofFoam F
  chainMap_eq D.cut

end FurtherTheorems.DottedFoams
