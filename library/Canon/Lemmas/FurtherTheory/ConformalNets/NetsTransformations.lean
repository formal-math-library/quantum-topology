/-
The data of the dicategory of nets, defects and sectors exist.
-/
import Canon.Lemmas.FurtherTheory.ConformalNets.NetsDicategory

/-!
# Nets, defects and sectors form data of a dicategory of nets

The chosen coherence cells are data of a dicategory object in symmetric monoidal categories, and
these data are those of nets, defects and sectors.

## Main results

* `FurtherTheory.ConformalNets.exists_isNetsDicategory`: the data in symmetric monoidal categories.
-/

open CategoryTheory ConformalNet FieldTheoryResults.ConformalNets
open FieldTheoryResults (Dicategory)
open FieldTheoryResults.ConcreteTwoCategory (smc)

namespace FurtherTheory.ConformalNets

/-- **Nets, defects and sectors form data of a dicategory of nets**, whatever the chosen fusions,
vacuum sectors and identity sectors. -/
theorem exists_isNetsDicategory (O : FieldTheoryResults.ConformalNets.Operations) :
    ∃ T : Dicategory.Transformations smc.{1, 0}, IsNetsDicategory O T := by
  obtain ⟨C, rfl, hl, hr⟩ := exists_choices O
  exact ⟨_, isNetsDicategory ⟨C, hl, hr⟩⟩

end FurtherTheory.ConformalNets
