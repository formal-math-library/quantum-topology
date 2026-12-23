import Canon.Lemmas.Links3.Proofs.FactorizationHomology.LittleDiscs
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.GridCollage
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.Opposite

/-!
# The opposite of the little discs operad

`Canon.PartialGrid.opDiscs n` is the coherent nerve of the opposite of the category of operators of
the little discs operad.  It is the opposite of the official simplicial set `littleDiscsOperad n`.

## Main results

* `Published3.Links.DiscOperators.nonempty_opDiscs_iso`
-/

open CategoryTheory

namespace Published3.Links.DiscOperators

/-- **The coherent nerve of the opposite category of operators** is the opposite of the little discs
operad. -/
theorem nonempty_opDiscs_iso (n : ℕ) :
    Nonempty (SSet.uliftFunctor.{1, 0}.obj (Canon.PartialGrid.opDiscs n) ≅
      (littleDiscsOperad n).op) :=
  ⟨SSet.uliftFunctor.{1, 0}.mapIso (Canon.coherentNerve.opIso (Canon.LittleDiscs n)) ≪≫
    SSet.opFunctor.mapIso (nerveIso n)⟩

end Published3.Links.DiscOperators
