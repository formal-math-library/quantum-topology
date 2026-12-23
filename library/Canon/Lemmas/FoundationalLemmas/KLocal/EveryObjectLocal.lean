import Canon.AlgebraicTopology.ModelCategory.KLocal
import Canon.Lemmas.FoundationalLemmas.KLocal.AllFibrantModel

/-!
# A model category in which local objects differ from orthogonal ones

In `FoundationalLemmas.KLocal.AllFibrant` every object is fibrant and every set of homotopy classes
of maps is a point, so every object is local for every class of maps, also a two-point type, which
is not orthogonal to `∅ → *`. So homotopy classes cannot be replaced by maps in the definition of
local objects.

## Main results

* `FoundationalLemmas.KLocal.AllFibrant.isKLocal`: every object is local for every class.
-/

open CategoryTheory Limits HomotopicalAlgebra

namespace FoundationalLemmas.KLocal

namespace AllFibrant

/-- Every object is local for every class of maps: it is fibrant, and every set of homotopy
classes of maps is a point. -/
theorem isKLocal (K : MorphismProperty AllFibrant) (Z : AllFibrant) : IsKLocal K toPoint Z :=
  ⟨(fibration_iff _).2 (fibrations_apply _), fun _ _ _ _ => ⟨fun _ _ _ => Subsingleton.elim _ _,
    fun _ => ⟨eqToHom (Subsingleton.elim _ _), Subsingleton.elim _ _⟩⟩⟩

end AllFibrant

end FoundationalLemmas.KLocal
