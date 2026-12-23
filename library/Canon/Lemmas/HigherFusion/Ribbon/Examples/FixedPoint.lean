import Canon.HigherFusion.Ribbon.FixedPoint
import Canon.Lemmas.HigherFusion.Ribbon.Examples.Completeness

/-!
# The ribbon category of a group is a fixed point

## Main results

* `HigherFusion.GroupExample.isFixedPoint_ribbon`: the ribbon category of a group is complete.
-/

noncomputable section

namespace HigherFusion.GroupExample

variable {A : Type} [AddCommGroup A]

/-- The ribbon category of a group is complete. -/
theorem isFixedPoint_ribbon : (ribbon A).IsFixedPoint :=
  .of_reindex (isKMonoidal_category A) (hasAdjoints_category A) isWeakEquivalence_reindex_ribbon

end HigherFusion.GroupExample
