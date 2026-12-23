/-
The clasp link of the 3-sphere: two unlinked components that cannot be split.
-/
import Canon.Kirby.BlowUp
import Canon.Lemmas.Kirby.ClaspDisc

/-!
# The clasp link is not split

The component `1` of the clasp link `Kirby.claspLink` has linking number `0` with the component
`0`, and it is not a split unknot: it is not the boundary of an embedded disc that misses the
component `0`.  So the linking number does not detect that a component is split from the others.

## Main results

* `Kirby.not_isSplitUnknot_claspLink_one`: the component `1` is not a split unknot.
-/

namespace Kirby

/-- **The component `1` of the clasp link is not a split unknot**: it is not the boundary of
an embedded disc that misses the component `0`, although its linking number with the
component `0` vanishes. -/
theorem not_isSplitUnknot_claspLink_one : ¬ IsSplitUnknot claspLink 1 := by
  rintro ⟨d, hd, hinj, -, hbd, hmiss⟩
  exact not_exists_disc_claspLink_one ⟨d, hd.continuous, hinj, hbd, hmiss 0 (by decide)⟩

end Kirby
