import Canon.Other.Proofs.Lemmas.Knot.Unknot.Disc
import Canon.Published3.Knot.UnknotDisc

/-!
# The flat disc of the round unknot

The proofs' flat disc `Canon.FlatDisc.unknotDisc` is a Seifert surface of the unit circle of the
plane `z = 0`, run with period one. The official `Published3.unknotDisc` is the same set of points
with the same normal field.

## Main result

* `Published3.Links.unknotDisc_eq`
-/

namespace Published3.Links

open Canon in
/-- **The flat disc of the round unknot.** The disc of the proofs and the official one have the same
points and the same normal field. -/
theorem unknotDisc_eq :
    (FlatDisc.unknotDisc.carrier, FlatDisc.unknotDisc.normal) = Published3.unknotDisc := by
  refine Prod.ext ?_ (funext fun _ => ?_)
  · ext p
    simp [FlatDisc.unknotDisc, FlatDisc.flatDisc, Published3.unknotDisc, Knot.planeDisc]
  · ext i
    fin_cases i <;> simp [FlatDisc.unknotDisc, FlatDisc.up, Published3.unknotDisc]

end Published3.Links
