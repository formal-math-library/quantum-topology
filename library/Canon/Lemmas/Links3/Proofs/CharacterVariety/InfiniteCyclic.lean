import Canon.Lemmas.CharacterVariety.Cyclic
import Canon.Published3.CharacterVariety.InfiniteCyclic

/-!
# Two descriptions of the characters of the infinite cyclic group

The namespace `CharacterVariety.Cyclic` and the namespace `Published3.InfiniteCyclic` both describe
the character variety of the infinite cyclic group: its bijection with the complex numbers, its
coordinate ring and the curve that it is.  The two descriptions are equal.

## Main results

* `Published3.Links.InfiniteCyclic.evalT_eq_traceEquiv`: the bijections with `ℂ` are equal.
* `Published3.Links.InfiniteCyclic.polyEquiv_eq_coordinateRingEquiv`: the isomorphisms from the
  polynomial ring are equal.
* `Published3.Links.InfiniteCyclic.curve_eq_characterCurve`: the curves are equal.
-/

open CharacterVariety

namespace Published3.Links.InfiniteCyclic

/-- The bijections of the characters of the infinite cyclic group with the complex numbers are
equal: both take the value at the generator. -/
theorem evalT_eq_traceEquiv : Cyclic.evalT = Published3.InfiniteCyclic.traceEquiv :=
  Equiv.ext fun _ => rfl

/-- The isomorphisms of the polynomial ring onto the coordinate ring of the set of characters of the
infinite cyclic group are equal: both send the variable to the trace function of the generator. -/
theorem polyEquiv_eq_coordinateRingEquiv :
    Cyclic.polyEquiv = Published3.InfiniteCyclic.coordinateRingEquiv :=
  AlgEquiv.ext fun _ => rfl

/-- The curves of all characters of the infinite cyclic group are equal. -/
theorem curve_eq_characterCurve : Cyclic.curve = Published3.InfiniteCyclic.characterCurve :=
  rfl

end Published3.Links.InfiniteCyclic
