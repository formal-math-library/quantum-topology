/-
Operators of first order which are complex linear outside a compact set.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Complex
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Local
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.TwistedFields

/-!
# Differential operators which are complex linear near infinity

Let `S` and `S'` be smooth fields of linear maps, for instance of complex structures, on the values
of functions and on those of their images under an operator of first order on twisted functions.
If the symbol commutes with them, the commutator of the operator has order zero.  If moreover it
vanishes outside a compact set, it is a limit of operators of finite rank.

## Main results

* `FurtherProofs.PropertyP.mem_approximable_of_hasCompactSupport`: multiplication by a field with
  compact support.
* `FurtherProofs.PropertyP.isAlmostComplex_of_local`: operators of first order.
-/
