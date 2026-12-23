import Canon.Bridge.Proofs.CGP.Trace
import Canon.Published2.UnrolledSl2.ModifiedTrace

/-!
# The modified trace of the unrolled quantum group

The modules over the quotient of the unrolled quantum group of `sl(2)` by the powers of `E` and `F`
have a trace on their projective objects, `Canon.UnrolledWeightModule.projectiveTrace`.  The
isomorphism `CGP.Bridge.toOtherModule` from the official category of weight modules to that category
carries the official modified trace to it.

## Main results

* `Published2.Links.UnrolledSl2.projectiveTrace_eq`: the values on an endomorphism agree.
* `Published2.Links.UnrolledSl2.transportedTrace_eq`: `CGP.Bridge.transportedTrace`, the trace of
  the quotient read on weight modules, is `Published2.UnrolledSl2.modifiedTrace`.
-/

open CategoryTheory QuantumGroup.UnrolledSl2 CGP.Bridge

namespace Published2.Links.UnrolledSl2

variable {r : ℕ} [r.AtLeastTwo]

/-- **The trace of the quotient algebra is the modified trace** on every endomorphism of every
projective weight module. -/
theorem projectiveTrace_eq (P : (isProjective (WeightModuleB r)).FullSubcategory)
    (h : Projective ((toOtherModule r).obj P.obj)) (f : P.obj ⟶ P.obj) :
    Canon.UnrolledWeightModule.projectiveTrace r ((toOtherModule r).obj P.obj) h
      ((toOtherModule r).map f) = Published2.UnrolledSl2.modifiedTrace r P f :=
  (trace_eq (Classical.epsilon_spec (CGP.exists_isModifiedTrace r)) P f h).symm

/-- **The trace carried over from the quotient algebra is the modified trace**: for every `r ≥ 2`,
on the endomorphisms of every projective weight module. -/
theorem transportedTrace_eq : transportedTrace (r := r) = Published2.UnrolledSl2.modifiedTrace r :=
  isModifiedTrace_transportedTrace.eq (Classical.epsilon_spec (CGP.exists_isModifiedTrace r))

end Published2.Links.UnrolledSl2
