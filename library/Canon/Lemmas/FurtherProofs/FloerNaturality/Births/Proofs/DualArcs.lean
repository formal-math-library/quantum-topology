/-
The arcs of dual circles on the surface after surgery.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BasedSurface

/-!
# The arcs of dual circles

A circle dual to the circle of a cut becomes an arc of the capped surface, from one new point to the
other. Two such arcs form a closed curve, which may die in a handlebody.

## Main definitions

* `FurtherProofs.FloerNaturality.Cut.Dual.arc`: the arc;
* `FurtherProofs.FloerNaturality.Cut.Dual.Near`: the closed curve of two arcs dies.
-/

noncomputable section

open Set Canon
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F : BasedSurface} {K : Cut F}

/-- The dual circle on the capped surface: an arc between the two new points. -/
def Cut.Dual.arc (e : K.Dual) : Set K.base :=
  K.cap.centres ∪ K.cap.toFun '' (e.curve.range \ K.curve.range)

/-- The closed curve made of the arcs of two dual circles dies in the handlebody `X`. -/
def Cut.Dual.Near (X : Body K.base) (e e' : K.Dual) : Prop :=
  ∃ (u : Path K.base.point (K.cap.disc₁ 0)) (a a' : Path (K.cap.disc₁ 0) (K.cap.disc₂ 0)),
    (∀ t, a t ∈ e.arc) ∧ (∀ t, a' t ∈ e'.arc) ∧
      FundamentalGroup.fromPath (.mk (((u.trans a).trans a'.symm).trans u.symm)) ∈ X

end FurtherProofs.FloerNaturality

end
