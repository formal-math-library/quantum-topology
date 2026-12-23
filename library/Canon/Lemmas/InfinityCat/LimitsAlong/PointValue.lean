/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.LimitsAlong.Values
import Canon.Lemmas.InfinityCat.MarkedDescent.Homotopy

/-!
# The value at a point to which sections descend

If coCartesian sections over a fibre of `t` descend to one point, the fibre of the limits along `t`
is equivalent to the fibre of the coefficients at this point.

## Main results

* `InfinityCat.limitsAlong.isEquivalence_valueAt`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits

namespace InfinityCat.limitsAlong

open MarkedPair

variable {S T E : SSet.{u}} {t : T ⟶ S} {p : E ⟶ T} {s : S _⦋0⦌}

/-- **Descent to one point**: if coCartesian sections over the fibre of `t` descend to a point, the
value there is an equivalence. -/
theorem isEquivalence_valueAt [Quasicategory T] (hp : IsCoCartesianFibration p)
    {a : (fibre t s : SSet.{u}) _⦋0⦌}
    (h : Descends p (fibre t s).ι (SSet.const a : Δ[0] ⟶ _)) : IsEquivalence (valueAt p a) := by
  have : IsIso (stdSimplex.isTerminalObj₀.from (nerve (Discrete (ULift.{u} Unit)))) :=
    ⟨SSet.const (nerveEquiv.symm ⟨⟨()⟩⟩), by ext d x, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have h' := isEquivalence_lift_valueAt hp (h.comp (descends_of_isIso hp.1
    (stdSimplex.isTerminalObj₀.from (nerve (Discrete (ULift.{u} Unit))))))
  have key (b) (hb : b = a) (hv : IsEquivalence (Pi.lift fun _ : Unit => valueAt p b)) :
      IsEquivalence (valueAt p a) := by
    subst hb
    have := hv.2.1
    simpa using hv.comp (isEquivalence_of_isIso (productUniqueIso _).hom)
  exact key _ (Subtype.ext (by simp)) h'

end InfinityCat.limitsAlong
