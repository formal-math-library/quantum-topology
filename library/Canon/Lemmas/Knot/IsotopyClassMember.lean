/-
The knots of an isotopy class of oriented knots.
-/
import Canon.Lemmas.Knot.CircleMap

/-!
# The knots of an isotopy class of oriented knots

An isotopy class of oriented knots is an element of the quotient of the oriented knots by isotopy.
This file reads off such a class which maps of the circle are knots of it, by the universal
property of the quotient and not through a map that sends a knot to its class.

## Main definitions

* `ParametrizedKnot.MemIsotopyClass k T`: the map `k` of the circle is a knot of the isotopy
  class `T` of oriented knots.

## Main statements

* `ParametrizedKnot.memIsotopyClass_quot_mk_iff`: `k` is a knot of the class of the oriented knot
  that `f` parametrizes exactly when `f` is isotopic to `k`.
* `ParametrizedKnot.memIsotopyClass_iff_quot_mk_eq`: `k` is a knot of the class `T` exactly when
  `T` is the class of the oriented knot that `k` parametrizes.
-/

namespace ParametrizedKnot

/-- The map `k` of the circle is a knot of the isotopy class `T` of oriented knots: the oriented
knots of `T` are the ones parametrized by maps of the circle isotopic to `k`.  The property is
read off the class: for the class of the oriented knot that `f` parametrizes it says that `f` is
isotopic to `k`, and this does not depend on `f`. -/
def MemIsotopyClass (k : ParametrizedKnot) (T : Quot OrientedKnot.Isotopic) : Prop :=
  Quot.lift
    (Quot.lift (fun f : ParametrizedKnot => f.Isotopic k) fun _ _ h =>
      propext ⟨fun hf => h.isotopic.symm.trans hf, fun hg => h.isotopic.trans hg⟩)
    (fun K L h => by
      obtain ⟨f, g, rfl, rfl, hfg⟩ := h
      exact propext ⟨fun hf => hfg.symm.trans hf, fun hg => hfg.trans hg⟩) T

/-- A map `k` of the circle is a knot of the isotopy class of the oriented knot that `f`
parametrizes exactly when `f` is isotopic to `k`. -/
theorem memIsotopyClass_quot_mk_iff {k f : ParametrizedKnot} :
    k.MemIsotopyClass (Quot.mk OrientedKnot.Isotopic (Quot.mk (Reparam 1) f)) ↔ f.Isotopic k :=
  Iff.rfl

/-- A map `k` of the circle is a knot of the isotopy class `T` exactly when `T` is the class of
the oriented knot that `k` parametrizes. -/
theorem memIsotopyClass_iff_quot_mk_eq {k : ParametrizedKnot} {T : Quot OrientedKnot.Isotopic} :
    k.MemIsotopyClass T ↔ Quot.mk OrientedKnot.Isotopic (Quot.mk (Reparam 1) k) = T := by
  obtain ⟨K, rfl⟩ := Quot.exists_rep T
  obtain ⟨f, rfl⟩ := Quot.exists_rep K
  rw [memIsotopyClass_quot_mk_iff, OrientedKnot.quot_mk_eq_iff]
  exact ⟨Isotopic.symm, Isotopic.symm⟩

end ParametrizedKnot
