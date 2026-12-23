import Canon.FurtherTheory.QuantumClassicalRing
import Canon.Lemmas.QuantumGroup.DCK.RegularAt

/-!
# The ring `A` of the classical limit as functions regular at `1`

* `FurtherTheory.ClassicalLimit.mem_classicalRing` and the membership lemmas that go with it.
-/

noncomputable section

namespace FurtherTheory.ClassicalLimit

open Polynomial

/-- `A` is the ring of functions regular at `1`. -/
theorem classicalRing_eq_regularAt : classicalRing = QuantumGroup.regularAt ℂ (1 : ℂ) :=
  rfl

/-- A rational function lies in `A` when its denominator does not vanish at `1`. -/
theorem mem_classicalRing {x : RatFunc ℂ} : x ∈ classicalRing ↔ x.denom.eval 1 ≠ 0 :=
  QuantumGroup.mem_regularAt (ζ := (1 : ℂ))

/-- A quotient of polynomials lies in `A` when the denominator does not vanish at `1`. -/
theorem div_mem_classicalRing (p : ℂ[X]) {r : ℂ[X]} (hr : r.eval 1 ≠ 0) :
    algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) r ∈ classicalRing :=
  QuantumGroup.div_mem_regularAt (ζ := (1 : ℂ)) p hr

/-- Polynomials lie in `A`. -/
theorem algebraMap_mem_classicalRing (p : ℂ[X]) :
    algebraMap ℂ[X] (RatFunc ℂ) p ∈ classicalRing :=
  QuantumGroup.algebraMap_mem_regularAt (ζ := (1 : ℂ)) p

/-- The value of a polynomial. -/
theorem classicalEval_algebraMap (p : ℂ[X]) :
    classicalEval ⟨_, algebraMap_mem_classicalRing p⟩ = p.eval 1 :=
  QuantumGroup.evalAt_algebraMap (ζ := (1 : ℂ)) p

/-- An element of `A` of nonzero value has its inverse in `A`. -/
theorem inv_mem_classicalRing {x : RatFunc ℂ} (hx : x ∈ classicalRing)
    (h : classicalEval ⟨x, hx⟩ ≠ 0) : x⁻¹ ∈ classicalRing :=
  QuantumGroup.inv_mem_regularAt (ζ := (1 : ℂ)) hx h

end FurtherTheory.ClassicalLimit

end
