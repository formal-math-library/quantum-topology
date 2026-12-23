import Canon.Bridge.Proofs.Kuperberg.CodeValue
import Canon.Lemmas.Links3.Proofs.Kuperberg.CrossingCode
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Computes
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.Moves.CodeValue
import Canon.Published3.Kuperberg.KuperbergValue

/-!
# Kuperberg's value of a crossing code

The proofs contract Kuperberg's tensors for the lists of the crossings on two families of circles,
and treat the contraction as one of several values of codes with the same invariance.  For simple
codes these are the official contraction and the official value.

## Main results

* `Published3.Links.CrossingCodes.kuperbergContraction_eq_circleContraction`,
  `Published3.Links.CrossingCodes.kuperbergContraction_eq_codeContraction`: the contraction.
* `Published3.Links.CrossingCodes.kuperbergValue_eq_normalised`: the value.
-/

open Canon.Kuperberg Module

namespace Published3.Links.CrossingCodes

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H] {g g' n : ℕ}
  {c : Canon.CrossingCode g g' n}

/-- The two traces of the left multiplications in the dual. -/
theorem dualLeftTrace_eq : dualLeftTrace k H = Canon.InvolutoryHopf.characterIntegral k H := by
  refine (Module.evalEquiv k H).injective (LinearMap.ext fun φ => ?_)
  rw [dualLeftTrace, LinearEquiv.apply_symm_apply]
  exact Canon.InvolutoryHopf.regularTrace_dualHopf (Canon.DualHopf.toDual.symm φ)

/-- Kuperberg's contraction of a simple code, in any basis. -/
theorem kuperbergContraction_eq_circleContraction {ι : Type*} [Fintype ι] (b : Basis ι k H)
    (h : c.IsSimple) : (ofSimple c h).kuperbergContraction k H =
      circleContraction k H b c.upper c.lower c.isPositive := by
  have hb : ∀ b : Bool, decide ((bif b then (1 : ℤˣ) else -1) = 1) = b := by decide
  have hs : (fun p => decide ((ofSimple c h).sign p = 1)) = c.isPositive := funext fun p => hb _
  rw [circleContraction_basis b (Module.finBasis k H) h.nodup_upper h.existsUnique_upper
    h.nodup_lower h.existsUnique_lower, CrossingCode.kuperbergContraction, dualLeftTrace_eq, ← hs]
  exact Kuperberg.codeValue_eq_circleContraction _ _ _ _

/-- Kuperberg's contraction of a simple code. -/
theorem kuperbergContraction_eq_codeContraction (h : c.IsSimple) :
    (ofSimple c h).kuperbergContraction k H = codeContraction k H c :=
  kuperbergContraction_eq_circleContraction _ h

/-- Kuperberg's value of a simple code. -/
theorem kuperbergValue_eq_normalised [Canon.IsInvolutoryHopf k H] [NeZero (finrank k H : k)]
    (h : c.IsSimple) {s : ℕ} (hs : s ≤ g) (hs' : s ≤ g') :
    (ofSimple c h).kuperbergValue k H s = (codeValue k H).normalised c s := by
  have hd : (finrank k H : k) ≠ 0 := NeZero.ne _
  have he : (s : ℤ) - g' - g = -((g' - s + (g - s) + s : ℕ) : ℤ) := by omega
  rw [CrossingCode.kuperbergValue, kuperbergContraction_eq_codeContraction, he, zpow_neg,
    zpow_natCast, pow_add, pow_add, mul_comm, ← div_eq_mul_inv]
  rfl

end Published3.Links.CrossingCodes
