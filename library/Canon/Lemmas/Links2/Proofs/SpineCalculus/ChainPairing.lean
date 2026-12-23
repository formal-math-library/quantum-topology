import Canon.Lemmas.SpineCalculus.OneLoop.ChainPairing
import Canon.Published2.CuspPairing

/-!
# The pairing of chains on the cusps

## Main statements

* `Published2.Links.SpineCalculus.chainPairing_eq`: the pairing of two chains is minus twice the
  official intersection number of their fluxes.
-/

namespace Published2.Links.SpineCalculus

open Equiv Finset TuraevViro TuraevViro.GluedTetrahedra _root_.SpineCalculus.OneLoop

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- **The pairing of chains.** It is minus twice the official intersection number of the fluxes of
the chains out of the sides of the truncation triangles. -/
theorem chainPairing_eq (c c' : FaceCorner T → ℂ) : chainPairing c c' =
    -2 * Published2.CuspPairing.intersection T (chainFlux c) (chainFlux c') := by
  have h (f : Perm (Fin 4) → ℂ) :
      ∑ π : Perm (Fin 4) with Perm.sign π = 1, f π = ∑ π : {π // Perm.sign π = 1}, f π.1 :=
    Finset.sum_subtype _ (fun π => by simp) f
  rw [chainPairing_apply, ← Equiv.sum_comp turnWedge, Fintype.sum_prod_type,
    Published2.CuspPairing.intersection, mul_div_assoc', eq_div_iff (by norm_num), mul_sum, mul_sum,
    sum_mul]
  refine sum_congr rfl fun t _ => ?_
  rw [h, mul_sum, mul_sum, sum_mul]
  refine sum_congr rfl fun π _ => ?_
  simp [wedgeDet, turnWedge]
  ring

end Published2.Links.SpineCalculus
