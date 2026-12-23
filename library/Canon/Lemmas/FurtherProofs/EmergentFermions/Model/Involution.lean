import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Lines

/-!
# Powers of a central involution
-/

universe w

namespace FurtherProofs.EmergentFermions

/-- The element determines the power of an involution that is not trivial. -/
theorem CentralInvolution.shift_injective {K : Type w} [Group K] {c : CentralInvolution K}
    (hc : c.elt ≠ 1) (k : K) : Function.Injective fun e => c.shift e k := fun e e' h => by
  obtain rfl | rfl := bit_cases e <;> obtain rfl | rfl := bit_cases e' <;> simp_all

end FurtherProofs.EmergentFermions
