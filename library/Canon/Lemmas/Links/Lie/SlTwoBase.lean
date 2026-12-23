/-
The positive root of `sl₂` for the base of its Chevalley generators.
-/
import Canon.Lemmas.Lie.Sl2Roots

/-!
# The positive root of `sl₂`

For the base that comes from the Chevalley generators `e`, `f`, `h` of `sl₂`, the positive roots are
those with the value `2` at `h`, and they have height one.
-/

namespace Published.Links.SlTwo

open LieAlgebra LieModule LieAlgebra.Sl2Chevalley

variable (K : Type*) [Field K] [CharZero K]

/-- The simple root of the base of the Chevalley generators has the value `2` at `h`. -/
theorem baseSupportEquiv_apply_hCartan :
    ((basis K).baseSupportEquiv ()).1.1 (hCartan K) = 2 :=
  ((basis K).baseSupp_apply_h' () ()).trans (by simp [basis])

/-- The positive roots for the base of the Chevalley generators are those with the value `2`. -/
theorem isPos_base_iff (α : (cartan K).root) :
    (basis K).base.IsPos α ↔ α.1 (hCartan K) = 2 := by
  have h := RootPairing.Base.isPos_of_mem_support ((basis K).baseSupportEquiv ()).2
  rcases forall_isPos_iff K (basis K).base with hb | hb
  · exact hb α
  · have h2 := (baseSupportEquiv_apply_hCartan K).symm.trans ((hb _).1 h)
    norm_num at h2

/-- The roots for the base of the Chevalley generators have height at most one. -/
theorem height_base_le (α : (cartan K).root) : (basis K).base.height α ≤ 1 := by
  by_cases hα : (basis K).base.IsPos α
  · have h := (isPos_base_iff K α).1 hα
    have : α = ((basis K).baseSupportEquiv ()).1 := Subtype.ext <| Weight.ext fun x ↦ by
      rw [weight_apply K α.1 x, h, weight_apply K _ x, baseSupportEquiv_apply_hCartan]
    rw [this, RootPairing.Base.height_one_of_mem_support ((basis K).baseSupportEquiv ()).2]
  · rw [RootPairing.Base.isPos_iff] at hα
    lia

end Published.Links.SlTwo
