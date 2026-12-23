/-
The direction of a complex function without zeros, as a circle-valued function.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The direction of a complex function

The direction of a complex number `z ≠ 0` is the point `exp (i arg z)` of the unit circle. The
argument is not continuous, but the direction is.

* `Kuperberg.continuousOn_exp_arg`: the direction of a complex function is continuous where the
  function is continuous and not zero.
-/

namespace Kuperberg

/-- The direction of a complex function is continuous where the function is continuous and not
zero. -/
theorem continuousOn_exp_arg {X : Type*} [TopologicalSpace X] {q : X → ℂ} {s : Set X}
    (hq : ContinuousOn q s) (h0 : ∀ x ∈ s, q x ≠ 0) :
    ContinuousOn (fun x => Circle.exp (Complex.arg (q x))) s := by
  rw [continuousOn_iff_continuous_domRestrict] at hq ⊢
  have h1 : ∀ x : s, ‖q x / ‖q x‖‖ = 1 := fun x => by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (h0 x x.2))]
  have h2 : Continuous fun x : s => (⟨q x / ‖q x‖, mem_sphere_zero_iff_norm.2 (h1 x)⟩ : Circle) :=
    Continuous.subtype_mk
      (hq.div (Complex.continuous_ofReal.comp hq.norm) fun x => by simpa using h0 x x.2) _
  refine h2.congr fun x => Circle.ext ?_
  have h3 := Complex.norm_mul_exp_arg_mul_I (q x)
  rw [Set.domRestrict_apply, Circle.coe_exp, div_eq_iff (by simpa using h0 x x.2), mul_comm, h3]

end Kuperberg
