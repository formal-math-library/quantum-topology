/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Jacobi.WheelingEquiv
import Canon.Lemmas.Jacobi.WheelingExp

/-!
# The wheeling map as an exponential

The wheeling map of series of open Jacobi diagrams is the exponential of the operator
`∑ b_{2n} ∂_{w_{2n}}`, where the powers are composites, and its inverse is the operator `∂_{Ω⁻¹}` of
the inverse of the wheels element.  In every degree these are sums with finitely many terms that are
not zero.

## Main results

* `Jacobi.eventually_component_wheelingEquiv_eq`: the exponential.
* `Jacobi.exists_eventually_component_wheelingEquiv_symm_eq`: the inverse.
-/

noncomputable section

namespace Jacobi

open Filter TangleSpace GradedCompletion

variable (k : Type*) [Field k] [CharZero k] (d : ℕ)
  (x : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)))

/-- **The wheeling map is the exponential** of `∑ b_{2n} ∂_{w_{2n}}`: in every degree it is the sum
of the exponential series, whose partial sums are constant from some index on.  The modified
Bernoulli numbers `b_m` are zero unless `m` is even and positive. -/
theorem eventually_component_wheelingEquiv_eq : ∀ᶠ N in atTop,
    component _ d (wheelingEquiv k x) = ∑ j ∈ Finset.range N, (j.factorial : k)⁻¹ •
      ((∑ m ∈ Finset.range N, algebraMap ℚ k (modifiedBernoulli m) •
        diffOp k () (Or.inl rfl) (wheel k m)) ^ j) (component _ d x) := by
  obtain ⟨n, hn⟩ := exists_mem_legsLE k (fun _ : Unit => SiteKind.asterisk) () (component _ d x)
  refine (eventually_gt_atTop n).mono fun N hN => ?_
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne_bot
  exact (component_mapL _ (fun _ _ => wheelingMap_mem_degreePart k () (Or.inl rfl)) d x).trans
    (wheelingMap_eq_sum_pow k () (Or.inl rfl) (legsLE_mono k _ () (Nat.lt_succ_iff.1 hN) hn))

/-- **The inverse of the wheeling map is `∂_{Ω⁻¹}`**, the operator of the inverse of the wheels
element: in every degree it is the sum of the operators of the terms of `Ω⁻¹`. -/
theorem exists_eventually_component_wheelingEquiv_symm_eq :
    ∃ Ω' : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)),
      wheelsElement k * Ω' = 1 ∧ ∀ d x, ∀ᶠ N in atTop, component _ d ((wheelingEquiv k).symm x) =
        (∑ e ∈ Finset.range N, diffOp k () (Or.inl rfl) (component _ e Ω')) (component _ d x) := by
  obtain ⟨Ω', h, hΩ⟩ := exists_wheelsElement_inverse k
    (κ := fun _ : Unit => SiteKind.asterisk) () (Or.inl rfl)
  refine ⟨Ω', h, fun d x => ?_⟩
  have hx : component _ d x =
      wheelingMap k () (Or.inl rfl) (component _ d ((wheelingEquiv k).symm x)) :=
    (congrArg (component _ d) ((wheelingEquiv k).apply_symm_apply x).symm).trans (component_mapL _
      (fun _ _ => wheelingMap_mem_degreePart k () (Or.inl rfl)) d ((wheelingEquiv k).symm x))
  obtain ⟨n, hn⟩ := exists_mem_legsLE k (fun _ : Unit => SiteKind.asterisk) ()
    (component _ d ((wheelingEquiv k).symm x))
  refine (eventually_gt_atTop n).mono fun N hN => ?_
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne_bot
  rw [hx]
  exact ((hΩ N _ (legsLE_mono k _ () (Nat.lt_succ_iff.1 hN) hn)).1).symm

end Jacobi

end
