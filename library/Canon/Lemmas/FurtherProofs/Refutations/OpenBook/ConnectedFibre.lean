/-
Maps to the circle with a connected fibre are no powers.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Separation.Lemmas

/-!
# Maps to the circle with a connected fibre

Let a map to the circle without real lift be the `m`-th power of another one.  This one takes every
value, as a map that misses a value has a real lift, and on the fibre of the first map it takes
values in the `m`-th roots of unity.  So the fibre is connected only for `m = 1`.

## Main results

* `FurtherProofs.OpenBook.eq_one_of_eq_pow`: the exponent is one.
-/

open Set
open scoped Real

namespace FurtherProofs.OpenBook

variable {M : Type*} [TopologicalSpace M] {ρ σ : M → ℂ}

/-- A map to the circle that misses a value has a real lift. -/
theorem exists_lift_of_forall_ne (hσ : Continuous σ) (hσ1 : ∀ x, ‖σ x‖ = 1) {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (h : ∀ x, σ x ≠ ζ) :
    ∃ f : M → ℝ, Continuous f ∧ ∀ x, σ x = Complex.exp (2 * π * f x * Complex.I) := by
  have hζ0 : ζ ≠ 0 := fun h0 => by simp [h0] at hζ
  have hnorm (x : M) : ‖-(σ x / ζ)‖ = 1 := by rw [norm_neg, norm_div, hσ1, hζ, div_one]
  have hslit (x : M) : -(σ x / ζ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨fun ha => h x ?_, norm_ne_zero_iff.1 (by rw [hnorm]; exact one_ne_zero)⟩
    have h1 := Complex.norm_mul_exp_arg_mul_I (-(σ x / ζ))
    rw [hnorm, ha, Complex.exp_pi_mul_I, Complex.ofReal_one, one_mul, neg_inj] at h1
    rw [← div_eq_one_iff_eq hζ0, ← h1]
  refine ⟨fun x => (Complex.arg (-(σ x / ζ)) + Complex.arg (-ζ)) / (2 * π), ?_, fun x => ?_⟩
  · refine Continuous.div_const (Continuous.add ?_ continuous_const) _
    exact continuous_iff_continuousAt.2 fun x =>
      (Complex.continuousAt_arg (hslit x)).comp (f := fun x => -(σ x / ζ))
        (hσ.div_const _).neg.continuousAt
  · have h1 := Complex.norm_mul_exp_arg_mul_I (-(σ x / ζ))
    have h2 := Complex.norm_mul_exp_arg_mul_I (-ζ)
    rw [hnorm, Complex.ofReal_one, one_mul] at h1
    rw [norm_neg, hζ, Complex.ofReal_one, one_mul] at h2
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    rw [show (2 * π * (((Complex.arg (-(σ x / ζ)) + Complex.arg (-ζ)) / (2 * π) : ℝ) : ℂ) *
        Complex.I) = Complex.arg (-(σ x / ζ)) * Complex.I + Complex.arg (-ζ) * Complex.I by
      push_cast
      field_simp, Complex.exp_add, h1, h2]
    field_simp

/-- **A map with a connected fibre is no power**: if a map to the circle without real lift is the
`m`-th power of another one and its fibre is connected, then `m = 1`. -/
theorem eq_one_of_eq_pow (hσ : Continuous σ) (hσ1 : ∀ x, ‖σ x‖ = 1) {m : ℕ} (hm : 0 < m)
    (h : ∀ x, ρ x = σ x ^ m) (hfib : IsPreconnected {x | ρ x = 1})
    (hlift : ¬ ∃ f : M → ℝ, Continuous f ∧ ∀ x, ρ x = Complex.exp (2 * π * f x * Complex.I)) :
    m = 1 := by
  have hsurj {ζ : ℂ} (hζ : ‖ζ‖ = 1) : ∃ x, σ x = ζ := by
    by_contra! hne
    obtain ⟨f, hf, hfσ⟩ := exists_lift_of_forall_ne hσ hσ1 hζ hne
    refine hlift ⟨fun x => m * f x, continuous_const.mul hf, fun x => ?_⟩
    rw [h, hfσ, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  set ζ := Complex.exp (2 * π * Complex.I / m)
  have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm.ne'
  obtain ⟨x, hx⟩ := hsurj (norm_one (α := ℂ))
  obtain ⟨y, hy⟩ := hsurj (hζ.norm'_eq_one hm.ne')
  have hfin : {z : ℂ | z ^ m = 1}.Finite := by
    refine (Polynomial.nthRootsFinset m (1 : ℂ)).finite_toSet.subset fun z hz => ?_
    exact Finset.mem_coe.2 ((Polynomial.mem_nthRootsFinset hm _).2 hz)
  have hsub : (σ '' {x | ρ x = 1}).Subsingleton :=
    (Set.Countable.isTotallyDisconnected hfin.countable) _ (by
      rintro _ ⟨x, hx, rfl⟩
      exact (h x).symm.trans hx) (hfib.image _ hσ.continuousOn)
  have h1 : (1 : ℂ) = ζ := hsub ⟨x, by simp [h, hx], hx⟩
    ⟨y, by simp [h, hy, hζ.pow_eq_one], hy⟩
  exact Nat.dvd_one.1 (hζ.dvd_of_pow_eq_one 1 (by rw [pow_one, ← h1]))

end FurtherProofs.OpenBook

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
