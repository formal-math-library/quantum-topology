import Mathlib.Algebra.Ring.Commute
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Rings with a commutator equal to one

Let `t` be an element of a ring `R` in which the positive integers are units, such that
`r ↦ t * r - r * t` is surjective and locally nilpotent.  Then some `e` has commutator one with
`t`, and the powers of any such `e` are a basis of `R` over the centraliser of `t`, acting from
the left.  This is the shape of the endomorphisms of the induced crystal on a line, where `t` is
the coordinate and `e` a derivation.

## Main results

* `LanglandsTheory.bijective_sum_mul_pow`: the basis.
-/

namespace LanglandsTheory

variable {R : Type*} [Ring R]

/-- The commutator with an element, as an additive map. -/
def commutatorWith (t : R) : R →+ R :=
  AddMonoidHom.mulLeft t - AddMonoidHom.mulRight t

theorem commutatorWith_apply (t r : R) : commutatorWith t r = t * r - r * t := rfl

theorem commutatorWith_mul (t a b : R) :
    commutatorWith t (a * b) = commutatorWith t a * b + a * commutatorWith t b := by
  simp only [commutatorWith_apply]
  noncomm_ring

theorem mem_centralizer_singleton_iff {t p : R} :
    p ∈ Subring.centralizer ({t} : Set R) ↔ commutatorWith t p = 0 := by
  rw [Subring.mem_centralizer_iff, commutatorWith_apply, sub_eq_zero]
  exact ⟨fun h => h t rfl, fun h g hg => Set.mem_singleton_iff.1 hg ▸ h⟩

variable {t e : R} (he : commutatorWith t e = 1)

include he

theorem commutatorWith_pow_succ (n : ℕ) :
    commutatorWith t (e ^ (n + 1)) = (n + 1 : ℕ) * e ^ n := by
  induction n with
  | zero => simp [he]
  | succ n ih =>
    rw [pow_succ e (n + 1), commutatorWith_mul, ih, he, mul_one, mul_assoc, ← pow_succ,
      Nat.cast_add_one (n + 1), add_mul, one_mul]

theorem commutatorWith_mul_pow_succ {p : R} (hp : commutatorWith t p = 0) (n : ℕ) :
    commutatorWith t (p * e ^ (n + 1)) = (n + 1 : ℕ) * p * e ^ n := by
  rw [commutatorWith_mul, hp, zero_mul, zero_add, commutatorWith_pow_succ he, ← mul_assoc,
    (Nat.commute_cast p (n + 1)).eq]

omit he in
/-- The combination of the powers of `e` with coefficients on the left. -/
noncomputable def sumMulPow (t e : R) : (ℕ →₀ Subring.centralizer ({t} : Set R)) →+ R :=
  Finsupp.liftAddHom fun i =>
    (AddMonoidHom.mulRight (e ^ i)).comp (Subring.centralizer ({t} : Set R)).subtype.toAddMonoidHom

omit he in
theorem sumMulPow_single (i : ℕ) (p : Subring.centralizer ({t} : Set R)) :
    sumMulPow t e (Finsupp.single i p) = p * e ^ i :=
  Finsupp.liftAddHom_apply_single _ _ _

/-- Coefficients combining to zero vanish. -/
theorem injective_sum_mul_pow (hn : ∀ n : ℕ, n ≠ 0 → IsUnit (n : R)) (N : ℕ)
    (p : ℕ → Subring.centralizer ({t} : Set R))
    (h : ∑ i ∈ Finset.range N, (p i : R) * e ^ i = 0) : ∀ i < N, p i = 0 := by
  induction N generalizing p with
  | zero => simp
  | succ N ih =>
    have hd : ∑ i ∈ Finset.range N, ((i + 1 : ℕ) * (p (i + 1) : R)) * e ^ i = 0 := by
      have := congrArg (commutatorWith t) h
      rw [Finset.sum_range_succ', map_add, map_sum, pow_zero, mul_one,
        mem_centralizer_singleton_iff.1 (p 0).2, add_zero, map_zero] at this
      simpa only [commutatorWith_mul_pow_succ he (mem_centralizer_singleton_iff.1 (p _).2)]
        using this
    have hp : ∀ i < N, p (i + 1) = 0 := fun i hi => by
      have h0 := congrArg Subtype.val
        (ih (fun i => ((i + 1 : ℕ) : Subring.centralizer ({t} : Set R)) * p (i + 1))
          (by simpa using hd) i hi)
      exact Subtype.ext ((hn (i + 1) i.succ_ne_zero).mul_right_eq_zero.1 (by simpa using h0))
    rintro (_ | i) hi
    · refine Subtype.ext ?_
      rw [Finset.sum_range_succ', Finset.sum_eq_zero fun i hi => by
        rw [hp i (Finset.mem_range.1 hi)]; simp] at h
      simpa using h
    · exact hp i (by omega)

/-- **The powers of `e` are a basis over the centraliser of `t`.** -/
theorem bijective_sum_mul_pow (hn : ∀ n : ℕ, n ≠ 0 → IsUnit (n : R))
    (hnil : ∀ r : R, ∃ m : ℕ, (commutatorWith t)^[m] r = 0) :
    Function.Bijective (sumMulPow t e) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro c hc
    obtain ⟨N, hN⟩ : ∃ N, ∀ i ∈ c.support, i < N :=
      ⟨c.support.sup id + 1, fun i hi => Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)⟩
    have hsum : sumMulPow t e c = ∑ i ∈ Finset.range N, (c i : R) * e ^ i := by
      rw [sumMulPow, Finsupp.liftAddHom_apply,
        Finsupp.sum_of_support_subset c (fun i hi => Finset.mem_range.2 (hN i hi)) _
          (fun i _ => map_zero _)]
      rfl
    ext i
    by_cases hi : i < N
    · exact congrArg Subtype.val (injective_sum_mul_pow he hn N c (hsum.symm.trans hc) i hi)
    · exact congrArg Subtype.val (Finsupp.notMem_support_iff.1 fun h => hi (hN i h))
  · suffices ∀ (m : ℕ) (r : R), (commutatorWith t)^[m] r = 0 → r ∈ (sumMulPow t e).range from
      fun r => (hnil r).elim fun m hm => this m r hm
    intro m
    induction m with
    | zero => intro r hr; exact (show r = 0 from hr) ▸ zero_mem _
    | succ m ih =>
      intro r hr
      rw [Function.iterate_succ_apply] at hr
      obtain ⟨c, hc⟩ := ih _ hr
      -- a preimage of the commutator of `r` among the sums
      obtain ⟨q, hq, hqr⟩ : ∃ q ∈ (sumMulPow t e).range,
          commutatorWith t q = commutatorWith t r := by
        rw [← hc]
        clear hc
        induction c using Finsupp.induction_linear with
        | zero => exact ⟨0, zero_mem _, by simp⟩
        | add a b ha hb =>
          obtain ⟨x, hx, hxa⟩ := ha
          obtain ⟨y, hy, hyb⟩ := hb
          exact ⟨x + y, add_mem hx hy, by rw [map_add, hxa, hyb, map_add]⟩
        | single i p =>
          obtain ⟨u, hu⟩ := hn (i + 1) i.succ_ne_zero
          have hut : Commute (↑u⁻¹ : R) t :=
            (show Commute (↑u : R) t from hu ▸ Nat.cast_commute (i + 1) t).units_inv_left
          have hw : commutatorWith t (↑u⁻¹ * (p : R)) = 0 := by
            rw [commutatorWith_mul, mem_centralizer_singleton_iff.1 p.2, mul_zero, add_zero,
              commutatorWith_apply, hut.eq, sub_self, zero_mul]
          refine ⟨↑u⁻¹ * (p : R) * e ^ (i + 1),
            ⟨Finsupp.single (i + 1) ⟨↑u⁻¹ * (p : R), mem_centralizer_singleton_iff.2 hw⟩,
              sumMulPow_single _ _⟩, ?_⟩
          rw [sumMulPow_single, commutatorWith_mul_pow_succ he hw, ← hu, Units.mul_inv_cancel_left]
      have hc0 : commutatorWith t (r - q) = 0 := by rw [map_sub, hqr, sub_self]
      have := add_mem (show r - q ∈ (sumMulPow t e).range from
        ⟨Finsupp.single 0 ⟨_, mem_centralizer_singleton_iff.2 hc0⟩, by
          rw [sumMulPow_single, pow_zero, mul_one]⟩) hq
      rwa [sub_add_cancel] at this

end LanglandsTheory
