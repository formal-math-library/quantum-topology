/-
Derivatives of the invariants of a finite linear group modulo a prime.
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.GroupTheory.CosetCover
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Derivatives of invariants modulo a prime

A finite group acts linearly on a vector space and so on its polynomial algebra.  The power sums of
the translates of a vector are invariant.  If the derivatives of all invariants along a linear form
are divisible by a prime, the values of the form on the translates congruent to a vector add up to
zero, since a vanishing combination of powers splits by residues.

## Main definitions

* `FurtherTheory.GinzburgKazhdan.IsPolynomialModel`: the polynomial algebra with its group action
  and its derivations.

## Main results

* `FurtherTheory.GinzburgKazhdan.IsPolynomialModel.sum_filter_apply_eq_zero`: first derivatives.
* `FurtherTheory.GinzburgKazhdan.IsPolynomialModel.sum_filter_apply_sq_eq_zero`: second derivatives.
-/

noncomputable section

open Polynomial

namespace FurtherTheory.GinzburgKazhdan

/-- If a combination of the powers of some elements of a domain vanishes in every degree, the
coefficients that belong to one value add up to zero. -/
theorem sum_filter_eq_zero_of_forall_pow {A ι : Type*} [CommRing A] [IsDomain A] [Fintype ι]
    [DecidableEq A] {c x : ι → A} (h : ∀ k : ℕ, ∑ i, c i * x i ^ k = 0) (i₀ : ι) :
    ∑ i with x i = x i₀, c i = 0 := by
  have hP (P : A[X]) : ∑ i, c i * P.eval (x i) = 0 := by
    simp only [eval_eq_sum_range, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← mul_zero (P.coeff k), ← h k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  let P : A[X] := ∏ y ∈ (Finset.univ.image x).erase (x i₀), (X - C y)
  have hne : P.eval (x i₀) ≠ 0 := by
    rw [eval_prod, Finset.prod_ne_zero_iff]
    intro y hy
    rw [eval_sub, eval_X, eval_C, sub_ne_zero]
    exact (Finset.ne_of_mem_erase hy).symm
  have hsum := hP P
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun i ↦ x i = x i₀),
    Finset.sum_eq_zero (s := Finset.univ.filter fun i ↦ ¬x i = x i₀), add_zero] at hsum
  · rw [Finset.sum_congr rfl (g := fun i ↦ c i * P.eval (x i₀)) fun i hi ↦ by
      rw [(Finset.mem_filter.1 hi).2], ← Finset.sum_mul] at hsum
    exact (mul_eq_zero.1 hsum).resolve_right hne
  · intro i hi
    rw [eval_prod, Finset.prod_eq_zero (i := x i) (Finset.mem_erase.2
      ⟨(Finset.mem_filter.1 hi).2, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩) (by simp),
      mul_zero]

/-- If a combination of the powers of some elements is divisible by a prime in every degree, so is
the sum of the coefficients that belong to one residue. -/
theorem dvd_sum_filter_of_forall_pow {H ι : Type*} [CommRing H] [Fintype ι] {p : H}
    (hp : Prime p) {c x : ι → H} (h : ∀ k : ℕ, p ∣ ∑ i, c i * x i ^ k) (i₀ : ι)
    [DecidablePred fun i ↦ p ∣ x i - x i₀] : p ∣ ∑ i with p ∣ x i - x i₀, c i := by
  classical
  have : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).2 hp
  have hmk (a : H) : Ideal.Quotient.mk (Ideal.span {p}) a = 0 ↔ p ∣ a := by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have key := sum_filter_eq_zero_of_forall_pow
    (c := fun i ↦ Ideal.Quotient.mk (Ideal.span {p}) (c i))
    (x := fun i ↦ Ideal.Quotient.mk (Ideal.span {p}) (x i))
    (fun k ↦ by simpa using (hmk _).2 (h k)) i₀
  rw [← hmk, map_sum, ← key]
  refine Finset.sum_congr (Finset.filter_congr fun i _ ↦ ?_) fun _ _ ↦ rfl
  rw [← hmk, map_sub, sub_eq_zero]

variable {K Q H W : Type*} [Field K] [AddCommGroup Q] [Module K Q] [CommRing H] [Algebra K H]

/-- A prime divides no constant but zero. -/
theorem eq_zero_of_prime_dvd_algebraMap {p : H} (hp : Prime p) {t : K}
    (h : p ∣ algebraMap K H t) : t = 0 := by
  by_contra ht
  exact hp.not_isUnit (isUnit_of_dvd_unit h ((isUnit_iff_ne_zero.2 ht).map (algebraMap K H)))

variable (K) in
/-- In characteristic zero a prime that divides a positive multiple divides the element. -/
theorem dvd_of_dvd_natCast_add_one_mul [CharZero K] {p a : H} (hp : Prime p) {n : ℕ}
    (h : p ∣ (n + 1 : H) * a) : p ∣ a := by
  refine (hp.dvd_or_dvd h).resolve_left fun hd ↦ Nat.cast_add_one_ne_zero (R := K) n ?_
  exact eq_zero_of_prime_dvd_algebraMap (K := K) hp (by simpa using hd)

variable [Group W] [MulSemiringAction W H]

/-- An algebra that is the polynomial algebra on a vector space, with a linear group acting by
substitution and the derivations along the linear forms. -/
structure IsPolynomialModel (ρ : Representation K W Q) (j : Q →ₗ[K] H)
    (D : Module.Dual K Q →ₗ[K] Derivation K H H) : Prop where
  /-- The vectors generate the algebra. -/
  adjoin_eq_top : Algebra.adjoin K (Set.range j) = ⊤
  /-- A vector other than zero is prime. -/
  prime {q : Q} : q ≠ 0 → Prime (j q)
  /-- Only the multiples of a vector are divisible by it. -/
  mem_span {a q : Q} : a ≠ 0 → j a ∣ j q → q ∈ K ∙ a
  /-- The group acts by substitution. -/
  smul_apply (w : W) (q : Q) : w • j q = j (ρ w q)
  /-- A derivation takes the value of its linear form on each vector. -/
  derivation_apply (δ : Module.Dual K Q) (q : Q) : D δ (j q) = algebraMap K H (δ q)

namespace IsPolynomialModel

variable {ρ : Representation K W Q} {j : Q →ₗ[K] H} {D : Module.Dual K Q →ₗ[K] Derivation K H H}

/-- The group moves the derivations. -/
theorem smul_derivation [SMulCommClass W K H] (h : IsPolynomialModel ρ j D) (w : W)
    (δ : Module.Dual K Q) (g : H) : w • D δ g = D (δ ∘ₗ ρ w⁻¹) (w • g) := by
  induction (h.adjoin_eq_top ▸ Algebra.mem_top : g ∈ Algebra.adjoin K (Set.range j))
    using Algebra.adjoin_induction with
  | mem g hg =>
    obtain ⟨q, rfl⟩ := hg
    rw [h.smul_apply, h.derivation_apply, h.derivation_apply, smul_algebraMap,
      LinearMap.comp_apply, Representation.inv_self_apply]
  | algebraMap t => simp
  | add g g' _ _ hg hg' => rw [map_add, smul_add, hg, hg', smul_add, map_add]
  | mul g g' _ _ hg hg' =>
    rw [Derivation.leibniz, smul_add, smul_eq_mul, smul_eq_mul, smul_mul', smul_mul', hg, hg',
      smul_mul', Derivation.leibniz, smul_eq_mul, smul_eq_mul]

variable [Fintype W]

/-- The power sums of the translates of a vector are invariant. -/
theorem smul_sum_pow (h : IsPolynomialModel ρ j D) (ν : Q) (k : ℕ) (v : W) :
    v • ∑ w, j (ρ w ν) ^ k = ∑ w, j (ρ w ν) ^ k := by
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft v) _ _ fun w ↦ ?_
  rw [smul_pow', h.smul_apply, Equiv.coe_mulLeft, map_mul, Module.End.mul_apply]

/-- The derivative of a power sum, weighted by the powers of the derivatives. -/
theorem derivation_sum_pow (h : IsPolynomialModel ρ j D) (δ : Module.Dual K Q) (ν : Q) (r k : ℕ) :
    D δ (∑ w, algebraMap K H (δ (ρ w ν) ^ r) * j (ρ w ν) ^ (k + 1)) =
      (k + 1) * ∑ w, algebraMap K H (δ (ρ w ν) ^ (r + 1)) * j (ρ w ν) ^ k := by
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, Derivation.leibniz_pow,
    h.derivation_apply, smul_eq_mul, smul_eq_mul, nsmul_eq_mul, pow_succ (δ _), map_mul,
    Nat.add_sub_cancel]
  push_cast
  ring

omit [MulSemiringAction W H] in
/-- If the power sums with coefficients the powers of a linear form are divisible by a prime in
every degree, the sum of the coefficients over the translates congruent to the vector vanishes. -/
theorem sum_filter_apply_pow_eq_zero {δ : Module.Dual K Q} {p : H} (hp : Prime p) {r : ℕ} {ν : Q}
    (h : ∀ k : ℕ, p ∣ ∑ w : W, algebraMap K H (δ (ρ w ν) ^ r) * j (ρ w ν) ^ k)
    [DecidablePred fun w ↦ p ∣ j (ρ w ν - ν)] :
    ∑ w with p ∣ j (ρ w ν - ν), δ (ρ w ν) ^ r = 0 := by
  classical
  refine eq_zero_of_prime_dvd_algebraMap hp ?_
  rw [map_sum]
  convert dvd_sum_filter_of_forall_pow hp h 1 using 3
  simp

variable [CharZero K] {δ : Module.Dual K Q} {p : H}

/-- If the derivatives of all invariants are divisible by a prime, the values of the linear form on
the translates of a vector that are congruent to it add up to zero. -/
theorem sum_filter_apply_eq_zero (h : IsPolynomialModel ρ j D) (hp : Prime p)
    (hf : ∀ f : H, (∀ w : W, w • f = f) → p ∣ D δ f) (ν : Q)
    [DecidablePred fun w ↦ p ∣ j (ρ w ν - ν)] :
    ∑ w with p ∣ j (ρ w ν - ν), δ (ρ w ν) = 0 := by
  have key := sum_filter_apply_pow_eq_zero (δ := δ) (r := 1) (ν := ν) (ρ := ρ) (j := j) hp
    fun k ↦ dvd_of_dvd_natCast_add_one_mul K hp <| by
      rw [← h.derivation_sum_pow]
      simpa using hf _ (h.smul_sum_pow ν (k + 1))
  simpa using key

/-- If the second derivatives of all invariants are divisible by a prime, the squares of the values
of the linear form on the translates of a vector that are congruent to it add up to zero. -/
theorem sum_filter_apply_sq_eq_zero (h : IsPolynomialModel ρ j D) (hp : Prime p)
    (hf : ∀ f : H, (∀ w : W, w • f = f) → p ∣ D δ (D δ f)) (ν : Q)
    [DecidablePred fun w ↦ p ∣ j (ρ w ν - ν)] :
    ∑ w with p ∣ j (ρ w ν - ν), δ (ρ w ν) ^ 2 = 0 :=
  sum_filter_apply_pow_eq_zero (ρ := ρ) (j := j) hp fun k ↦
    dvd_of_dvd_natCast_add_one_mul K hp <| dvd_of_dvd_natCast_add_one_mul K hp (n := k + 1) <| by
      have h1 := h.derivation_sum_pow δ ν 0 (k + 1)
      simp only [pow_zero, map_one, one_mul] at h1
      have h2 := hf _ (h.smul_sum_pow ν (k + 1 + 1))
      rwa [h1, ← Nat.cast_add_one, ← nsmul_eq_mul, map_nsmul, h.derivation_sum_pow,
        nsmul_eq_mul, Nat.cast_add_one] at h2

end IsPolynomialModel

end FurtherTheory.GinzburgKazhdan
