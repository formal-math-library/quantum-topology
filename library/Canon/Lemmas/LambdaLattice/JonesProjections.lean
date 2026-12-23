import Canon.Lemmas.LambdaLattice.Shift
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Uniqueness of the Jones projections of a λ-lattice

The definition of a λ-lattice asks for a sequence of Jones projections to exist. This file shows
how far the algebras and the trace determine it.

* The conditional expectations and the modulus are determined
  (`LambdaLattice.cond_eq_of_alg_eq`, `LambdaLattice.modulus_eq_of_alg_eq`): Jones projections
  `e j` and `e' (j + 1)` of two sequences satisfy the Temperley-Lieb relations with both moduli.
* Two sequences that agree from the index `2 k + 1` on are exchanged by an automorphism of the
  algebras and the trace, the `k`-th power of the 2-shift of the first followed by the inverse of
  that of the second (`LambdaLattice.exists_starAlgEquiv_of_e_eq`).
* Two sequences can be mixed: the first `m` projections of one followed by the later projections
  of the other are again Jones projections (`LambdaLattice.mix`).
* Automorphisms that preserve the algebras and the trace have limits along a free ultrafilter,
  because the algebras have finite dimension
  (`LambdaLattice.exists_starAlgEquiv_of_eventually_eq`).
* Hence the Jones projections of a λ-lattice are unique up to an automorphism of the algebras
  and the trace (`LambdaLattice.isomorphic_of_alg_eq`), and two λ-lattices are isomorphic as
  soon as some isomorphism of star-algebras matches their algebras and their traces
  (`LambdaLattice.isomorphic_iff_exists_starAlgEquiv`).
-/

open Module

namespace LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L L' : LambdaLattice 𝔄}

/-! ### The conditional expectations and the modulus -/

/-- The algebras and the trace of a λ-lattice determine its conditional expectations. -/
theorem cond_eq_of_alg_eq (h₁ : ∀ i j, L.alg i j = L'.alg i j) (h₂ : ∀ x, L.tr x = L'.tr x)
    (i j : ℕ) (x : 𝔄) : L.cond i j x = L'.cond i j x := by
  refine L.cond_eq_of_tr_mul_eq (h₁ i j ▸ L'.cond_mem i j x) fun z hz => ?_
  rw [h₂, h₂, L'.tr_cond_mul i j x z (h₁ i j ▸ hz)]

/-- Jones projections of neighbouring indices of two λ-lattices on the same algebras, with the
same trace, satisfy the Temperley-Lieb relation: `e j e' (j + 1) e j = d'⁻² e j`. -/
theorem e_mul_e_succ_mul_e_of_alg_eq (h₁ : ∀ i j, L.alg i j = L'.alg i j)
    (h₂ : ∀ x, L.tr x = L'.tr x) {j : ℕ} (hj : 1 ≤ j) :
    L.e j * L'.e (j + 1) * L.e j = ((L'.modulus : ℂ)⁻¹ ^ 2) • L.e j := by
  have hmem : L'.e (j + 1) ∈ L.alg j (j + 2) := h₁ j (j + 2) ▸ L'.e_mem (j + 1) (by omega)
  rw [L.e_mul_mul_e' j (j + 2) hj (by omega) _ hmem, cond_eq_of_alg_eq h₁ h₂,
    L'.cond_e' (j + 1) (j + 2) (by omega) (by omega), smul_mul_assoc, one_mul]

/-- Jones projections of neighbouring indices of two λ-lattices on the same algebras, with the
same trace, satisfy the Temperley-Lieb relation: `e' (j + 1) e j e' (j + 1) = d⁻² e' (j + 1)`. -/
theorem e_succ_mul_e_mul_e_succ_of_alg_eq (h₁ : ∀ i j, L.alg i j = L'.alg i j)
    (h₂ : ∀ x, L.tr x = L'.tr x) {j : ℕ} (hj : 1 ≤ j) :
    L'.e (j + 1) * L.e j * L'.e (j + 1) = ((L.modulus : ℂ)⁻¹ ^ 2) • L'.e (j + 1) := by
  have hmem : L.e j ∈ L'.alg (j - 1) (j + 1) := h₁ (j - 1) (j + 1) ▸ L.e_mem j hj
  rw [L'.e_mul_mul_e (j - 1) (j + 1) (by omega) _ hmem, ← cond_eq_of_alg_eq h₁ h₂,
    Nat.add_sub_cancel, L.cond_e (j - 1) j (by omega), smul_mul_assoc, one_mul]

/-- **The modulus is determined by the algebras and the trace**: two λ-lattices on the same
algebras, with the same trace, have the same modulus, whatever their Jones projections. -/
theorem modulus_eq_of_alg_eq (h₁ : ∀ i j, L.alg i j = L'.alg i j) (h₂ : ∀ x, L.tr x = L'.tr x) :
    L.modulus = L'.modulus := by
  refine L.modulus_eq_of_inv_sq_eq L' ?_
  have ha := e_mul_e_succ_mul_e_of_alg_eq h₁ h₂ (j := 1) le_rfl
  have hb := e_succ_mul_e_mul_e_succ_of_alg_eq h₁ h₂ (j := 1) le_rfl
  have h3 : L.e 1 * L'.e (1 + 1) * L.e 1 * (L'.e (1 + 1) * L.e 1) =
      ((L'.modulus : ℂ)⁻¹ ^ 2 * (L.modulus : ℂ)⁻¹ ^ 2) • L.e 1 := by
    calc L.e 1 * L'.e (1 + 1) * L.e 1 * (L'.e (1 + 1) * L.e 1)
        = L.e 1 * (L'.e (1 + 1) * L.e 1 * L'.e (1 + 1)) * L.e 1 := by simp only [mul_assoc]
      _ = ((L'.modulus : ℂ)⁻¹ ^ 2 * (L.modulus : ℂ)⁻¹ ^ 2) • L.e 1 := by
        rw [hb, mul_smul_comm, smul_mul_assoc, ha, smul_smul, mul_comm]
  have h4 : L.e 1 * L'.e (1 + 1) * L.e 1 * (L'.e (1 + 1) * L.e 1) =
      ((L'.modulus : ℂ)⁻¹ ^ 2 * (L'.modulus : ℂ)⁻¹ ^ 2) • L.e 1 := by
    rw [ha, smul_mul_assoc, ← mul_assoc, ha, smul_smul]
  rw [h3] at h4
  have h5 := smul_left_injective ℂ (L.e_ne_zero le_rfl) h4
  exact (mul_left_cancel₀ L'.inv_modulus_sq_ne_zero h5)

/-! ### Jones projections that agree from some index on -/

variable (L) in
/-- The `k`-th power of the 2-shift, as a homomorphism of star-algebras. -/
noncomputable def shiftPow : ℕ → (𝔄 →⋆ₐ[ℂ] 𝔄)
  | 0 => StarAlgHom.id ℂ 𝔄
  | k + 1 => L.shiftHom.comp (shiftPow k)

/-- The `k`-th power of the 2-shift is its `k`-th iterate. -/
theorem shiftPow_apply (k : ℕ) (x : 𝔄) : L.shiftPow k x = L.shift^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih]
    rfl

/-- If the Jones projections of two λ-lattices on the same algebras, with the same trace, agree
from the index `2 k + 1` on, then some automorphism of the algebras and the trace carries the
Jones projections of the first to those of the second: the composite of the `k`-th power of the
2-shift of the first with the inverse of that of the second. -/
theorem exists_starAlgEquiv_of_e_eq (h₁ : ∀ i j, L.alg i j = L'.alg i j)
    (h₂ : ∀ x, L.tr x = L'.tr x) (k : ℕ) (h₃ : ∀ j, 2 * k + 1 ≤ j → L.e j = L'.e j) :
    ∃ θ : 𝔄 ≃⋆ₐ[ℂ] 𝔄, (∀ i j x, x ∈ L.alg i j ↔ θ x ∈ L.alg i j) ∧
      (∀ j, θ (L.e j) = L'.e j) ∧ ∀ x, L.tr (θ x) = L.tr x := by
  have hex : ∀ x, ∃ x', L'.shiftPow k x' = L.shiftPow k x := by
    intro x
    obtain ⟨n, hn⟩ := L.exists_mem_alg x
    have h : L.shift^[k] x ∈ L'.alg (0 + 2 * k) (n + 2 * k) :=
      h₁ _ _ ▸ (iterate_shift_mem_iff k).2 hn
    obtain ⟨x', -, hx'⟩ := exists_iterate_shift_eq k h
    exact ⟨x', by rw [shiftPow_apply, shiftPow_apply, hx']⟩
  have hinj : Function.Injective (L'.shiftPow k) := fun a b hab =>
    iterate_shift_injective (L := L') k (by rwa [shiftPow_apply, shiftPow_apply] at hab)
  have hinj' : Function.Injective (L.shiftPow k) := fun a b hab =>
    iterate_shift_injective (L := L) k (by rwa [shiftPow_apply, shiftPow_apply] at hab)
  choose f hf using hex
  let θ₀ : 𝔄 →⋆ₐ[ℂ] 𝔄 :=
    { toFun := f
      map_one' := hinj (by rw [hf, map_one, map_one])
      map_mul' := fun a b => hinj (by rw [hf, map_mul, map_mul, hf, hf])
      map_zero' := hinj (by rw [hf, map_zero, map_zero])
      map_add' := fun a b => hinj (by rw [hf, map_add, map_add, hf, hf])
      commutes' := fun c => hinj (by rw [hf, AlgHomClass.commutes, AlgHomClass.commutes])
      map_star' := fun a => hinj (by rw [hf, map_star, map_star, hf]) }
  have hθ₀ : ∀ x, θ₀ x = f x := fun _ => rfl
  have hbij : Function.Bijective θ₀ := by
    refine ⟨fun a b hab => hinj' ?_, fun y => ?_⟩
    · rw [← hf a, ← hf b, ← hθ₀ a, ← hθ₀ b, hab]
    · obtain ⟨n, hn⟩ := L.exists_mem_alg y
      have h : L'.shift^[k] y ∈ L.alg (0 + 2 * k) (n + 2 * k) :=
        (h₁ _ _).symm ▸ (iterate_shift_mem_iff k).2 (h₁ 0 n ▸ hn)
      obtain ⟨x, -, hx⟩ := exists_iterate_shift_eq k h
      exact ⟨x, hinj (by rw [hθ₀, hf, shiftPow_apply, shiftPow_apply, hx])⟩
  refine ⟨StarAlgEquiv.ofBijective θ₀ hbij, fun i j x => ?_, fun j => ?_, fun x => ?_⟩
  · rw [StarAlgEquiv.ofBijective_apply, hθ₀, ← iterate_shift_mem_iff (L := L) k (x := x),
      h₁ i j, ← iterate_shift_mem_iff (L := L') k (x := f x), ← shiftPow_apply, ← shiftPow_apply,
      hf, h₁]
  · rw [StarAlgEquiv.ofBijective_apply, hθ₀]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · refine hinj ?_
      rw [hf, L.e_zero, L'.e_zero, map_zero, map_zero]
    · refine hinj ?_
      rw [hf, shiftPow_apply, shiftPow_apply, iterate_shift_e k hj, iterate_shift_e k hj,
        h₃ _ (by omega)]
  · rw [StarAlgEquiv.ofBijective_apply, hθ₀, h₂ (f x), ← tr_iterate_shift (L := L') k,
      ← shiftPow_apply, hf, shiftPow_apply, ← h₂, tr_iterate_shift]

/-! ### Mixing two sequences of Jones projections -/

/-- The sequence that follows `e'` up to the index `m` and `e` after it. -/
def mixE {α : Type*} (e e' : ℕ → α) (m : ℕ) (j : ℕ) : α := if j ≤ m then e' j else e j

/-- The mixed sequence follows `e'` up to the index `m`. -/
theorem mixE_of_le {α : Type*} {e e' : ℕ → α} {m j : ℕ} (h : j ≤ m) : mixE e e' m j = e' j :=
  if_pos h

/-- The mixed sequence follows `e` after the index `m`. -/
theorem mixE_of_lt {α : Type*} {e e' : ℕ → α} {m j : ℕ} (h : m < j) : mixE e e' m j = e j :=
  if_neg (not_le.2 h)

/-- **Jones projections can be mixed.** Let `L` and `L'` be λ-lattices on the same algebras,
with the same trace. Then the Jones projections of `L'` up to the index `m`, followed by those
of `L`, are again Jones projections for these algebras. -/
def mix (L L' : LambdaLattice 𝔄) (h₁ : ∀ i j, L.alg i j = L'.alg i j)
    (h₂ : ∀ x, L.tr x = L'.tr x) (m : ℕ) : LambdaLattice 𝔄 :=
  { L with
    e := mixE L.e L'.e m
    e_zero := by rw [mixE_of_le (Nat.zero_le m), L'.e_zero]
    e_mem := fun j hj => by
      rcases Nat.lt_or_ge m j with h | h
      · rw [mixE_of_lt h]
        exact L.e_mem j hj
      · rw [mixE_of_le h]
        exact h₁ _ _ ▸ L'.e_mem j hj
    e_isStarProjection := fun j hj => by
      rcases Nat.lt_or_ge m j with h | h
      · rw [mixE_of_lt h]
        exact L.e_isStarProjection j hj
      · rw [mixE_of_le h]
        exact L'.e_isStarProjection j hj
    e_mul_comm := fun i j hi hij => by
      rcases Nat.lt_or_ge m i with h | h
      · rw [mixE_of_lt h, mixE_of_lt (by omega : m < j)]
        exact L.e_mul_comm i j hi hij
      · rcases Nat.lt_or_ge m j with h' | h'
        · rw [mixE_of_le h, mixE_of_lt h']
          exact (L.e_mul_comm_of_mem (by omega : i + 1 + 1 ≤ j)
            (h₁ _ _ ▸ L'.e_mem i hi)).symm
        · rw [mixE_of_le h, mixE_of_le h']
          exact L'.e_mul_comm i j hi hij
    e_mul_e_succ_mul_e := fun j hj => by
      rcases Nat.lt_or_ge m j with h | h
      · rw [mixE_of_lt h, mixE_of_lt (by omega : m < j + 1)]
        exact L.e_mul_e_succ_mul_e j hj
      · rcases Nat.lt_or_ge m (j + 1) with h' | h'
        · rw [mixE_of_le h, mixE_of_lt h']
          exact e_mul_e_succ_mul_e_of_alg_eq (fun i j => (h₁ i j).symm) (fun x => (h₂ x).symm) hj
        · rw [mixE_of_le h, mixE_of_le h', modulus_eq_of_alg_eq h₁ h₂]
          exact L'.e_mul_e_succ_mul_e j hj
    e_succ_mul_e_mul_e_succ := fun j hj => by
      rcases Nat.lt_or_ge m j with h | h
      · rw [mixE_of_lt h, mixE_of_lt (by omega : m < j + 1)]
        exact L.e_succ_mul_e_mul_e_succ j hj
      · rcases Nat.lt_or_ge m (j + 1) with h' | h'
        · rw [mixE_of_le h, mixE_of_lt h', modulus_eq_of_alg_eq h₁ h₂]
          exact e_succ_mul_e_mul_e_succ_of_alg_eq (fun i j => (h₁ i j).symm)
            (fun x => (h₂ x).symm) hj
        · rw [mixE_of_le h, mixE_of_le h', modulus_eq_of_alg_eq h₁ h₂]
          exact L'.e_succ_mul_e_mul_e_succ j hj
    e_mul_mul_e := fun i j hij x hx => by
      rcases Nat.lt_or_ge m j with h | h
      · rw [mixE_of_lt h]
        exact L.e_mul_mul_e i j hij x hx
      · rw [mixE_of_le h, cond_eq_of_alg_eq h₁ h₂]
        exact L'.e_mul_mul_e i j hij x (h₁ i j ▸ hx)
    e_mul_mul_e' := fun i j hi hij x hx => by
      rcases Nat.lt_or_ge m i with h | h
      · rw [mixE_of_lt h]
        exact L.e_mul_mul_e' i j hi hij x hx
      · rw [mixE_of_le h, cond_eq_of_alg_eq h₁ h₂]
        exact L'.e_mul_mul_e' i j hi hij x (h₁ i j ▸ hx)
    finrank_alg_mul_e := fun i j hij => by
      rcases Nat.lt_or_ge m j with h | h
      · rw [mixE_of_lt h]
        exact L.finrank_alg_mul_e i j hij
      · rw [mixE_of_le h, h₁ i (j + 1), h₁ i j]
        exact L'.finrank_alg_mul_e i j hij
    cond_e := fun i j hij => by
      rcases Nat.lt_or_ge m j with h | h
      · rw [mixE_of_lt h]
        exact L.cond_e i j hij
      · rw [mixE_of_le h, cond_eq_of_alg_eq h₁ h₂, modulus_eq_of_alg_eq h₁ h₂]
        exact L'.cond_e i j hij
    cond_e' := fun j k hj hjk => by
      rcases Nat.lt_or_ge m j with h | h
      · rw [mixE_of_lt h]
        exact L.cond_e' j k hj hjk
      · rw [mixE_of_le h, cond_eq_of_alg_eq h₁ h₂, modulus_eq_of_alg_eq h₁ h₂]
        exact L'.cond_e' j k hj hjk }

/-! ### The trace form -/

section TraceForm

variable (L : LambdaLattice 𝔄)

/-- The trace of `star x * x` is a nonnegative real number. -/
theorem exists_tr_star_mul_self (x : 𝔄) : ∃ r : ℝ, 0 ≤ r ∧ L.tr (star x * x) = r := by
  by_cases hx : x = 0
  · exact ⟨0, le_rfl, by rw [hx, mul_zero, map_zero, Complex.ofReal_zero]⟩
  · obtain ⟨r, hr, h⟩ := L.tr_star_mul_self_pos x hx
    exact ⟨r, hr.le, h⟩

/-- The trace of a self-adjoint element is real. -/
theorem im_tr_eq_zero_of_star_eq {a : 𝔄} (ha : star a = a) : (L.tr a).im = 0 := by
  obtain ⟨r₁, -, hr₁⟩ := L.exists_tr_star_mul_self (1 + a)
  obtain ⟨r₂, -, hr₂⟩ := L.exists_tr_star_mul_self (1 - a)
  have e : a + a + a + a = star (1 + a) * (1 + a) - star (1 - a) * (1 - a) := by
    rw [star_add, star_sub, star_one, ha]
    noncomm_ring
  have h1 := congrArg L.tr e
  rw [map_add, map_add, map_add, map_sub, hr₁, hr₂] at h1
  have h2 := congrArg Complex.im h1
  simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, sub_zero] at h2
  linarith

/-- The trace is hermitian: its value at `star z` is the conjugate of its value at `z`. -/
theorem tr_star (z : 𝔄) : L.tr (star z) = (starRingEnd ℂ) (L.tr z) := by
  have h1 := L.im_tr_eq_zero_of_star_eq (a := z + star z) (by rw [star_add, star_star, add_comm])
  have h2 := L.im_tr_eq_zero_of_star_eq (a := Complex.I • (z - star z))
    (by rw [star_smul, star_sub, star_star, Complex.star_def, Complex.conj_I, neg_smul,
      ← smul_neg, neg_sub])
  rw [map_add] at h1
  rw [map_smul, map_sub, smul_eq_mul] at h2
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.sub_re,
    Complex.sub_im, zero_mul, one_mul, zero_add] at h1 h2
  apply Complex.ext
  · rw [Complex.conj_re]
    linarith
  · rw [Complex.conj_im]
    linarith

/-- A bound for the trace of a product: `|tr (a y)| ≤ tr (a a*) + tr (y* y)`. -/
theorem norm_tr_mul_le (a y : 𝔄) :
    ‖L.tr (a * y)‖ ≤ (L.tr (a * star a)).re + (L.tr (star y * y)).re := by
  have key : ∀ c : ℂ, (starRingEnd ℂ) c * c = 1 →
      2 * (c * L.tr (a * y)).re ≤ (L.tr (a * star a)).re + (L.tr (star y * y)).re := by
    intro c hc
    obtain ⟨r, hr, h⟩ := L.exists_tr_star_mul_self (star a - c • y)
    have e : star (star a - c • y) * (star a - c • y) =
        a * star a - c • (a * y) - (starRingEnd ℂ) c • star (a * y) +
          ((starRingEnd ℂ) c * c) • (star y * y) := by
      rw [star_sub, star_star, star_smul, sub_mul, mul_sub, mul_sub, smul_mul_assoc,
        mul_smul_comm, smul_mul_smul_comm, star_mul, Complex.star_def]
      abel
    rw [e, hc, one_smul, map_add, map_sub, map_sub, map_smul, map_smul, L.tr_star, smul_eq_mul,
      smul_eq_mul] at h
    have h' := congrArg Complex.re h
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re] at h'
    have h'' : ((starRingEnd ℂ) c * (starRingEnd ℂ) (L.tr (a * y))).re =
        (c * L.tr (a * y)).re := by
      rw [← map_mul, Complex.conj_re]
    rw [h''] at h'
    linarith
  have h1 := key 1 (by simp)
  have h2 := key (-1) (by simp)
  have h3 := key Complex.I (by simp)
  have h4 := key (-Complex.I) (by simp)
  simp only [one_mul, neg_mul, Complex.neg_re, Complex.I_mul_re] at h1 h2 h3 h4
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h5 : |(L.tr (a * y)).re| ≤ ((L.tr (a * star a)).re + (L.tr (star y * y)).re) / 2 :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have h6 : |(L.tr (a * y)).im| ≤ ((L.tr (a * star a)).re + (L.tr (star y * y)).re) / 2 :=
    abs_le.2 ⟨by linarith, by linarith⟩
  linarith

/-- Every linear functional on a finite-dimensional star-subalgebra is the trace pairing with
one of its elements. -/
theorem exists_forall_tr_mul_eq (S : StarSubalgebra ℂ 𝔄) [FiniteDimensional ℂ S]
    (φ : S →ₗ[ℂ] ℂ) : ∃ a ∈ S, ∀ y : S, φ y = L.tr (a * y) := by
  let T : S →ₗ[ℂ] Module.Dual ℂ S :=
    { toFun := fun a =>
        { toFun := fun y => L.tr ((a : 𝔄) * (y : 𝔄))
          map_add' := fun y y' => by
            show L.tr ((a : 𝔄) * ((y : 𝔄) + (y' : 𝔄))) = _
            rw [mul_add, map_add]
          map_smul' := fun c y => by
            show L.tr ((a : 𝔄) * (c • (y : 𝔄))) = _
            rw [mul_smul_comm, map_smul, RingHom.id_apply] }
      map_add' := fun a a' => LinearMap.ext fun y => by
        show L.tr (((a : 𝔄) + (a' : 𝔄)) * (y : 𝔄)) = L.tr ((a : 𝔄) * y) + L.tr ((a' : 𝔄) * y)
        rw [add_mul, map_add]
      map_smul' := fun c a => LinearMap.ext fun y => by
        show L.tr ((c • (a : 𝔄)) * (y : 𝔄)) = c • L.tr ((a : 𝔄) * y)
        rw [smul_mul_assoc, map_smul] }
  have hT : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun a ha => ?_
    have h1 : L.tr ((a : 𝔄) * star (a : 𝔄)) = 0 :=
      congrArg (fun f : Module.Dual ℂ S => f (star a)) ha
    have h2 : star (a : 𝔄) = 0 := L.eq_zero_of_tr_star_mul_self (by rwa [star_star])
    exact Subtype.ext (star_eq_zero.1 h2)
  have hsurj : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).1 hT
  obtain ⟨a, ha⟩ := hsurj φ
  exact ⟨a.1, a.2, fun y => by rw [← ha]; rfl⟩

/-- Coordinates on a finite-dimensional star-subalgebra: elements `a i` and `b i` with
`y = ∑ i, tr (a i * y) • b i` for every `y` in it. -/
theorem exists_coordinates (S : StarSubalgebra ℂ 𝔄) [FiniteDimensional ℂ S] :
    ∃ (d : ℕ) (a b : Fin d → 𝔄), (∀ i, b i ∈ S) ∧ ∀ y ∈ S, y = ∑ i, L.tr (a i * y) • b i := by
  let bas := Module.finBasis ℂ S
  choose a ha ha' using fun i => L.exists_forall_tr_mul_eq S (bas.coord i)
  refine ⟨finrank ℂ S, a, fun i => (bas i : 𝔄), fun i => (bas i).2, fun y hy => ?_⟩
  have h : ((∑ i, bas.repr ⟨y, hy⟩ i • bas i : S) : 𝔄) = y :=
    congrArg Subtype.val (bas.sum_repr ⟨y, hy⟩)
  rw [AddSubmonoidClass.coe_finsetSum] at h
  conv_lhs => rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h3 : bas.repr ⟨y, hy⟩ i = L.tr (a i * y) := ha' i ⟨y, hy⟩
  rw [← h3]
  rfl

end TraceForm

/-! ### Limits of automorphisms -/

section Limit

open Filter Topology

/-- A bounded sequence of complex numbers converges along the free ultrafilter. -/
theorem exists_tendsto_hyperfilter {s : ℕ → ℂ} {C : ℝ} (h : ∀ k, ‖s k‖ ≤ C) :
    ∃ l, Tendsto s (hyperfilter ℕ) (𝓝 l) := by
  have hK : IsCompact (Metric.closedBall (0 : ℂ) C) := isCompact_closedBall 0 C
  obtain ⟨l, -, hl⟩ := hK.ultrafilter_le_nhds ((hyperfilter ℕ).map s) (by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    exact univ_mem' fun k => by simpa using h k)
  exact ⟨l, by rwa [Ultrafilter.coe_map] at hl⟩

variable (L : LambdaLattice 𝔄) (θ : ℕ → 𝔄 ≃⋆ₐ[ℂ] 𝔄)

/-- The element `y` is the limit of the elements `θ k x` along the free ultrafilter, for the
pairings with the trace. -/
def IsUltralimit (x y : 𝔄) : Prop :=
  ∀ z, Tendsto (fun k => L.tr (z * θ k x)) (hyperfilter ℕ) (𝓝 (L.tr (z * y)))

variable {L θ}

/-- Limits are unique, because the trace is faithful. -/
theorem IsUltralimit.unique {x y y' : 𝔄} (h : L.IsUltralimit θ x y) (h' : L.IsUltralimit θ x y') :
    y = y' := by
  have h1 : ∀ z, L.tr (z * y) = L.tr (z * y') := fun z => tendsto_nhds_unique (h z) (h' z)
  have h2 : L.tr (star (y - y') * (y - y')) = 0 := by
    rw [mul_sub, map_sub, h1, sub_self]
  exact sub_eq_zero.1 (L.eq_zero_of_tr_star_mul_self h2)

/-- The limit of a sum is the sum of the limits. -/
theorem isUltralimit_add {x y x' y' : 𝔄} (h : L.IsUltralimit θ x y)
    (h' : L.IsUltralimit θ x' y') : L.IsUltralimit θ (x + x') (y + y') := fun z => by
  simp only [map_add, mul_add]
  exact (h z).add (h' z)

/-- The limit of the adjoints is the adjoint of the limit, because the trace is hermitian. -/
theorem isUltralimit_star {x y : 𝔄} (h : L.IsUltralimit θ x y) :
    L.IsUltralimit θ (star x) (star y) := fun z => by
  have e : ∀ w : 𝔄, L.tr (z * star w) = (starRingEnd ℂ) (L.tr (star z * w)) := fun w => by
    rw [← L.tr_star, star_mul, star_star, L.tr_mul_comm]
  simp only [map_star, e]
  exact (Complex.continuous_conj.tendsto _).comp (h (star z))

/-- An eventually constant sequence has its eventual value as limit. -/
theorem isUltralimit_of_eventually_eq {x y : 𝔄} (h : ∃ K, ∀ k, K ≤ k → θ k x = y) :
    L.IsUltralimit θ x y := fun z => by
  obtain ⟨K, hK⟩ := h
  have h1 : Tendsto (fun k => L.tr (z * θ k x)) atTop (𝓝 (L.tr (z * y))) :=
    tendsto_atTop_of_eventually_const (i₀ := K) fun k hk => by rw [hK k hk]
  exact h1.mono_left (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)

variable (hθ : ∀ k i j x, x ∈ L.alg i j → θ k x ∈ L.alg i j) (htr : ∀ k x, L.tr (θ k x) = L.tr x)

include hθ htr

/-- The images of an element of `A i j` under trace-preserving automorphisms of the algebras
have a limit in `A i j`. -/
theorem exists_isUltralimit {i j : ℕ} {x : 𝔄} (hx : x ∈ L.alg i j) :
    ∃ y ∈ L.alg i j, L.IsUltralimit θ x y := by
  have := L.alg_finite i j
  obtain ⟨d, a, b, hb, hab⟩ := L.exists_coordinates (L.alg i j)
  have hbound : ∀ n k, ‖L.tr (a n * θ k x)‖ ≤
      (L.tr (a n * star (a n))).re + (L.tr (star x * x)).re := fun n k => by
    have := L.norm_tr_mul_le (a n) (θ k x)
    rwa [← map_star, ← map_mul, htr] at this
  choose l hl using fun n => exists_tendsto_hyperfilter (hbound n)
  refine ⟨∑ n, l n • b n, sum_mem fun n _ => (L.alg i j).smul_mem (hb n) _, fun z => ?_⟩
  have e1 : ∀ k, L.tr (z * θ k x) = ∑ n, L.tr (a n * θ k x) * L.tr (z * b n) := fun k => by
    conv_lhs => rw [hab (θ k x) (hθ k i j x hx)]
    rw [Finset.mul_sum, map_sum]
    exact Finset.sum_congr rfl fun n _ => by rw [mul_smul_comm, map_smul, smul_eq_mul]
  have e2 : L.tr (z * ∑ n, l n • b n) = ∑ n, l n * L.tr (z * b n) := by
    rw [Finset.mul_sum, map_sum]
    exact Finset.sum_congr rfl fun n _ => by rw [mul_smul_comm, map_smul, smul_eq_mul]
  simp only [e1, e2]
  exact tendsto_finsetSum _ fun n _ => (hl n).mul_const _

/-- **A limit of automorphisms.** Let `θ 0, θ 1, …` be automorphisms of the union of a λ-lattice
that preserve its algebras and its trace, and suppose that the images `θ k (u j)` of certain
elements are eventually equal to `v j`. Then some automorphism that preserves the algebras and
the trace carries every `u j` to `v j`: the limit of the `θ k` along a free ultrafilter, which
exists because the algebras have finite dimension and the trace is preserved. -/
theorem exists_starAlgEquiv_of_eventually_eq (u v : ℕ → 𝔄)
    (huv : ∀ j, ∃ K, ∀ k, K ≤ k → θ k (u j) = v j) :
    ∃ φ : 𝔄 ≃⋆ₐ[ℂ] 𝔄, (∀ i j x, x ∈ L.alg i j ↔ φ x ∈ L.alg i j) ∧ (∀ j, φ (u j) = v j) ∧
      ∀ x, L.tr (φ x) = L.tr x := by
  have hex : ∀ x, ∃ y, L.IsUltralimit θ x y := fun x => by
    obtain ⟨n, hn⟩ := L.exists_mem_alg x
    obtain ⟨y, -, hy⟩ := exists_isUltralimit hθ htr hn
    exact ⟨y, hy⟩
  choose f hf using hex
  have hmem : ∀ i j x, x ∈ L.alg i j → f x ∈ L.alg i j := fun i j x hx => by
    obtain ⟨y, hy, hy'⟩ := exists_isUltralimit hθ htr hx
    rw [(hf x).unique hy']
    exact hy
  have hmul : ∀ x x', f (x * x') = f x * f x' := by
    intro x x'
    obtain ⟨n, hn⟩ := L.exists_mem_alg x
    obtain ⟨n', hn'⟩ := L.exists_mem_alg x'
    have hx : x ∈ L.alg 0 (max n n') := L.alg_mono _ _ _ _ le_rfl (le_max_left _ _) hn
    have hx' : x' ∈ L.alg 0 (max n n') := L.alg_mono _ _ _ _ le_rfl (le_max_right _ _) hn'
    have := L.alg_finite 0 (max n n')
    obtain ⟨d, a, b, hb, hab⟩ := L.exists_coordinates (L.alg 0 (max n n'))
    refine (hf (x * x')).unique fun z => ?_
    have e : ∀ w w' : 𝔄, w ∈ L.alg 0 (max n n') → w' ∈ L.alg 0 (max n n') →
        L.tr (z * (w * w')) =
          ∑ p, ∑ q, L.tr (a p * w) * L.tr (a q * w') * L.tr (z * (b p * b q)) := by
      intro w w' hw hw'
      conv_lhs => rw [hab w hw, hab w' hw']
      rw [Finset.sum_mul_sum, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [smul_mul_smul_comm, mul_smul_comm, map_smul, smul_eq_mul]
    have e' : (fun k => L.tr (z * θ k (x * x'))) = fun k =>
        ∑ p, ∑ q, L.tr (a p * θ k x) * L.tr (a q * θ k x') * L.tr (z * (b p * b q)) :=
      funext fun k => by rw [map_mul (θ k), e _ _ (hθ k _ _ _ hx) (hθ k _ _ _ hx')]
    rw [e', e _ _ (hmem _ _ _ hx) (hmem _ _ _ hx')]
    exact tendsto_finsetSum _ fun p _ => tendsto_finsetSum _ fun q _ =>
      ((hf x (a p)).mul (hf x' (a q))).mul_const _
  have hadd : ∀ x x', f (x + x') = f x + f x' := fun x x' =>
    (hf (x + x')).unique (isUltralimit_add (hf x) (hf x'))
  have hone : f 1 = 1 :=
    (hf 1).unique (isUltralimit_of_eventually_eq ⟨0, fun k _ => map_one _⟩)
  have hzero : f 0 = 0 :=
    (hf 0).unique (isUltralimit_of_eventually_eq ⟨0, fun k _ => map_zero _⟩)
  let φ₀ : 𝔄 →⋆ₐ[ℂ] 𝔄 :=
    { toFun := f
      map_one' := hone
      map_mul' := hmul
      map_zero' := hzero
      map_add' := hadd
      commutes' := fun c => (hf _).unique
        (isUltralimit_of_eventually_eq ⟨0, fun k _ => AlgHomClass.commutes (θ k) c⟩)
      map_star' := fun x => (hf (star x)).unique (isUltralimit_star (hf x)) }
  have hφ₀ : ∀ x, φ₀ x = f x := fun _ => rfl
  have htr' : ∀ x, L.tr (f x) = L.tr x := fun x => by
    have h1 := hf x 1
    simp only [one_mul, htr] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hinj : Function.Injective φ₀ := by
    refine (injective_iff_map_eq_zero φ₀).2 fun x hx => ?_
    refine L.eq_zero_of_tr_star_mul_self ?_
    rw [← htr', ← hφ₀, map_mul, map_star, hx, mul_zero, map_zero]
  have hsurj : ∀ i j y, y ∈ L.alg i j → ∃ x ∈ L.alg i j, f x = y := by
    intro i j y hy
    have := L.alg_finite i j
    let g : L.alg i j →ₗ[ℂ] L.alg i j :=
      { toFun := fun a => ⟨f a.1, hmem i j a.1 a.2⟩
        map_add' := fun a b => Subtype.ext (hadd a.1 b.1)
        map_smul' := fun c a => Subtype.ext (map_smul φ₀ c a.1) }
    have hg : Function.Injective g := fun a b hab =>
      Subtype.ext (hinj (congrArg Subtype.val hab))
    obtain ⟨a, ha⟩ := (LinearMap.injective_iff_surjective.1 hg) ⟨y, hy⟩
    exact ⟨a.1, a.2, congrArg Subtype.val ha⟩
  have hbij : Function.Bijective φ₀ := by
    refine ⟨hinj, fun y => ?_⟩
    obtain ⟨n, hn⟩ := L.exists_mem_alg y
    obtain ⟨x, -, hx⟩ := hsurj 0 n y hn
    exact ⟨x, hx⟩
  refine ⟨StarAlgEquiv.ofBijective φ₀ hbij, fun i j x => ⟨hmem i j x, fun h => ?_⟩, fun j => ?_,
    htr'⟩
  · obtain ⟨x', hx', h'⟩ := hsurj i j _ h
    rw [StarAlgEquiv.ofBijective_apply, hφ₀] at h'
    rwa [← hinj (show φ₀ x' = φ₀ x from h')]
  · exact (hf (u j)).unique (isUltralimit_of_eventually_eq (huv j))

end Limit

/-! ### Uniqueness of the Jones projections -/

/-- **The Jones projections of a λ-lattice are unique up to an automorphism.** Two λ-lattices
on the same algebras, with the same trace, are isomorphic: some automorphism of the algebras and
the trace carries the Jones projections of the first to those of the second. -/
theorem isomorphic_of_alg_eq (h₁ : ∀ i j, L.alg i j = L'.alg i j)
    (h₂ : ∀ x, L.tr x = L'.tr x) : L.Isomorphic L' := by
  have key : ∀ k : ℕ, ∃ θ : 𝔄 ≃⋆ₐ[ℂ] 𝔄, (∀ i j x, x ∈ L.alg i j ↔ θ x ∈ L.alg i j) ∧
      (∀ j, θ (L.e j) = (mix L L' h₁ h₂ (2 * k)).e j) ∧ ∀ x, L.tr (θ x) = L.tr x :=
    fun k => exists_starAlgEquiv_of_e_eq (L := L) (L' := mix L L' h₁ h₂ (2 * k))
      (fun _ _ => rfl) (fun _ => rfl) k fun j hj => (mixE_of_lt (by omega)).symm
  choose θ hθ hθe hθtr using key
  obtain ⟨φ, hφ, hφe, hφtr⟩ := exists_starAlgEquiv_of_eventually_eq (L := L) (θ := θ)
    (fun k i j x => (hθ k i j x).1) hθtr L.e L'.e fun j =>
      ⟨j, fun k hk => (hθe k j).trans (mixE_of_le (by omega))⟩
  exact ⟨φ, fun i j x => by rw [← h₁ i j]; exact hφ i j x, hφe, fun x => by rw [← h₂, hφtr]⟩

variable {𝔅 : Type*} [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]

/-- **Isomorphism of λ-lattices is isomorphism of their algebras and traces.** Two λ-lattices
are isomorphic exactly when some isomorphism of star-algebras between the unions carries each
algebra `A i j` onto the algebra with the same indices and the trace to the trace: the
isomorphism can then be changed so that it carries the Jones projections as well. -/
theorem isomorphic_iff_exists_starAlgEquiv {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅} :
    L.Isomorphic L' ↔ ∃ φ : 𝔄 ≃⋆ₐ[ℂ] 𝔅, (∀ i j x, x ∈ L.alg i j ↔ φ x ∈ L'.alg i j) ∧
      ∀ x, L'.tr (φ x) = L.tr x := by
  refine ⟨fun ⟨φ, h₁, _, h₃⟩ => ⟨φ, h₁, h₃⟩, fun ⟨φ, h₁, h₃⟩ => ?_⟩
  refine (L.isomorphic_map φ).trans (isomorphic_of_alg_eq (fun i j => ?_) fun y => ?_)
  · show (L.alg i j).map (φ : 𝔄 →⋆ₐ[ℂ] 𝔅) = L'.alg i j
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (h₁ i j x).1 hx
    · intro hy
      refine ⟨φ.symm y, (h₁ i j _).2 ?_, φ.apply_symm_apply y⟩
      rwa [φ.apply_symm_apply]
  · show L.tr (φ.symm y) = L'.tr y
    rw [← h₃, φ.apply_symm_apply]

end LambdaLattice
