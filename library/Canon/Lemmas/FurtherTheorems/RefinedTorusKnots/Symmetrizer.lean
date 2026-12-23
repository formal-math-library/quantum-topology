/-
The symmetrizer of the finite Hecke algebra and the unit of the spherical algebra.
-/
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Torus
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Field.GeomSum

/-!
# The symmetrizer of the finite Hecke algebra

Elements `T_1, …, T_n` with the relations of the finite Hecke algebra have a symmetrizer `e`, an
idempotent with `T_i e = v e = e T_i`, as soon as no `1 + v² + ⋯ + v^(2j)` with `j ≤ n` is zero.
In the double affine Hecke algebra it is the unit of the spherical algebra.

## Main definitions

* `FurtherTheorems.RefinedTorusKnots.symmetrizer`: the symmetrizer by a recursion.

## Main results

* `FurtherTheorems.RefinedTorusKnots.symmetrizer_spec`: its properties.
* `FurtherTheorems.RefinedTorusKnots.exists_spherical_unit`: the unit of the spherical algebra.
-/

noncomputable section

namespace FurtherTheorems.RefinedTorusKnots

open DAHA.TypeA Finset MulOpposite

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- The core of the recursion: multiplication by the next generator. -/
theorem mul_mul_mul_eq {a b : K} {v : Kˣ} {e p T U : A} (he : e = a • p + b • (p * U * p))
    (hpT : p * T = T * p) (hpe : p * e = e) (hUe : U * e = (v : K) • e)
    (hbraid : T * U * T = U * T * U)
    (hT : T * T = ((v : K) - ((v⁻¹ : Kˣ) : K)) • T + 1) :
    T * e * T * e = a • e + (v : K) • (e * T * e) - (((v⁻¹ : Kˣ) : K) * a) • (T * e) := by
  have h0 : p * (T * e) = T * e := by rw [← mul_assoc, hpT, mul_assoc, hpe]
  have h1 : T * p * T * e = ((v : K) - ((v⁻¹ : Kˣ) : K)) • (T * e) + e := by
    rw [mul_assoc, mul_assoc, h0, ← mul_assoc, hT, add_mul, smul_mul_assoc, one_mul]
  have h2 : T * (p * U * p) * T * e = (v : K) • (p * U * (T * e)) := by
    calc T * (p * U * p) * T * e = T * p * (U * (p * (T * e))) := by simp only [mul_assoc]
      _ = p * (T * U * T) * e := by rw [h0, ← hpT]; simp only [mul_assoc]
      _ = p * U * T * (U * e) := by rw [hbraid]; simp only [mul_assoc]
      _ = (v : K) • (p * U * (T * e)) := by rw [hUe, mul_smul_comm, mul_assoc (p * U)]
  have h3 : e * T * e = a • (T * e) + b • (p * U * (T * e)) := by
    nth_rw 1 [he]
    rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      mul_assoc p, h0, mul_assoc (p * U * p), mul_assoc (p * U), h0]
  have h4 : T * e * T * e = a • (T * p * T * e) + b • (T * (p * U * p) * T * e) := by
    nth_rw 1 [he]
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm]
  rw [h4, h1, h2, h3]
  module

/-- The symmetrizer of the first `m` generators `T` of a Hecke algebra, by the recursion
`e_(m+1) = [m+2]⁻¹ (e_m + v [m+1] e_m T_m e_m)` with `[m] = 1 + v² + ⋯ + v^(2m-2)`. -/
def symmetrizer (v : K) (T : ℕ → A) : ℕ → A
  | 0 => 1
  | m + 1 => (∑ i ∈ range (m + 2), (v ^ 2) ^ i)⁻¹ • (symmetrizer v T m +
      (v * ∑ i ∈ range (m + 1), (v ^ 2) ^ i) • (symmetrizer v T m * T m * symmetrizer v T m))

/-- The symmetrizer in the opposite algebra. -/
theorem op_symmetrizer (v : K) (T : ℕ → A) (m : ℕ) :
    op (symmetrizer v T m) = symmetrizer v (fun i => op (T i)) m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [symmetrizer, ← ih, op_smul, op_add, op_mul, mul_assoc]

/-- The symmetrizer under an algebra map. -/
theorem map_symmetrizer {B : Type*} [Ring B] [Algebra K B] (φ : A →ₐ[K] B) (v : K) (T : ℕ → A)
    (m : ℕ) : φ (symmetrizer v T m) = symmetrizer v (fun i => φ (T i)) m := by
  induction m with
  | zero => exact map_one φ
  | succ m ih => simp only [symmetrizer, ← ih, map_smul, map_add, map_mul]

/-- The symmetrizer fixes what the generators multiply by `v`. -/
theorem symmetrizer_apply {M : Type*} [AddCommGroup M] [Module K M] (ρ : A →ₐ[K] Module.End K M)
    {v : K} {T : ℕ → A} {m : ℕ} (h0 : ∀ j ≤ m, ∑ i ∈ range (j + 1), (v ^ 2) ^ i ≠ 0) {x : M}
    (hx : ∀ i < m, ρ (T i) x = v • x) : ρ (symmetrizer v T m) x = x := by
  induction m with
  | zero => simp [symmetrizer]
  | succ m ih =>
    have h := ih (fun j hj => h0 j (by omega)) fun i hi => hx i (by omega)
    have hd := h0 (m + 1) le_rfl
    simp only [symmetrizer, map_smul, map_add, map_mul, LinearMap.smul_apply, LinearMap.add_apply,
      Module.End.mul_apply, h, hx m (by omega)]
    rw [inv_smul_eq_iff₀ hd, geom_sum_succ (n := m + 1)]
    module

/-- The symmetrizer commutes with what commutes with the generators. -/
theorem commute_symmetrizer (v : K) {T : ℕ → A} {m : ℕ} {x : A} (hx : ∀ i < m, Commute (T i) x) :
    Commute (symmetrizer v T m) x := by
  induction m with
  | zero => exact Commute.one_left x
  | succ m ih =>
    have h := ih fun i hi => hx i (by omega)
    exact (h.add_left (((h.mul_left (hx m (by omega))).mul_left h).smul_left _)).smul_left _

section Relations

variable {v : Kˣ} {T : ℕ → A} {n : ℕ}
  (hq : ∀ i < n, T i * T i = ((v : K) - ((v⁻¹ : Kˣ) : K)) • T i + 1)
  (hb : ∀ i, i + 1 < n → T i * T (i + 1) * T i = T (i + 1) * T i * T (i + 1))
  (hf : ∀ i j, i + 1 < j → j < n → Commute (T i) (T j))
include hq hb hf

/-- **The symmetrizer is idempotent, and each generator multiplies it by `v`.** -/
theorem symmetrizer_spec {m : ℕ} (hm : m ≤ n)
    (h0 : ∀ j ≤ m, ∑ i ∈ range (j + 1), ((v : K) ^ 2) ^ i ≠ 0) :
    symmetrizer (v : K) T m * symmetrizer (v : K) T m = symmetrizer (v : K) T m ∧
      ∀ i < m, T i * symmetrizer (v : K) T m = (v : K) • symmetrizer (v : K) T m ∧
        symmetrizer (v : K) T m * T i = (v : K) • symmetrizer (v : K) T m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  rcases m with - | m
  · simp [symmetrizer]
  obtain ⟨hee, hT⟩ := ih m (by omega) (by omega) fun j hj => h0 j (by omega)
  have hc := h0 m (by omega)
  have hd := h0 (m + 1) le_rfl
  -- the products with the new generator
  have key : T m * symmetrizer (v : K) T m * T m * symmetrizer (v : K) T m =
      (∑ i ∈ range (m + 1), ((v : K) ^ 2) ^ i)⁻¹ • symmetrizer (v : K) T m +
        (v : K) • (symmetrizer (v : K) T m * T m * symmetrizer (v : K) T m) -
          (((v⁻¹ : Kˣ) : K) * (∑ i ∈ range (m + 1), ((v : K) ^ 2) ^ i)⁻¹) •
            (T m * symmetrizer (v : K) T m) ∧
      symmetrizer (v : K) T m * T m * symmetrizer (v : K) T m * T m =
      (∑ i ∈ range (m + 1), ((v : K) ^ 2) ^ i)⁻¹ • symmetrizer (v : K) T m +
        (v : K) • (symmetrizer (v : K) T m * T m * symmetrizer (v : K) T m) -
          (((v⁻¹ : Kˣ) : K) * (∑ i ∈ range (m + 1), ((v : K) ^ 2) ^ i)⁻¹) •
            (symmetrizer (v : K) T m * T m) := by
    rcases m with - | k
    · simp only [symmetrizer, mul_one, one_mul, hq 0 (by omega), zero_add, range_one,
        sum_singleton, pow_zero, inv_one, one_smul]
      constructor <;> module
    · obtain ⟨hpp, -⟩ := ih k (by omega) (by omega) fun j hj => h0 j (by omega)
      have hcomm := (commute_symmetrizer (v : K) fun i (hi : i < k) =>
        hf i (k + 1) (by omega) (by omega)).eq
      obtain ⟨b, he⟩ : ∃ b : K, symmetrizer (v : K) T (k + 1) =
          (∑ i ∈ range (k + 2), ((v : K) ^ 2) ^ i)⁻¹ • symmetrizer (v : K) T k +
            b • (symmetrizer (v : K) T k * T k * symmetrizer (v : K) T k) :=
        ⟨_, by rw [symmetrizer, smul_add, smul_smul]⟩
      have hpe : symmetrizer (v : K) T k * symmetrizer (v : K) T (k + 1) =
          symmetrizer (v : K) T (k + 1) := by
        simp only [he, mul_add, mul_smul_comm, ← mul_assoc, hpp]
      have hep : symmetrizer (v : K) T (k + 1) * symmetrizer (v : K) T k =
          symmetrizer (v : K) T (k + 1) := by
        simp only [he, add_mul, smul_mul_assoc, mul_assoc, hpp]
      refine ⟨mul_mul_mul_eq he hcomm hpe (hT k (by omega)).1 (hb k (by omega)).symm
        (hq (k + 1) (by omega)), ?_⟩
      have h := congrArg unop (mul_mul_mul_eq (A := Aᵐᵒᵖ) (v := v) (b := b)
        (a := (∑ i ∈ range (k + 2), ((v : K) ^ 2) ^ i)⁻¹)
        (e := op (symmetrizer (v : K) T (k + 1))) (p := op (symmetrizer (v : K) T k))
        (T := op (T (k + 1))) (U := op (T k))
        (by rw [he]; simp only [op_add, op_smul, op_mul, mul_assoc])
        (by rw [← op_mul, ← op_mul, hcomm]) (by rw [← op_mul, hep])
        (by rw [← op_mul, (hT k (by omega)).2, op_smul])
        (by simp only [← op_mul, ← mul_assoc]; rw [hb k (by omega)])
        (by rw [← op_mul, hq (k + 1) (by omega), op_add, op_smul, op_one]))
      simpa only [unop_mul, unop_op, unop_sub, unop_add, unop_smul, ← mul_assoc] using h
  have hs : symmetrizer (v : K) T (m + 1) = ((v : K) ^ 2 *
      (∑ i ∈ range (m + 1), ((v : K) ^ 2) ^ i) + 1)⁻¹ • (symmetrizer (v : K) T m +
        ((v : K) * ∑ i ∈ range (m + 1), ((v : K) ^ 2) ^ i) •
          (symmetrizer (v : K) T m * T m * symmetrizer (v : K) T m)) := by
    rw [← geom_sum_succ]
    rfl
  rw [geom_sum_succ] at hd
  generalize symmetrizer (v : K) T m = e at hee hT key hs
  generalize symmetrizer (v : K) T (m + 1) = e' at hs ⊢
  generalize (∑ i ∈ range (m + 1), ((v : K) ^ 2) ^ i) = c at hc hd key hs
  have hl : ∀ i < m + 1, T i * e' = (v : K) • e' ∧ e' * T i = (v : K) • e' := by
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · obtain ⟨h1, h2⟩ := hT i h
      constructor
      · rw [hs, mul_smul_comm, mul_add, mul_smul_comm, ← mul_assoc, ← mul_assoc, h1]
        simp only [smul_mul_assoc]
        module
      · rw [hs, smul_mul_assoc, add_mul, smul_mul_assoc, mul_assoc _ e, h2]
        simp only [mul_smul_comm]
        module
    · have hv := v.ne_zero
      rw [Units.val_inv_eq_inv_val] at key
      constructor
      · rw [hs, mul_smul_comm, mul_add, mul_smul_comm, ← mul_assoc, ← mul_assoc, key.1]
        match_scalars <;> field_simp
        ring
      · rw [hs, smul_mul_assoc, add_mul, smul_mul_assoc, key.2]
        match_scalars <;> field_simp
        ring
  refine ⟨?_, hl⟩
  have he : e' * e = e' := by
    rw [hs, smul_mul_assoc, add_mul, smul_mul_assoc, mul_assoc _ e, hee]
  calc e' * e' = ((v : K) ^ 2 * c + 1)⁻¹ • (e' * e + ((v : K) * c) • (e' * e * T m * e)) := by
        nth_rw 2 [hs]
        simp only [mul_smul_comm, mul_add, mul_assoc]
    _ = e' := by
        rw [he, (hl m (by omega)).2, smul_mul_assoc, he, inv_smul_eq_iff₀ hd]
        module

end Relations

/-! ### The spherical algebra -/

/-- **The unit of the spherical algebra.** -/
theorem exists_spherical_unit {n : ℕ} {r v : Kˣ}
    (h0 : ∀ j ≤ n, ∑ i ∈ range (j + 1), ((v : K) ^ 2) ^ i ≠ 0) :
    ∃ e ∈ sphericalAlgebra n r v, (∀ x ∈ sphericalAlgebra n r v, e * x = x ∧ x * e = x) ∧
      (∀ H ∈ finiteHeckeCentralizer n r v, H * e ∈ sphericalAlgebra n r v ∧ e * H = H * e) ∧
      (∀ g, tauWord n r v g e = e) ∧
      ∀ f ∈ symmetricLaurent K n, polynomialRep n (r ^ 2) v e f = f := by
  set T : ℕ → ScaledAlgebra n (r ^ 2) 1 v := fun i => (tUnit i : (ScaledAlgebra n (r ^ 2) 1 v)ˣ).val
    with hT
  have hq : ∀ i < n, T i * T i = ((v : K) - ((v⁻¹ : Kˣ) : K)) • T i + 1 := fun i hi => by
    have h := (hecke_inv (tUnit_quadratic (n := n) (q := r ^ 2) (e := 1) (v := v) hi)).1
    rw [mul_sub, ← Algebra.commutes, ← Algebra.smul_def, sub_eq_iff_eq_add, add_comm] at h
    exact h
  obtain ⟨-, he⟩ := symmetrizer_spec hq (fun i hi => congrArg Units.val (rels.braid i hi))
    (fun i j hij hj => Units.ext_iff.1 (rels.far i j hij hj)) le_rfl h0
  have hmem : symmetrizer (v : K) T n ∈ sphericalAlgebra n r v := fun i => he i i.2
  refine ⟨symmetrizer (v : K) T n, hmem, fun x hx => ⟨?_, ?_⟩, fun H hH => ?_, fun g => ?_,
    fun f hf => ?_⟩
  · exact symmetrizer_apply (Algebra.lmul K (ScaledAlgebra n (r ^ 2) 1 v)) h0
      fun i hi => (hx ⟨i, hi⟩).1
  · refine op_injective ?_
    rw [op_mul, op_symmetrizer]
    exact symmetrizer_apply (Algebra.lmul K (ScaledAlgebra n (r ^ 2) 1 v)ᵐᵒᵖ) h0
      fun i hi => congrArg op (hx ⟨i, hi⟩).2
  · have hc : Commute (symmetrizer (v : K) T n) H := commute_symmetrizer _ fun i hi =>
      (mem_finiteHeckeCentralizer.1 hH i hi).symm
    refine ⟨fun i => ⟨?_, by rw [mul_assoc, (he i i.2).2, mul_smul_comm]⟩, hc⟩
    rw [← hc.eq, ← mul_assoc, (he i i.2).1, smul_mul_assoc]
  · refine (map_symmetrizer (tauWord n r v g).toAlgHom (v : K) T n).trans ?_
    exact congrArg (fun T => symmetrizer (v : K) T n) (funext fun i =>
      scalarTauWord_tUnit (c := r) g i)
  · refine symmetrizer_apply (polynomialRep n (r ^ 2) v) h0 fun i hi => ?_
    rw [hT, polynomialRep_tUnit_apply, heckeUnit_of_symmetric (mem_symmetricLaurent.1 hf) hi]

end FurtherTheorems.RefinedTorusKnots

end
