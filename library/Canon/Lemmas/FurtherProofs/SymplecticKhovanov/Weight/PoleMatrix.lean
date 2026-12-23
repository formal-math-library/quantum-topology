/-
Polynomials of two by two matrices near the poles of their second row.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.BlockPolynomial
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Polynomials of matrices near the poles of the second row

The points of a fibre of the slice are the polynomials of matrices with rows `(A, B)` and `(C, E)`
of determinant `p`, with monic `A` and `E` of degree `n` and `B` and `C` of lower degree.  Where the
leading coefficient `1 / f` of `C` tends to infinity they are written as

`(A, B; C, E) = (f, x - q; 0, 1 / f) (A₂, B₂; C₁, E₁) (1, f (x + k); 0, 1)`

with a monic polynomial `C₁` of degree `n - 1` and `A₂`, `E₁` of lower degree.  The coefficients of
the new polynomials and the numbers `f` and `k` are again the coordinates of a point of the slice.
The determinant does not change, and `f = 0` is allowed.

## Main definitions

* `SymplecticKhovanov.poleFunction n z`: the number `f`.
* `SymplecticKhovanov.poleMatrix z`: the polynomials `A₂`, `B₂`, `C₁`, `E₁`.
* `SymplecticKhovanov.poleMap z`: the point of the slice with the entries `A`, `B`, `C`, `E`.

## Main results

* `SymplecticKhovanov.det_poleProduct`: the determinant does not change.
* `SymplecticKhovanov.injOn_poleMap`, `SymplecticKhovanov.exists_poleMap_eq`: every point of the
  slice for which `C` has degree `n - 1` comes from one point with `f ≠ 0`.
-/

open Polynomial FurtherProofs.SeidelSmith

noncomputable section

namespace SymplecticKhovanov

variable {n : ℕ}

section Degree

theorem degree_lt_of_coeff_eq_zero {P : ℂ[X]} {k : ℕ} (h : P.degree < ↑(k + 1))
    (h0 : P.coeff k = 0) : P.degree < k := by
  refine (degree_lt_iff_coeff_zero _ _).2 fun m hm => ?_
  obtain rfl | hm := hm.eq_or_lt
  · exact h0
  · exact coeff_eq_zero_of_degree_lt (h.trans_le (Nat.cast_le.2 hm))

theorem mul_mem_degreeLT {P Q : ℂ[X]} {a b : ℕ} (hP : P.natDegree ≤ a) (hQ : Q ∈ degreeLT ℂ b) :
    P * Q ∈ degreeLT ℂ (b + a) := by
  rw [mem_degreeLT, mul_comm]
  rcases eq_or_ne P 0 with rfl | h
  · rw [mul_zero, degree_zero]
    exact WithBot.bot_lt_coe _
  · rw [degree_mul, degree_eq_natDegree h]
    exact (WithBot.add_lt_add_right (WithBot.coe_ne_bot) (mem_degreeLT.1 hQ)).trans_le
      ((Nat.cast_add b _).ge.trans (Nat.cast_le.2 (Nat.add_le_add_left hP b)))

theorem C_mul_mem_degreeLT {P : ℂ[X]} {k : ℕ} (a : ℂ) (hP : P ∈ degreeLT ℂ k) :
    C a * P ∈ degreeLT ℂ k := by
  rw [← smul_eq_C_mul]
  exact Submodule.smul_mem _ a hP

theorem X_pow_mem_degreeLT (k : ℕ) : (X ^ k : ℂ[X]) ∈ degreeLT ℂ (k + 1) := by
  rw [mem_degreeLT, degree_X_pow]
  exact Nat.cast_lt.2 k.lt_succ_self

theorem sub_mem_degreeLT {P : ℂ[X]} {k : ℕ} (hP : P ∈ degreeLT ℂ (k + 1)) {a : ℂ}
    (h : P.coeff k = a) : P - C a * X ^ k ∈ degreeLT ℂ k := by
  refine mem_degreeLT.2 (degree_lt_of_coeff_eq_zero (mem_degreeLT.1
    (sub_mem hP (C_mul_mem_degreeLT _ (X_pow_mem_degreeLT k)))) ?_)
  rw [coeff_sub, coeff_C_mul, coeff_X_pow_self, h, mul_one, sub_self]

end Degree

section Slice

/-- The trace condition of the slice. -/
theorem coeff_tail_add (hn : n ≠ 0) (z : Slice n) :
    (tail z 0 0).coeff (n - 1) + (tail z 1 1).coeff (n - 1) = 0 := by
  have h := z.2 ⟨0, Nat.pos_of_ne_zero hn⟩ rfl
  rw [← coeff_tail, ← coeff_tail] at h
  exact h

/-- A point of the slice is determined by its polynomial. -/
theorem blockPolynomial_injective : Function.Injective (blockPolynomial (n := n)) := fun y z h => by
  have h1 : tail y = tail z := sub_right_injective h
  refine Subtype.ext (PiLp.ext fun q => ?_)
  obtain ⟨i, a, b⟩ := q
  rw [← coeff_tail, ← coeff_tail, h1]

/-- The polynomials of matrices of the points of the slice. -/
theorem exists_blockPolynomial_eq {R : Matrix (Fin 2) (Fin 2) ℂ[X]}
    (h00 : X ^ n - R 0 0 ∈ degreeLT ℂ n) (h01 : R 0 1 ∈ degreeLT ℂ n) (h10 : R 1 0 ∈ degreeLT ℂ n)
    (h11 : X ^ n - R 1 1 ∈ degreeLT ℂ n)
    (h : (X ^ n - R 0 0).coeff (n - 1) + (X ^ n - R 1 1).coeff (n - 1) = 0) :
    ∃ y : Slice n, blockPolynomial y = R := by
  have hT : ∀ a b, (Matrix.scalar (Fin 2) (X ^ n) - R : Matrix _ _ ℂ[X]) a b ∈ degreeLT ℂ n := by
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩ <;>
      simpa
  obtain ⟨y, hy⟩ := exists_tail_eq (fun a b => mem_degreeLT.1 (hT a b)) (by simpa using h)
  exact ⟨y, by rw [blockPolynomial, hy, sub_sub_cancel]⟩

end Slice

/-- The number `f`: the inverse of the leading coefficient of the lower left entry. -/
def poleFunction (n : ℕ) : Slice n →ₗ[ℂ] ℂ :=
  lcoeff ℂ (n - 1) ∘ₗ Matrix.entryLinearMap ℂ ℂ[X] 1 0 ∘ₗ tail

/-- The number `k`. -/
def poleShift (n : ℕ) : Slice n →ₗ[ℂ] ℂ :=
  lcoeff ℂ (n - 1) ∘ₗ Matrix.entryLinearMap ℂ ℂ[X] 1 1 ∘ₗ tail

/-- The coefficient of `x ^ (n - 2)` in the polynomial `C₁`. -/
def poleSum (n : ℕ) : Slice n →ₗ[ℂ] ℂ :=
  lcoeff ℂ (n - 1) ∘ₗ LinearMap.mulLeft ℂ X ∘ₗ Matrix.entryLinearMap ℂ ℂ[X] 1 0 ∘ₗ tail

theorem poleFunction_apply (z : Slice n) : poleFunction n z = (tail z 1 0).coeff (n - 1) := rfl

theorem poleShift_apply (z : Slice n) : poleShift n z = (tail z 1 1).coeff (n - 1) := rfl

theorem poleSum_apply (z : Slice n) : poleSum n z = (X * tail z 1 0).coeff (n - 1) := rfl

/-- The terms of `A₂`, `B₂`, `C₁` and `E₁` that are not fixed. -/
def poleTail (n : ℕ) : Slice n →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ[X] where
  toFun z := tail z + !![C (poleShift n z) * X ^ (n - 1), C (poleSum n z) * X ^ n;
    -C (poleFunction n z) * X ^ (n - 1), -C (poleShift n z) * X ^ (n - 1)]
  map_add' z w := by
    ext1 a b
    fin_cases a <;> fin_cases b <;> simp <;> ring
  map_smul' c z := by
    ext1 a b
    fin_cases a <;> fin_cases b <;> simp [smul_eq_C_mul] <;> ring

/-- The polynomials `A₂`, `B₂`, `C₁` and `E₁`. -/
def poleMatrix (z : Slice n) : Matrix (Fin 2) (Fin 2) ℂ[X] :=
  poleTail n z + !![0, -X ^ (n + 1); X ^ (n - 1), 0]

/-- The polynomials `A`, `B`, `C` and `E`. -/
def poleProduct (z : Slice n) : Matrix (Fin 2) (Fin 2) ℂ[X] :=
  let A := C (poleFunction n z) * poleMatrix z 0 0 +
    (X - C (poleShift n z + 2 * poleSum n z)) * poleMatrix z 1 0
  !![A, C (poleFunction n z) * ((X + C (poleShift n z)) * A + poleMatrix z 0 1) +
      (X - C (poleShift n z + 2 * poleSum n z)) * poleMatrix z 1 1;
    C (poleFunction n z)⁻¹ * poleMatrix z 1 0,
    (X + C (poleShift n z)) * poleMatrix z 1 0 + C (poleFunction n z)⁻¹ * poleMatrix z 1 1]

/-- **The determinant** does not change. -/
theorem det_poleProduct {z : Slice n} (hz : poleFunction n z ≠ 0) :
    (poleProduct z).det = (poleMatrix z).det := by
  have h : C (poleFunction n z) * C (poleFunction n z)⁻¹ = 1 := by
    rw [← C_mul, mul_inv_cancel₀ hz, C_1]
  rw [poleProduct, Matrix.det_fin_two_of, Matrix.det_fin_two]
  linear_combination (exp := 1) (poleMatrix z 0 0 * poleMatrix z 1 1 -
    poleMatrix z 0 1 * poleMatrix z 1 0 - (X + C (poleShift n z)) * poleMatrix z 1 0 *
      (C (poleFunction n z) * poleMatrix z 0 0 +
        (X - C (poleShift n z + 2 * poleSum n z)) * poleMatrix z 1 0)) * h

/-- The degrees of `A₂`, `C₁` and `E₁`. -/
theorem poleTail_mem (hn : n ≠ 0) (z : Slice n) {a b : Fin 2} (h : (a, b) ≠ (0, 1)) :
    poleTail n z a b ∈ degreeLT ℂ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero hn
  have h1 : (tail z 0 0).coeff m + (tail z 1 1).coeff m = 0 := coeff_tail_add hn z
  have h2 := fun a b c hc => sub_mem_degreeLT (mem_degreeLT.2 (degree_tail_lt z a b)) (a := c) hc
  fin_cases a <;> fin_cases b
  · have h3 := h2 0 0 (-poleShift _ z) (eq_neg_of_add_eq_zero_left h1)
    rwa [C_neg, neg_mul, sub_neg_eq_add] at h3
  · exact absurd rfl h
  · have h3 := h2 1 0 (poleFunction _ z) rfl
    rwa [sub_eq_add_neg, ← neg_mul] at h3
  · have h3 := h2 1 1 (poleShift _ z) rfl
    rwa [sub_eq_add_neg, ← neg_mul] at h3

/-- The polynomial `C₁` is monic. -/
theorem coeff_poleMatrix (hn : n ≠ 0) (z : Slice n) : (poleMatrix z 1 0).coeff (n - 1) = 1 := by
  have h := coeff_eq_zero_of_degree_lt
    (mem_degreeLT.1 (poleTail_mem (a := 1) (b := 0) hn z (by simp)))
  rw [poleMatrix, Matrix.add_apply, coeff_add, h, zero_add]
  exact coeff_X_pow_self _

theorem X_mul_poleTail_sub_mem (hn : n ≠ 0) (z : Slice n) :
    X * poleTail n z 1 0 - C (poleSum n z) * X ^ (n - 1) ∈ degreeLT ℂ (n - 1) := by
  have h := mul_mem_degreeLT natDegree_X_le (poleTail_mem (a := 1) (b := 0) hn z (by simp))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero hn
  refine sub_mem_degreeLT h ?_
  have h1 : poleTail (m + 1) z 1 0 = tail z 1 0 + -C (poleFunction _ z) * X ^ m := rfl
  have h2 : poleSum (m + 1) z = (X * tail z 1 0).coeff m := rfl
  rw [h1, h2, mul_add, mul_left_comm, ← pow_succ', coeff_add, ← C_neg, coeff_C_mul, coeff_X_pow,
    if_neg (by omega), mul_zero, add_zero]
  rfl

/-- All coefficients of the polynomials are possible. -/
theorem exists_poleTail_eq {m : ℕ} (f k : ℂ) {P Q R S : ℂ[X]} (hP : P ∈ degreeLT ℂ m)
    (hQ : Q ∈ degreeLT ℂ (m + 1)) (hR : R ∈ degreeLT ℂ m) (hS : S ∈ degreeLT ℂ m) :
    ∃ z : Slice (m + 1), poleFunction (m + 1) z = f ∧ poleShift (m + 1) z = k ∧
      poleSum (m + 1) z = (X * R).coeff m ∧
      poleTail (m + 1) z = !![P, Q + C ((X * R).coeff m) * X ^ (m + 1); R, S] := by
  have h0 : ∀ {P : ℂ[X]}, P ∈ degreeLT ℂ m → P.coeff m = 0 := fun h =>
    coeff_eq_zero_of_degree_lt (mem_degreeLT.1 h)
  have h1 := fun a => C_mul_mem_degreeLT a (X_pow_mem_degreeLT m)
  have hm : degreeLT ℂ m ≤ degreeLT ℂ (m + 1) := degreeLT_mono m.le_succ
  have hT : ∀ a b, !![P - C k * X ^ m, Q; R + C f * X ^ m, S + C k * X ^ m] a b ∈
      degreeLT ℂ (m + 1) :=
    Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨sub_mem (hm hP) (h1 k), hQ⟩,
      Fin.forall_fin_two.2 ⟨add_mem (hm hR) (h1 f), add_mem (hm hS) (h1 k)⟩⟩
  obtain ⟨z, hz⟩ := exists_tail_eq (fun a b => mem_degreeLT.1 (hT a b)) (by
    change (P - C k * X ^ m).coeff m + (S + C k * X ^ m).coeff m = 0
    simp [h0 hP, h0 hS])
  have hf : poleFunction (m + 1) z = f := by
    rw [poleFunction_apply, hz]
    change (R + C f * X ^ m).coeff m = f
    simp [h0 hR]
  have hk : poleShift (m + 1) z = k := by
    rw [poleShift_apply, hz]
    change (S + C k * X ^ m).coeff m = k
    simp [h0 hS]
  have hc : poleSum (m + 1) z = (X * R).coeff m := by
    rw [poleSum_apply, hz]
    change (X * (R + C f * X ^ m)).coeff m = _
    rw [mul_add, mul_left_comm, ← pow_succ', coeff_add, coeff_C_mul, coeff_X_pow,
      if_neg m.lt_succ_self.ne, mul_zero, add_zero]
  refine ⟨z, hf, hk, hc, ?_⟩
  have h2 : poleTail (m + 1) z = tail z + !![C (poleShift _ z) * X ^ m,
    C (poleSum _ z) * X ^ (m + 1); -C (poleFunction _ z) * X ^ m,
    -C (poleShift _ z) * X ^ m] := rfl
  rw [h2, hz, hf, hk, hc]
  ext1 a b
  fin_cases a <;> fin_cases b <;> simp

theorem exists_blockPolynomial_eq_poleProduct (hn : n ≠ 0) (z : Slice n) :
    ∃ y : Slice n, blockPolynomial y = poleProduct z := by
  have h1 := mem_degreeLT.2 (degree_tail_lt z 0 1)
  have hA := poleTail_mem (a := 0) (b := 0) hn z (by simp)
  have hC := poleTail_mem (a := 1) (b := 0) hn z (by simp)
  have hE := poleTail_mem (a := 1) (b := 1) hn z (by simp)
  have hS := X_mul_poleTail_sub_mem hn z
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero hn
  have hm : degreeLT ℂ m ≤ degreeLT ℂ (m + 1) := degreeLT_mono m.le_succ
  set f := poleFunction (m + 1) z
  set k := poleShift (m + 1) z
  set c := poleSum (m + 1) z
  have hC' : poleMatrix z 1 0 = poleTail (m + 1) z 1 0 + X ^ m := rfl
  have hB' : poleMatrix z 0 1 = tail z 0 1 + C c * X ^ (m + 1) + -X ^ (m + 2) := rfl
  have hA' : poleMatrix z 0 0 = poleTail (m + 1) z 0 0 := add_zero _
  have hE' : poleMatrix z 1 1 = poleTail (m + 1) z 1 1 := add_zero _
  change _ ∈ degreeLT ℂ m at hA hC hE
  change X * poleTail (m + 1) z 1 0 - C c * X ^ m ∈ degreeLT ℂ m at hS
  set S := X * poleTail (m + 1) z 1 0 - C c * X ^ m with hS'
  have h00 : X ^ (m + 1) - poleProduct z 0 0 - C (k + c) * X ^ m ∈ degreeLT ℂ m := by
    have h : X ^ (m + 1) - poleProduct z 0 0 - C (k + c) * X ^ m =
        -(C f * poleTail (m + 1) z 0 0) - S + C (k + 2 * c) * poleTail (m + 1) z 1 0 := by
      change X ^ (m + 1) - (C f * poleMatrix z 0 0 + (X - C (k + 2 * c)) * poleMatrix z 1 0) - _ = _
      rw [hA', hC', hS', C_add, C_add, C_mul, C_ofNat]
      ring
    exact h ▸ add_mem (sub_mem (neg_mem (C_mul_mem_degreeLT _ hA)) hS) (C_mul_mem_degreeLT _ hC)
  have h11 : X ^ (m + 1) - poleProduct z 1 1 + C (k + c) * X ^ m ∈ degreeLT ℂ m := by
    have h : X ^ (m + 1) - poleProduct z 1 1 + C (k + c) * X ^ m =
        -(C f⁻¹ * poleTail (m + 1) z 1 1) - S - C k * poleTail (m + 1) z 1 0 := by
      change X ^ (m + 1) - ((X + C k) * poleMatrix z 1 0 + C f⁻¹ * poleMatrix z 1 1) + _ = _
      rw [hE', hC', hS', C_add]
      ring
    exact h ▸ sub_mem (sub_mem (neg_mem (C_mul_mem_degreeLT _ hE)) hS) (C_mul_mem_degreeLT _ hC)
  have h10 : poleProduct z 1 0 = C f⁻¹ * (poleTail (m + 1) z 1 0 + X ^ m) := rfl
  have h01 : poleProduct z 0 1 = C f * ((X + C k) * (C f * poleTail (m + 1) z 0 0) +
      (X + C (-2 * c)) * S - C (k * (k + 2 * c)) * poleTail (m + 1) z 1 0 -
        C (2 * c ^ 2 + k * (k + 2 * c)) * X ^ m + tail z 0 1) +
      (X + C (-(k + 2 * c))) * poleTail (m + 1) z 1 1 := by
    change C f * ((X + C k) * (C f * poleMatrix z 0 0 + (X - C (k + 2 * c)) * poleMatrix z 1 0) +
      poleMatrix z 0 1) + (X - C (k + 2 * c)) * poleMatrix z 1 1 = _
    rw [hA', hE', hB', hC', hS']
    simp only [C_add, C_mul, C_neg, C_ofNat, C_pow]
    ring
  have hX := fun a => C_mul_mem_degreeLT a (X_pow_mem_degreeLT m)
  have hl : ∀ {P : ℂ[X]} (a : ℂ), P ∈ degreeLT ℂ m → (X + C a) * P ∈ degreeLT ℂ (m + 1) :=
    fun a h => mul_mem_degreeLT (natDegree_X_add_C a).le h
  refine exists_blockPolynomial_eq ?_ ?_ ?_ ?_ ?_
  · exact (Submodule.sub_mem_iff_left _ (hX (k + c))).1 (hm h00)
  · exact h01 ▸ add_mem (C_mul_mem_degreeLT _ (add_mem (sub_mem (sub_mem (add_mem
      (hl _ (C_mul_mem_degreeLT _ hA)) (hl _ hS)) (C_mul_mem_degreeLT _ (hm hC))) (hX _)) h1))
        (hl _ hE)
  · exact h10 ▸ C_mul_mem_degreeLT _ (add_mem (hm hC) (X_pow_mem_degreeLT m))
  · exact (Submodule.add_mem_iff_left _ (hX (k + c))).1 (hm h11)
  · have h2 := coeff_eq_zero_of_degree_lt (mem_degreeLT.1 (add_mem h00 h11))
    rw [← coeff_add, ← h2]
    congr 1
    ring

/-- The point of the slice with the entries `A`, `B`, `C` and `E`. -/
def poleMap (z : Slice n) : Slice n := Function.invFun blockPolynomial (poleProduct z)

theorem blockPolynomial_poleMap (hn : n ≠ 0) (z : Slice n) :
    blockPolynomial (poleMap z) = poleProduct z :=
  Function.invFun_eq (exists_blockPolynomial_eq_poleProduct hn z)

/-- The leading coefficient of the lower left entry. -/
theorem coeff_blockPolynomial_poleMap (hn : n ≠ 0) (z : Slice n) :
    (blockPolynomial (poleMap z) 1 0).coeff (n - 1) = (poleFunction n z)⁻¹ := by
  rw [blockPolynomial_poleMap hn]
  change (C (poleFunction n z)⁻¹ * poleMatrix z 1 0).coeff (n - 1) = _
  rw [coeff_C_mul, coeff_poleMatrix hn, mul_one]

/-- The entries `A`, `B`, `C` and `E` determine the point. -/
theorem injOn_poleMap (hn : n ≠ 0) : Set.InjOn poleMap {z : Slice n | poleFunction n z ≠ 0} := by
  intro z hz w hw h
  have hf : poleFunction n z = poleFunction n w := by
    rw [← inv_inj, ← coeff_blockPolynomial_poleMap hn, h, coeff_blockPolynomial_poleMap hn]
  have h1 : poleProduct z = poleProduct w := by
    rw [← blockPolynomial_poleMap hn, h, blockPolynomial_poleMap hn]
  have hf' : C (poleFunction n w) ≠ 0 := C_ne_zero.2 hw
  have hi : C (poleFunction n w)⁻¹ ≠ 0 := C_ne_zero.2 (inv_ne_zero hw)
  have h10 : C (poleFunction n z)⁻¹ * poleMatrix z 1 0 =
    C (poleFunction n w)⁻¹ * poleMatrix w 1 0 := congrFun (congrFun h1 1) 0
  rw [hf] at h10
  replace h10 := mul_left_cancel₀ hi h10
  have hC : tail z 1 0 = tail w 1 0 := by
    have h3 : tail z 1 0 + -C (poleFunction n z) * X ^ (n - 1) =
      tail w 1 0 + -C (poleFunction n w) * X ^ (n - 1) := add_right_cancel h10
    rw [hf] at h3
    exact add_right_cancel h3
  have hc : poleSum n z = poleSum n w := by rw [poleSum_apply, hC, poleSum_apply]
  have h11 : (X + C (poleShift n z)) * poleMatrix z 1 0 +
      C (poleFunction n z)⁻¹ * (poleTail n z 1 1 + 0) =
    (X + C (poleShift n w)) * poleMatrix w 1 0 +
      C (poleFunction n w)⁻¹ * (poleTail n w 1 1 + 0) := congrFun (congrFun h1 1) 1
  have h0 : ∀ z, (poleTail n z 1 1).coeff (n - 1) = 0 := fun z => coeff_eq_zero_of_degree_lt
    (mem_degreeLT.1 (poleTail_mem (a := 1) (b := 1) hn z (by simp)))
  have hk : poleShift n z = poleShift n w := by
    have h2 := congrArg (fun P => P.coeff (n - 1)) h11
    simp only [add_mul, coeff_add, coeff_C_mul, h10, coeff_poleMatrix hn, h0, add_zero, mul_zero,
      mul_one] at h2
    exact add_left_cancel h2
  rw [hf, hk, h10] at h11
  replace h11 : poleMatrix z 1 1 = poleMatrix w 1 1 := mul_left_cancel₀ hi (add_left_cancel h11)
  have h00 : C (poleFunction n z) * poleMatrix z 0 0 +
      (X - C (poleShift n z + 2 * poleSum n z)) * poleMatrix z 1 0 =
    C (poleFunction n w) * poleMatrix w 0 0 +
      (X - C (poleShift n w + 2 * poleSum n w)) * poleMatrix w 1 0 := congrFun (congrFun h1 0) 0
  have h01 : C (poleFunction n z) * ((X + C (poleShift n z)) * poleProduct z 0 0 +
      poleMatrix z 0 1) + (X - C (poleShift n z + 2 * poleSum n z)) * poleMatrix z 1 1 =
    C (poleFunction n w) * ((X + C (poleShift n w)) * poleProduct w 0 0 +
      poleMatrix w 0 1) + (X - C (poleShift n w + 2 * poleSum n w)) * poleMatrix w 1 1 :=
    congrFun (congrFun h1 0) 1
  rw [hf, hk, hc, h10] at h00
  rw [hf, hk, hc, h1, h11] at h01
  have h2 : poleMatrix z = poleMatrix w := Matrix.ext (Fin.forall_fin_two.2
    ⟨Fin.forall_fin_two.2 ⟨mul_left_cancel₀ hf' (add_right_cancel h00),
      add_left_cancel (mul_left_cancel₀ hf' (add_right_cancel h01))⟩,
    Fin.forall_fin_two.2 ⟨h10, h11⟩⟩)
  have h3 : tail z + !![C (poleShift n z) * X ^ (n - 1), C (poleSum n z) * X ^ n;
      -C (poleFunction n z) * X ^ (n - 1), -C (poleShift n z) * X ^ (n - 1)] =
    tail w + !![C (poleShift n w) * X ^ (n - 1), C (poleSum n w) * X ^ n;
      -C (poleFunction n w) * X ^ (n - 1), -C (poleShift n w) * X ^ (n - 1)] := add_right_cancel h2
  rw [hf, hk, hc] at h3
  exact blockPolynomial_injective (sub_right_inj.2 (add_right_cancel h3))

/-- The points of the slice whose lower left entry has degree `n - 1` are values of the map. -/
theorem exists_poleMap_eq (hn : n ≠ 0) {y : Slice n}
    (hy : (blockPolynomial y 1 0).coeff (n - 1) ≠ 0) :
    ∃ z : Slice n, poleFunction n z ≠ 0 ∧ poleMap z = y := by
  have ht := fun a b => mem_degreeLT.2 (degree_tail_lt y a b)
  have htr := coeff_tail_add hn y
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero hn
  change _ + (tail y 1 1).coeff m = 0 at htr
  have h00 : blockPolynomial y 0 0 = X ^ (m + 1) - tail y 0 0 := rfl
  have h11 : blockPolynomial y 1 1 = X ^ (m + 1) - tail y 1 1 := rfl
  have h10 : blockPolynomial y 1 0 ∈ degreeLT ℂ (m + 1) := by
    have h : blockPolynomial y 1 0 = 0 - tail y 1 0 := rfl
    rw [h, zero_sub]
    exact neg_mem (ht 1 0)
  have h01 : blockPolynomial y 0 1 ∈ degreeLT ℂ (m + 1) := by
    have h : blockPolynomial y 0 1 = 0 - tail y 0 1 := rfl
    rw [h, zero_sub]
    exact neg_mem (ht 0 1)
  set g := (blockPolynomial y 1 0).coeff m
  change g ≠ 0 at hy
  have hg : C g * C g⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ hy, C_1]
  set R := C g⁻¹ * blockPolynomial y 1 0 - X ^ m with hR
  have hR' : R ∈ degreeLT ℂ m := by
    have h := sub_mem_degreeLT (C_mul_mem_degreeLT g⁻¹ h10) (a := 1)
      (by rw [coeff_C_mul, inv_mul_cancel₀ hy])
    rwa [C_1, one_mul] at h
  set c := (X * R).coeff m
  have hS : X * R - C c * X ^ m ∈ degreeLT ℂ m :=
    sub_mem_degreeLT (mul_mem_degreeLT natDegree_X_le hR') rfl
  set a := (tail y 0 0).coeff m
  have h11' := sub_mem_degreeLT (ht 1 1) (a := -a) (eq_neg_of_add_eq_zero_right htr)
  have h00' := sub_mem_degreeLT (ht 0 0) (a := a) rfl
  set S := C g⁻¹ * (blockPolynomial y 1 1 - (X + C (a - c)) * (R + X ^ m)) with hS'
  set P := C g * (blockPolynomial y 0 0 - (X - C (a - c + 2 * c)) * (R + X ^ m)) with hP'
  have hS1 : S ∈ degreeLT ℂ m := by
    have h : S = C g⁻¹ * (-(tail y 1 1 - C (-a) * X ^ m) - (X * R - C c * X ^ m) -
        C (a - c) * R) := by
      rw [hS', h11]
      simp only [C_sub, C_neg]
      ring
    rw [h]
    exact C_mul_mem_degreeLT _ (sub_mem (sub_mem (neg_mem h11') hS) (C_mul_mem_degreeLT _ hR'))
  have hP1 : P ∈ degreeLT ℂ m := by
    have h : P = C g * (-(tail y 0 0 - C a * X ^ m) - (X * R - C c * X ^ m) + C (a + c) * R) := by
      rw [hP', h00]
      simp only [C_sub, C_add, C_mul, C_ofNat]
      ring
    rw [h]
    exact C_mul_mem_degreeLT _ (add_mem (sub_mem (neg_mem h00') hS) (C_mul_mem_degreeLT _ hR'))
  set Q := C g * (blockPolynomial y 0 1 - (X + C (-(a + c))) * S) +
    X * (tail y 0 0 - C a * X ^ m) + C (a - c) * tail y 0 0 with hQ
  have hQ1 : Q ∈ degreeLT ℂ (m + 1) := add_mem (add_mem (C_mul_mem_degreeLT _
    (sub_mem h01 (mul_mem_degreeLT (natDegree_X_add_C _).le hS1)))
      (mul_mem_degreeLT natDegree_X_le h00')) (C_mul_mem_degreeLT _ (ht 0 0))
  obtain ⟨z, hf, hk, hc, hz⟩ := exists_poleTail_eq g⁻¹ (a - c) hP1 hQ1 hR' hS1
  refine ⟨z, hf ▸ inv_ne_zero hy, blockPolynomial_injective ?_⟩
  have hA : C g⁻¹ * P + (X - C (a - c + 2 * c)) * (R + X ^ m) = blockPolynomial y 0 0 := by
    rw [hP']
    linear_combination (exp := 1)
      (blockPolynomial y 0 0 - (X - C (a - c + 2 * c)) * (R + X ^ m)) * hg
  have hC : C g * (R + X ^ m) = blockPolynomial y 1 0 := by
    rw [hR]
    linear_combination (exp := 1) blockPolynomial y 1 0 * hg
  have hE : (X + C (a - c)) * (R + X ^ m) + C g * S = blockPolynomial y 1 1 := by
    rw [hS']
    linear_combination (exp := 1) (blockPolynomial y 1 1 - (X + C (a - c)) * (R + X ^ m)) * hg
  have hB : C g⁻¹ * ((X + C (a - c)) * blockPolynomial y 0 0 +
      (Q + C c * X ^ (m + 1) + -X ^ (m + 2))) + (X - C (a - c + 2 * c)) * S =
        blockPolynomial y 0 1 := by
    rw [hQ, h00]
    simp only [C_sub, C_add, C_mul, C_ofNat, C_neg]
    linear_combination (exp := 1) (blockPolynomial y 0 1 - (X - (C a + C c)) * S) * hg
  have h : poleProduct z = !![C g⁻¹ * P + (X - C (a - c + 2 * c)) * (R + X ^ m),
      C g⁻¹ * ((X + C (a - c)) * (C g⁻¹ * P + (X - C (a - c + 2 * c)) * (R + X ^ m)) +
        (Q + C c * X ^ (m + 1) + -X ^ (m + 2))) + (X - C (a - c + 2 * c)) * S;
      C g * (R + X ^ m), (X + C (a - c)) * (R + X ^ m) + C g * S] := by
    have h1 : poleMatrix z = !![P, Q + C c * X ^ (m + 1) + -X ^ (m + 2); R + X ^ m, S] := by
      change poleTail (m + 1) z = !![P, Q + C c * X ^ (m + 1); R, S] at hz
      rw [poleMatrix, hz]
      ext1 a b
      fin_cases a <;> fin_cases b <;> simp
    rw [poleProduct, hf, hk, hc, h1, inv_inv]
    rfl
  rw [blockPolynomial_poleMap hn, h, hA, hB, hC, hE]
  exact (Matrix.eta_fin_two _).symm

end SymplecticKhovanov
