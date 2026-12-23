/-
The points of the target of the strips with poles that have a given first row.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.FirstRow

/-!
# Points with a given first row

The points of a fibre have a first row, and so have the points at the poles, for which it is a
multiple of the second row of their coordinates.  A pair of polynomials without common zeros is the
first row of exactly one point of the fibre.  If there is one common zero, the pair is the first row
of exactly one point at the poles.  In both cases the derivative of the first row determines the
tangent vector.

## Main definitions

* `SymplecticKhovanov.poleRow`: the first row as a function of the coordinates near the poles.

## Main results

* `SymplecticKhovanov.exists_rowCoeff_eq`, `SymplecticKhovanov.eq_of_rowCoeff_eq`,
  `SymplecticKhovanov.eq_zero_of_rowCoeff_eq_zero`: the points of the fibre.
* `SymplecticKhovanov.exists_poleRow_eq`, `SymplecticKhovanov.eq_of_poleRow_eq`,
  `SymplecticKhovanov.eq_zero_of_fderiv_poleRow`: the points at the poles.
-/

open Polynomial FurtherProofs.SeidelSmith
open scoped ContDiff Topology

noncomputable section

namespace SymplecticKhovanov

variable {m : ℕ}

/-- The first row of the point with given coordinates near the poles. -/
def poleRow {n : ℕ} (z : Slice n) : Fin 2 → Fin n → ℂ := rowCoeff (poleMap z)

/-- The polynomials of the first row near the poles. -/
theorem rowPolynomial_poleRow (z : Slice (m + 1)) (b : Fin 2) :
    rowPolynomial (poleRow z) b = poleProduct z 0 b := by
  rw [poleRow, rowPolynomial_rowCoeff, blockPolynomial_poleMap m.succ_ne_zero]

/-- The degrees of the second row of the coordinates. -/
theorem poleMatrix_one_mem (z : Slice (m + 1)) : ∀ b, poleMatrix z 1 b ∈ degreeLT ℂ (m + 1) :=
  have h := fun b hb => degreeLT_mono m.le_succ (poleTail_mem (a := 1) (b := b) m.succ_ne_zero z hb)
  Fin.forall_fin_two.2 ⟨add_mem (h 0 (by simp)) (X_pow_mem_degreeLT m),
    add_mem (h 1 (by simp)) (zero_mem _)⟩

/-- The resultant is the function `f` times the slope. -/
theorem poleFunction_mul_rowSlope {p : ℂ[X]} {z : Slice (m + 1)} (hz : z ∈ poleSet (m + 1) p) :
    poleFunction (m + 1) z * rowSlope p (poleRow z) = coeffResultant (poleRow z) := by
  obtain rfl : (poleMatrix z).det = p := hz
  have hC := poleTail_mem (a := 1) (b := 0) m.succ_ne_zero z (by simp)
  have hE := poleTail_mem (a := 1) (b := 1) m.succ_ne_zero z (by simp)
  have hC' : poleMatrix z 1 0 = poleTail (m + 1) z 1 0 + X ^ m := rfl
  have hE' : poleMatrix z 1 1 = poleTail (m + 1) z 1 1 := add_zero _
  have h := mul_rowSlope (w := poleRow z) (p := (poleMatrix z).det) (f := poleFunction (m + 1) z)
    (P := poleMatrix z 1 0) (Q := C (poleFunction (m + 1) z) *
      ((X + C (poleShift (m + 1) z)) * poleMatrix z 1 0) + poleMatrix z 1 1)
      (poleMatrix_one_mem z 0) ?_ ?_
  · rwa [show (poleMatrix z 1 0).coeff m = 1 from coeff_poleMatrix m.succ_ne_zero z, mul_one] at h
  · have h1 : C (poleFunction (m + 1) z) * ((X + C (poleShift (m + 1) z)) * poleMatrix z 1 0) +
        poleMatrix z 1 1 - C (poleFunction (m + 1) z) * X ^ (m + 1) = C (poleFunction (m + 1) z) *
          ((X + C (poleShift (m + 1) z)) * poleTail (m + 1) z 1 0 +
            C (poleShift (m + 1) z) * X ^ m) + poleTail (m + 1) z 1 1 := by
      rw [hC', hE']
      ring
    rw [h1]
    exact add_mem (C_mul_mem_degreeLT _ (add_mem (mul_mem_degreeLT (natDegree_X_add_C _).le hC)
      (C_mul_mem_degreeLT _ (X_pow_mem_degreeLT m)))) (degreeLT_mono m.le_succ hE)
  · rw [rowPolynomial_poleRow, rowPolynomial_poleRow, Matrix.det_fin_two, poleProduct]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-- The first row at the poles. -/
theorem rowPolynomial_poleRow_of_eq_zero {z : Slice (m + 1)} (hz : poleFunction (m + 1) z = 0) :
    ∀ b, rowPolynomial (poleRow z) b =
      (X - C (poleShift (m + 1) z + 2 * poleSum (m + 1) z)) * poleMatrix z 1 b := by
  simp only [rowPolynomial_poleRow, poleProduct, hz, C_0, zero_mul, zero_add]
  exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩

/-- The linear equations for the coordinates at the poles with a given first row have one solution
only. -/
theorem eq_zero_of_poleTail_eq {w : Fin 2 → Fin (m + 1) → ℂ} (hw : HasSimpleZero w)
    {v : Slice (m + 1)} (hf : poleFunction (m + 1) v = 0)
    (h1 : rowPolynomial w 1 * poleTail (m + 1) v 1 0 =
      rowPolynomial w 0 * poleTail (m + 1) v 1 1)
    (h2 : poleTail (m + 1) v 1 = 0 → poleShift (m + 1) v + 2 * poleSum (m + 1) v = 0 ∧
      rowPolynomial w 1 * poleTail (m + 1) v 0 0 = rowPolynomial w 0 * poleTail (m + 1) v 0 1) :
    v = 0 := by
  have hT := fun a b h => poleTail_mem (a := a) (b := b) m.succ_ne_zero v h
  have t10 : poleTail (m + 1) v 1 0 = tail v 1 0 + -C (poleFunction (m + 1) v) * X ^ m := rfl
  have t11 : poleTail (m + 1) v 1 1 = tail v 1 1 + -C (poleShift (m + 1) v) * X ^ m := rfl
  have t00 : poleTail (m + 1) v 0 0 = tail v 0 0 + C (poleShift (m + 1) v) * X ^ m := rfl
  have t01 : poleTail (m + 1) v 0 1 = tail v 0 1 + C (poleSum (m + 1) v) * X ^ (m + 1) := rfl
  obtain ⟨hC, hE⟩ := hw _ (hT 1 0 (by simp)) _ (degreeLT_mono m.le_succ (hT 1 1 (by simp))) h1
  obtain ⟨h3, h4⟩ := h2 (funext (Fin.forall_fin_two.2 ⟨hC, hE⟩))
  rw [t10, hf, C_0, neg_zero, zero_mul, add_zero] at hC
  have hs : poleSum (m + 1) v = 0 := by rw [poleSum_apply, hC, mul_zero, coeff_zero]
  rw [hs, mul_zero, add_zero] at h3
  rw [hs, C_0, zero_mul, add_zero] at t01
  obtain ⟨hA, hB⟩ := hw _ (hT 0 0 (by simp)) _
    (t01 ▸ mem_degreeLT.2 (degree_tail_lt v 0 1)) h4
  rw [t11, h3, C_0, neg_zero, zero_mul, add_zero] at hE
  rw [t00, h3, C_0, zero_mul, add_zero] at hA
  rw [t01] at hB
  have h5 : tail v = 0 := Matrix.ext (Fin.forall_fin_two.2
    ⟨Fin.forall_fin_two.2 ⟨hA, hB⟩, Fin.forall_fin_two.2 ⟨hC, hE⟩⟩)
  exact blockPolynomial_injective (by rw [blockPolynomial, blockPolynomial, h5, map_zero])

/-- The first row determines the coordinates at the poles. -/
theorem eq_of_poleRow_eq {z z' : Slice (m + 1)} (hw : HasSimpleZero (poleRow z))
    (hz : poleFunction (m + 1) z = 0) (hz' : poleFunction (m + 1) z' = 0)
    (hd : (poleMatrix z).det = (poleMatrix z').det) (h : poleRow z = poleRow z') : z = z' := by
  have h1 := rowPolynomial_poleRow_of_eq_zero hz
  have h1' := rowPolynomial_poleRow_of_eq_zero hz'
  rw [← h] at h1'
  have hT : ∀ a b, poleTail (m + 1) (z - z') a b = poleMatrix z a b - poleMatrix z' a b :=
    fun a b => by
      rw [map_sub, poleMatrix, poleMatrix, Matrix.add_apply, Matrix.add_apply,
        add_sub_add_right_eq_sub, Matrix.sub_apply]
  refine sub_eq_zero.1 (eq_zero_of_poleTail_eq hw (by rw [map_sub, hz, hz', sub_zero]) ?_ ?_)
  · rw [hT, hT, mul_sub, mul_sub]
    nth_rw 1 [h1 0, h1 1]
    nth_rw 1 [h1' 0, h1' 1]
    ring
  · intro hv
    have hM : ∀ b, poleMatrix z' 1 b = poleMatrix z 1 b := fun b =>
      (sub_eq_zero.1 ((hT 1 b).symm.trans (congrFun hv b))).symm
    constructor
    · have h2 := (h1 0).symm.trans (h1' 0)
      rw [hM] at h2
      have h3 := C_injective (sub_right_injective (mul_right_cancel₀ (fun h0 => by
        have h4 := coeff_poleMatrix m.succ_ne_zero z
        rw [h0, coeff_zero] at h4
        exact zero_ne_one h4) h2))
      rw [map_sub, map_sub]
      linear_combination h3
    · rw [hT, hT, h1 0, h1 1]
      rw [Matrix.det_fin_two, Matrix.det_fin_two, hM, hM] at hd
      linear_combination (exp := 1)
        (X - C (poleShift (m + 1) z + 2 * poleSum (m + 1) z)) * hd

/-- The first row is a holomorphic function of the coordinates near the poles. -/
theorem contDiff_poleRow {n : ℕ} : ContDiff ℂ ω (poleRow : Slice n → Fin 2 → Fin n → ℂ) := by
  obtain _ | m := n
  · exact contDiff_of_subsingleton
  refine contDiff_pi.2 fun b => contDiff_pi.2 fun k => contDiff_iff_contDiffAt.2 fun z => ?_
  simp only [apply_eq_coeff (poleRow _), rowPolynomial_poleRow]
  have hL : ∀ L : Slice (m + 1) →ₗ[ℂ] ℂ, IsHolomorphicAt (fun z => C (L z)) z := fun L =>
    .C (LinearMap.toContinuousLinearMap L).contDiff.contDiffAt
  have hf := hL (poleFunction (m + 1))
  have hk := hL (poleShift (m + 1))
  have hq := hL (poleShift (m + 1) + (2 : ℂ) • poleSum (m + 1))
  have hP := isHolomorphicAt_poleMatrix z
  have hX := IsHolomorphicAt.const (v := z) X
  have hA := (hf.mul (hP 0 0)).add ((hX.sub hq).mul (hP 1 0))
  have h : ∀ b, IsHolomorphicAt (fun z => poleProduct z 0 b) z := Fin.forall_fin_two.2 ⟨hA,
    (hf.mul (((hX.add hk).mul hA).add (hP 0 1))).add ((hX.sub hq).mul (hP 1 1))⟩
  exact (IsHolomorphicAt.const _).sub (h b) k

/-- The derivative of the first row determines the derivative of the coordinates at the poles. -/
theorem eq_zero_of_fderiv_poleRow {z v : Slice (m + 1)} (hw : HasSimpleZero (poleRow z))
    (hz : poleFunction (m + 1) z = 0) (hv : poleFunction (m + 1) v = 0)
    (hd : mixedDet (poleMatrix z) (poleTail (m + 1) v) = 0) (h : fderiv ℂ poleRow z v = 0) :
    v = 0 := by
  have h1 := rowPolynomial_poleRow_of_eq_zero hz
  have hT : ∀ b, poleTail (m + 1) v 1 b ∈ degreeLT ℂ m := Fin.forall_fin_two.2
    ⟨poleTail_mem m.succ_ne_zero v (by simp), poleTail_mem m.succ_ne_zero v (by simp)⟩
  set s := poleShift (m + 1) z + 2 * poleSum (m + 1) z with hs
  set s' := poleShift (m + 1) v + 2 * poleSum (m + 1) v with hs'
  have h2 : ∀ b, (X - C s) * poleTail (m + 1) v 1 b = C s' * poleMatrix z 1 b := fun b => by
    refine sub_eq_zero.1 (ext fun k => ?_)
    by_cases hk : k < m + 1
    · have h3 := hasDerivAt_pi.1 (hasDerivAt_pi.1 ((contDiff_poleRow.differentiable (by simp)
        z).hasFDerivAt.hasLineDerivAt v) b) ⟨k, hk⟩
      rw [h] at h3
      have hφ : ∀ (φ : Slice (m + 1) →ₗ[ℂ] ℂ) (t : ℂ), φ (z + t • v) = φ z + t * φ v :=
        fun φ t => by rw [map_add, map_smul, smul_eq_mul]
      have h4 : ∀ t : ℂ, rowPolynomial (poleRow (z + t • v)) b = rowPolynomial (poleRow z) b +
          C t * ((X - C s) * poleTail (m + 1) v 1 b - C s' * poleMatrix z 1 b) -
            C (t ^ 2) * (C s' * poleTail (m + 1) v 1 b) := fun t => by
        rw [h1, rowPolynomial_poleRow_of_eq_zero (by rw [hφ, hz, hv, mul_zero, add_zero]),
          poleMatrix_add_smul, hφ, hφ, hs, hs']
        simp only [C_add, C_mul, C_ofNat, C_pow]
        ring
      have h5 : ∀ t : ℂ, poleRow (z + t • v) b ⟨k, hk⟩ = poleRow z b ⟨k, hk⟩ -
          t * ((X - C s) * poleTail (m + 1) v 1 b - C s' * poleMatrix z 1 b).coeff k +
            t ^ 2 * (C s' * poleTail (m + 1) v 1 b).coeff k := fun t => by
        rw [apply_eq_coeff (poleRow (z + t • v)), apply_eq_coeff (poleRow z), h4, coeff_sub,
          coeff_sub, coeff_sub, coeff_add, coeff_C_mul, coeff_C_mul]
        ring
      generalize ((X - C s) * poleTail (m + 1) v 1 b - C s' * poleMatrix z 1 b).coeff k = a at *
      have h6 := (((hasDerivAt_id (0 : ℂ)).mul_const a).const_sub (poleRow z b ⟨k, hk⟩)).add
        (((hasDerivAt_id (0 : ℂ)).pow 2).mul_const ((C s' * poleTail (m + 1) v 1 b).coeff k))
      have h7 := h3.unique (h6.congr_of_eventuallyEq (Filter.Eventually.of_forall h5))
      simpa using h7
    · exact coeff_eq_zero_of_degree_lt ((mem_degreeLT.1 (sub_mem (mul_mem_degreeLT
        (natDegree_X_sub_C_le s) (hT b)) (C_mul_mem_degreeLT s' (poleMatrix_one_mem z b)))).trans_le
          (Nat.cast_le.2 (not_lt.1 hk)))
  refine eq_zero_of_poleTail_eq hw hv ?_ fun h3 => ?_
  · rw [h1, h1]
    linear_combination (exp := 1) poleMatrix z 1 1 * h2 0 - poleMatrix z 1 0 * h2 1
  · have h4 := h2 0
    rw [h3, Pi.zero_apply, mul_zero] at h4
    constructor
    · refine C_eq_zero.1 ((mul_eq_zero.1 h4.symm).resolve_right fun h0 => ?_)
      have h5 := coeff_poleMatrix m.succ_ne_zero z
      rw [h0, coeff_zero] at h5
      exact zero_ne_one h5
    · rw [mixedDet, h3, Pi.zero_apply, Pi.zero_apply] at hd
      rw [h1, h1]
      linear_combination (exp := 1) (X - C s) * hd

/-- If the resultant is not zero, there is a second row. -/
theorem exists_rowCoeff_eq {w : Fin 2 → Fin (m + 1) → ℂ} (hw : coeffResultant w ≠ 0) {p : ℂ[X]}
    (hp : p - X ^ (2 * (m + 1)) ∈ degreeLT ℂ (2 * (m + 1) - 1)) :
    ∃ y : Slice (m + 1), (blockPolynomial y).det = p ∧ rowCoeff y = w := by
  have hT := rowTail_mem 0 w
  have hP : rowPolynomial w 0 = X ^ (m + 1) - rowTail 0 w := rfl
  obtain ⟨S, U, hS, hU, h⟩ : ∃ S U, S ∈ degreeLT ℂ (m + 1) ∧ U ∈ degreeLT ℂ (m + 1) ∧
      rowPolynomial w 0 * (X ^ (m + 1) - U) - rowPolynomial w 1 * S = p := by
    have h1 : p - X ^ (m + 1) * rowPolynomial w 0 ∈ degreeLT ℂ (m + 1 + (m + 1)) := by
      have h2 : p - X ^ (m + 1) * rowPolynomial w 0 =
          p - X ^ (2 * (m + 1)) + X ^ (m + 1) * rowTail 0 w := by
        rw [hP]
        ring
      rw [h2]
      exact add_mem (degreeLT_mono (by omega) hp) (mul_mem_degreeLT (natDegree_X_pow_le _) hT)
    have h2 := congrArg Subtype.val (LinearMap.congr_fun (sylveserMap_comp_adjSylvester _ _
      (natDegree_rowPolynomial_le w 0) (natDegree_rowPolynomial_le w 1)) ⟨_, h1⟩)
    obtain ⟨⟨⟨S, hS⟩, ⟨U, hU⟩⟩, hx⟩ :
      ∃ x, x = adjSylvester (rowPolynomial w 0) (rowPolynomial w 1) ⟨_, h1⟩ := ⟨_, rfl⟩
    have h3 : rowPolynomial w 0 * U + rowPolynomial w 1 * S = C (coeffResultant w) *
        (p - X ^ (m + 1) * rowPolynomial w 0) := by
      rw [LinearMap.comp_apply, ← hx] at h2
      exact h2.trans (smul_eq_C_mul _)
    refine ⟨-(C (coeffResultant w)⁻¹ * S), -(C (coeffResultant w)⁻¹ * U),
      neg_mem (C_mul_mem_degreeLT _ hS), neg_mem (C_mul_mem_degreeLT _ hU), ?_⟩
    have h4 : C (coeffResultant w)⁻¹ * C (coeffResultant w) = 1 := by
      rw [← C_mul, inv_mul_cancel₀ hw, C_1]
    linear_combination (exp := 1) C (coeffResultant w)⁻¹ * h3 +
      (p - X ^ (m + 1) * rowPolynomial w 0) * h4
  obtain ⟨y, hy⟩ := exists_blockPolynomial_eq (n := m + 1) (R := !![rowPolynomial w 0,
    rowPolynomial w 1; S, X ^ (m + 1) - U]) (by
      change X ^ (m + 1) - (X ^ (m + 1) - rowTail 0 w) ∈ _
      rwa [sub_sub_cancel]) (rowPolynomial_one_mem w) hS (by
      change X ^ (m + 1) - (X ^ (m + 1) - U) ∈ _
      rwa [sub_sub_cancel]) (by
      change (X ^ (m + 1) - (X ^ (m + 1) - rowTail 0 w)).coeff m +
        (X ^ (m + 1) - (X ^ (m + 1) - U)).coeff m = 0
      have hd : ∀ {P Q : ℂ[X]}, P ∈ degreeLT ℂ (m + 1) → Q ∈ degreeLT ℂ (m + 1) →
          P * Q ∈ degreeLT ℂ (m + 1 + m) := fun hP hQ =>
        mul_mem_degreeLT (natDegree_le_iff_coeff_eq_zero.2 fun k hk =>
          coeff_eq_zero_of_degree_lt ((mem_degreeLT.1 hP).trans_le (Nat.cast_le.2 hk))) hQ
      have h1 : X ^ (m + 1) * (rowTail 0 w + U) = rowTail 0 w * U - rowPolynomial w 1 * S -
          (p - X ^ (2 * (m + 1))) := by
        rw [← h, hP]
        ring
      have h2 := coeff_eq_zero_of_degree_lt (mem_degreeLT.1 (h1 ▸ sub_mem (sub_mem (hd hT hU)
        (hd (rowPolynomial_one_mem w) hS)) (degreeLT_mono (by omega) hp)))
      rw [add_comm (m + 1) m, coeff_X_pow_mul, coeff_add] at h2
      rwa [sub_sub_cancel, sub_sub_cancel])
  refine ⟨y, by rw [hy, Matrix.det_fin_two_of, h], rowPolynomial_injective (funext fun b => ?_)⟩
  rw [rowPolynomial_rowCoeff, hy]
  revert b
  exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩

/-- If there is one common zero, there are coordinates with a pole. -/
theorem exists_poleRow_eq {w : Fin 2 → Fin (m + 1) → ℂ} (h0 : coeffResultant w = 0)
    (hw : HasSimpleZero w) {p : ℂ[X]}
    (hp : p - X ^ (2 * (m + 1)) ∈ degreeLT ℂ (2 * (m + 1) - 1)) :
    ∃ z ∈ poleSet (m + 1) p, poleFunction (m + 1) z = 0 ∧ poleRow z = w := by
  obtain ⟨t, P, Q, hP, hm, hQ, h1, h2⟩ := exists_rowPolynomial_eq h0
  have hd : P.degree = m := hm ▸ degree_eq_natDegree hP.ne_zero
  have hPQ : IsCoprime P Q := (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ P Q).2 fun a => by
    by_contra! h
    obtain ⟨P', hP'⟩ := dvd_iff_isRoot.2 (by simpa using h.1 : IsRoot P a)
    obtain ⟨Q', hQ'⟩ := dvd_iff_isRoot.2 (by simpa using h.2 : IsRoot Q a)
    rw [hP', degree_mul, degree_X_sub_C] at hd
    rw [hQ', mem_degreeLT, degree_mul, degree_X_sub_C] at hQ
    have h0 : P' ≠ 0 := fun h => hP.ne_zero (by rw [hP', h, mul_zero])
    rw [degree_eq_natDegree h0, ← Nat.cast_one, ← Nat.cast_add, Nat.cast_inj] at hd
    refine h0 (hw P' (mem_degreeLT.2 ?_) Q' (mem_degreeLT.2 ?_) ?_).1
    · rw [degree_eq_natDegree h0, ← hd]
      exact Nat.cast_lt.2 (by omega)
    · exact ((le_add_of_nonneg_left zero_le_one).trans_lt hQ).trans_le (Nat.cast_le.2 m.le_succ)
    · rw [h1, h2, hP', hQ']
      ring
  obtain ⟨u, v, huv⟩ := hPQ
  set A := p * v %ₘ P
  set B := -(p * u + p * v /ₘ P * Q)
  have hA : A ∈ degreeLT ℂ m := mem_degreeLT.2 (hd ▸ degree_modByMonic_lt _ hP)
  have hAB : A * Q - B * P = p := by
    linear_combination (exp := 1) Q * modByMonic_add_div (p * v) P + p * huv
  have hR := sub_X_pow_mem_degreeLT hP hm
  set c := (X * (P - X ^ m)).coeff m with hc'
  have hB : B + X ^ (m + 2) - C c * X ^ (m + 1) ∈ degreeLT ℂ (m + 1) := by
    have h3 : P * (B + X ^ (m + 2) - C c * X ^ (m + 1)) = Q * A - (p - X ^ (2 * (m + 1))) +
        X ^ (m + 1) * (X * (P - X ^ m) - C c * X ^ m) - X ^ (m + 1) * (C c * (P - X ^ m)) := by
      rw [← hAB]
      ring
    have h4 : P * (B + X ^ (m + 2) - C c * X ^ (m + 1)) ∈ degreeLT ℂ (m + (m + 1)) := by
      rw [h3]
      refine sub_mem (add_mem (sub_mem ?_ (degreeLT_mono (by omega) hp)) ?_) ?_
      · exact degreeLT_mono (by omega) (mul_mem_degreeLT
          (natDegree_le_of_degree_le (mem_degreeLT.1 hQ).le) hA)
      · exact mul_mem_degreeLT (natDegree_X_pow_le _)
          (sub_mem_degreeLT (mul_mem_degreeLT natDegree_X_le hR) rfl)
      · exact mul_mem_degreeLT (natDegree_X_pow_le _) (C_mul_mem_degreeLT c hR)
    rw [mem_degreeLT, degree_mul, hd, Nat.cast_add] at h4
    exact mem_degreeLT.2 ((WithBot.add_lt_add_iff_left (WithBot.coe_ne_bot)).1 h4)
  obtain ⟨z, hz, hk, hc, hz'⟩ := exists_poleTail_eq 0 (t - 2 * c) hA hB hR hQ
  have hM : poleMatrix z = !![A, B; P, Q] := by
    rw [poleMatrix, hz', ← hc']
    ext1 a b
    fin_cases a <;> fin_cases b
    · simp
    · change B + X ^ (m + 2) - C c * X ^ (m + 1) + C c * X ^ (m + 1) + -X ^ (m + 2) = B
      ring
    · simp
    · simp
  refine ⟨z, ?_, hz, rowPolynomial_injective (funext fun b => ?_)⟩
  · rw [poleSet, Set.mem_ofPred_eq, hM, Matrix.det_fin_two_of, hAB]
  · rw [rowPolynomial_poleRow_of_eq_zero hz, hk, hc, sub_add_cancel, hM]
    revert b
    exact Fin.forall_fin_two.2 ⟨h1.symm, h2.symm⟩

/-- A point of the slice is determined by its polynomials. -/
theorem tail_injective : Function.Injective (tail : Slice (m + 1) → _) := fun y y' h =>
  blockPolynomial_injective (by rw [blockPolynomial, blockPolynomial, h])

/-- The derivative of the first row determines the derivative of the second one. -/
theorem eq_zero_of_rowCoeff_eq_zero {y v : Slice (m + 1)} (hw : HasSimpleZero (rowCoeff y))
    (hd : mixedDet (blockPolynomial y) (tail v) = 0) (hv : rowCoeff v = 0)
    (h0 : coeffResultant (rowCoeff y) ≠ 0 ∨ (tail v 1 0).coeff m = 0) : v = 0 := by
  have h1 : ∀ b, tail v 0 b = 0 := fun b => by rw [← rowTail_rowCoeff, hv, map_zero]
  obtain ⟨h2, h3⟩ := hw.eq_zero (mem_degreeLT.2 (degree_tail_lt v 1 0))
    (mem_degreeLT.2 (degree_tail_lt v 1 1)) (by
      rw [mixedDet, h1, h1] at hd
      rw [rowPolynomial_rowCoeff, rowPolynomial_rowCoeff]
      linear_combination (exp := 1) -hd) h0
  refine tail_injective (Matrix.ext (Fin.forall_fin_two.2 ⟨fun b => ?_, Fin.forall_fin_two.2 ?_⟩))
  · rw [h1, map_zero]
    rfl
  · rw [h2, h3, map_zero]
    exact ⟨rfl, rfl⟩

/-- The first row determines the point if the resultant is not zero. -/
theorem eq_of_rowCoeff_eq {y y' : Slice (m + 1)} (hw : HasSimpleZero (rowCoeff y))
    (h0 : coeffResultant (rowCoeff y) ≠ 0)
    (hd : (blockPolynomial y).det = (blockPolynomial y').det) (h : rowCoeff y = rowCoeff y') :
    y = y' := by
  have h1 : rowCoeff (y - y') = 0 := by rw [map_sub, h, sub_self]
  have h2 : ∀ b, tail (y - y') 0 b = 0 := fun b => by rw [← rowTail_rowCoeff, h1, map_zero]
  refine sub_eq_zero.1 (eq_zero_of_rowCoeff_eq_zero hw ?_ h1 (.inl h0))
  have h3 : blockPolynomial y' = blockPolynomial y + tail (y - y') := by
    rw [map_sub, blockPolynomial, blockPolynomial]
    abel
  rw [h3, Matrix.det_fin_two, Matrix.det_fin_two] at hd
  simp only [Matrix.add_apply, h2] at hd
  rw [mixedDet, h2, h2]
  linear_combination (exp := 1) -hd

end SymplecticKhovanov
