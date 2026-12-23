/-
The Kirillov–Reshetikhin modules of quantum affine sl(2).
-/
import Canon.Lemmas.GarsideBaxter.Baxter.Restrict
import Canon.Lemmas.GarsideBaxter.Examples.TruncatedVerma
import Canon.Lemmas.GarsideBaxter.Prefundamental.StableMonomials
import Canon.Lemmas.FurtherNotions.TransferMatrix.StringLegs
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.SimpleCharacter

/-!
# The Kirillov–Reshetikhin modules of `sl(2)`

The evaluation module of dimension `N + 1` at `1` is the module `W_{N,q^{1-2N}}`, with the string
`q^{1-2N}, q^{3-2N}, …, q⁻¹` as highest ℓ-weight, and has a basis `w_0, …, w_N` of the vectors of a
string.

## Main statements

* `FurtherNotions.TransferMatrix.isKirillovReshetikhin_truncModule`: the evaluation module.
* `FurtherNotions.TransferMatrix.exists_isString`: the basis.
-/

open QuantumGroup QuantumGroup.QuantumAffine
open QuantumGroup.CartanDatum (slTwo)
open GarsideBaxter.SlTwo

namespace FurtherNotions.TransferMatrix

variable {q : ℂˣ}

/-- The parameter of the only node. -/
theorem qPow_slTwo : qPow slTwo q 0 = q := FurtherTheory.SlTwoNode.qPow_eq

section trunc

variable (hv : (qPow slTwo q 0 : ℂ) - ((qPow slTwo q 0)⁻¹ : ℂˣ) ≠ 0) (N : ℕ)

/-- The vector `δ_j`, `0` for `j > N`. -/
noncomputable def truncVector (j : ℕ) : Fin (N + 1) → ℂ := restrictFirst N (Pi.single j 1)

/-- The vector is a coordinate vector for `j ≤ N`. -/
theorem truncVector_eq (i : Fin (N + 1)) : truncVector N i = Pi.single i 1 :=
  funext fun l => by simp [truncVector, Pi.single_apply, Fin.val_inj]

/-- The coordinates of `δ_j`. -/
theorem extendFirst_truncVector (j l : ℕ) :
    extendFirst N (truncVector N j) l = if l = j ∧ l ≤ N then 1 else 0 := by
  by_cases h : l < N + 1
  · have h1 : extendFirst N (truncVector N j) l = truncVector N j ⟨l, h⟩ := dif_pos h
    rw [h1]
    simp [truncVector, Pi.single_apply, Nat.lt_succ_iff.1 h]
  · have h1 : extendFirst N (truncVector N j) l = 0 := dif_neg h
    rw [h1, if_neg fun h2 => h (Nat.lt_succ_iff.2 h2.2)]

/-- The coordinates determine a vector. -/
theorem extendFirst_injective : Function.Injective (extendFirst N) :=
  Function.LeftInverse.injective (restrictFirst_extendFirst N)

/-- The lowering currents. -/
theorem truncRep_lower (r : ℤ) (j : ℕ) : truncRep hv N 1 (x slTwo q (-1) 0 r) (truncVector N j) =
    ((q ^ (-2 * j * r : ℤ) : ℂˣ) : ℂ) • truncVector N (j + 1) := by
  have h : vermaRep slTwo q (qPow slTwo q 0 ^ N) 1 hv (x slTwo q (-1) 0 r) (Pi.single j 1) =
      ((q ^ (-2 * j * r : ℤ) : ℂˣ) : ℂ) • Pi.single (j + 1) 1 := by
    rw [x, freeX, vermaRep_mk_ι]
    funext l
    obtain _ | l := l
    · simp [vermaGen, vermaLower]
    · obtain rfl | hl := eq_or_ne l j
      · simp [vermaGen, vermaLower, vermaPoint, qPow_slTwo, zpow_mul]
      · simp [vermaGen, vermaLower, hl]
  rw [truncVector, truncRep_restrictFirst, h, map_smul, truncVector]

include hv in
/-- The coefficient of the raising operator. -/
theorem vermaCoeff_eq (j : ℕ) :
    vermaCoeff slTwo q (qPow slTwo q 0 ^ N) j = qInt q (j + 1) * qInt q (N - j) := by
  have h := sub_inv_mul_qInt (qPow slTwo q 0) (N - j)
  rw [vermaCoeff, mul_assoc, ← zpow_natCast (qPow slTwo q 0) N, ← zpow_neg, ← zpow_add, ← zpow_add,
    ← sub_eq_add_neg, neg_add_eq_sub, ← neg_sub (N : ℤ), ← h, mul_right_comm, mul_inv_cancel₀ hv,
    one_mul, qPow_slTwo]

/-- The raising operator. -/
theorem truncRep_raise (f : Fin (N + 1) → ℂ) (j : ℕ) :
    extendFirst N (truncRep hv N 1 (x slTwo q 1 0 0) f) j =
      qInt q (j + 1) * qInt q (N - j) * extendFirst N f (j + 1) := by
  obtain hj | hj := lt_or_ge j (N + 1)
  · have h : extendFirst N (truncRep hv N 1 (x slTwo q 1 0 0) f) j =
        truncRep hv N 1 (x slTwo q 1 0 0) f ⟨j, hj⟩ := dif_pos hj
    rw [h, ← restrictFirst_extendFirst N f, truncRep_restrictFirst, x, freeX, vermaRep_mk_ι,
      restrictFirst_extendFirst, ← vermaCoeff_eq hv]
    simp [vermaGen, vermaRaise]
  · have h (g : Fin (N + 1) → ℂ) (l : ℕ) (hl : N + 1 ≤ l) : extendFirst N g l = 0 :=
      dif_neg hl.not_gt
    rw [h _ _ hj, h _ _ (by omega), mul_zero]

/-- Every vector generates the top one. -/
theorem exists_truncRep_eq (hq : ¬ IsOfFinOrder q) {J : ℕ} (hJ : J ≤ N) {f : Fin (N + 1) → ℂ}
    (hf : f ≠ 0) (h0 : ∀ l, J < l → extendFirst N f l = 0) :
    ∃ a, truncRep hv N 1 a f = truncVector N 0 := by
  induction J generalizing f with
  | zero =>
    have h1 : f = extendFirst N f 0 • truncVector N 0 := extendFirst_injective N (funext fun l => by
      rw [map_smul, Pi.smul_apply, extendFirst_truncVector]
      obtain rfl | hl := Nat.eq_zero_or_pos l
      · simp
      · simp [h0 l hl, hl.ne'])
    refine ⟨algebraMap ℂ _ (extendFirst N f 0)⁻¹, ?_⟩
    rw [AlgHom.commutes, Module.algebraMap_end_apply, inv_smul_eq_iff₀ fun h => hf ?_]
    · exact h1
    · rw [h1, h, zero_smul]
  | succ J ih =>
    by_cases h1 : extendFirst N f (J + 1) = 0
    · refine ih (by omega) hf fun l hl => ?_
      obtain rfl | hl' := Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hl)
      · exact h1
      · exact h0 l hl'
    · have h2 : truncRep hv N 1 (x slTwo q 1 0 0) f ≠ 0 := fun h => by
        have h2 := truncRep_raise hv N f J
        rw [h, map_zero, Pi.zero_apply, eq_comm] at h2
        exact mul_ne_zero (mul_ne_zero (_root_.QuantumAffine.qInt_ne_zero hq (by omega))
          (_root_.QuantumAffine.qInt_ne_zero hq (by omega))) h1 h2
      obtain ⟨a, ha⟩ := ih (by omega) h2 fun l hl => by
        rw [truncRep_raise, h0 _ (by omega), mul_zero]
      exact ⟨a * x slTwo q 1 0 0, by rw [map_mul, Module.End.mul_apply, ha]⟩

/-- The truncated module is simple. -/
theorem isSimpleModule_truncModule (hq : ¬ IsOfFinOrder q) :
    IsSimpleModule (QuantumAffine slTwo q) (RepModule (truncRep hv N 1)) := by
  have : Nontrivial (RepModule (truncRep hv N 1)) := inferInstanceAs (Nontrivial (Fin (N + 1) → ℂ))
  refine isSimpleModule_iff_toSpanSingleton_surjective.2 ⟨this, fun f hf u => ?_⟩
  obtain ⟨f, rfl⟩ := (RepModule.of (truncRep hv N 1)).surjective f
  obtain ⟨u, rfl⟩ := (RepModule.of (truncRep hv N 1)).surjective u
  have hf' : f ≠ 0 := fun h => hf (by rw [h, map_zero])
  obtain ⟨a, ha⟩ := exists_truncRep_eq hv N hq le_rfl hf' fun l hl => dif_neg (by omega)
  have h1 (j : ℕ) : ∃ b, truncRep hv N 1 b f = truncVector N j := by
    induction j with
    | zero => exact ⟨a, ha⟩
    | succ j ih =>
      obtain ⟨b, hb⟩ := ih
      refine ⟨x slTwo q (-1) 0 0 * b, ?_⟩
      rw [map_mul, Module.End.mul_apply, hb, truncRep_lower]
      simp
  choose b hb using h1
  refine ⟨∑ j : Fin (N + 1), u j • b j, ?_⟩
  rw [LinearMap.toSpanSingleton_apply, RepModule.smul_of, map_sum, LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply, hb, truncVector_eq]
  rw [← pi_eq_sum_univ']

open Polynomial in
/-- The polynomials of a string telescope. -/
theorem string_telescope (N : ℕ) :
    (C ((q : ℂ) ^ N) - C ((q : ℂ) ^ N)⁻¹ * X) *
        (krPolynomial slTwo q 0 N (q ^ (1 - 2 * N : ℤ))).comp (C (q : ℂ) * X) =
      (1 - X) * (C ((q : ℂ) ^ N) *
        (krPolynomial slTwo q 0 N (q ^ (1 - 2 * N : ℤ))).comp (C ((q⁻¹ : ℂˣ) : ℂ) * X)) := by
  have h := q.ne_zero
  have h0 (c : ℂˣ) : (krPolynomial slTwo q 0 N (q ^ (1 - 2 * N : ℤ))).comp (C (c : ℂ) * X) =
      ∏ t ∈ Finset.range N, (1 - C ((q ^ (1 - 2 * N + 2 * t : ℤ) * c : ℂˣ) : ℂ) * X) := by
    rw [krPolynomial, prod_comp]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [qPow_slTwo, zpow_add, Units.val_mul, C_mul, ← zpow_natCast q]
    simp [mul_assoc]
  have h1 (t : ℕ) : q ^ (1 - 2 * N + 2 * t : ℤ) * q = q ^ (2 * ((t + 1 : ℕ) : ℤ) - 2 * N) := by
    rw [← zpow_add_one]
    congr 1
    push_cast
    ring
  have h2 (t : ℕ) : q ^ (1 - 2 * N + 2 * t : ℤ) * q⁻¹ = q ^ (2 * (t : ℤ) - 2 * N) := by
    rw [← zpow_sub_one]
    congr 1
    ring
  have h3 := (Finset.prod_range_succ' (fun t : ℕ =>
    1 - C ((q ^ (2 * (t : ℤ) - 2 * N) : ℂˣ) : ℂ) * X) N).symm.trans (Finset.prod_range_succ _ N)
  rw [h0, h0]
  simp only [h1, h2]
  have h4 : C ((q : ℂ) ^ N) - C ((q : ℂ) ^ N)⁻¹ * X =
      C ((q : ℂ) ^ N) * (1 - C ((q ^ (2 * ((0 : ℕ) : ℤ) - 2 * N) : ℂˣ) : ℂ) * X) := by
    rw [mul_sub, ← mul_assoc, ← C_mul, mul_one]
    congr 3
    rw [Nat.cast_zero, mul_zero, zero_sub, zpow_neg, two_mul, zpow_add]
    simp
  rw [h4, mul_assoc, mul_comm (1 - C _ * X), h3]
  simp
  ring

open Polynomial in
/-- The reverse of a linear polynomial. -/
theorem reverse_linear (a : ℂ) {b : ℂ} (hb : b ≠ 0) : (C a + C b * X).reverse = C b + C a * X := by
  rw [reverse, add_comm (C a), natDegree_linear hb, reflect_add, reflect_C, pow_one, add_comm (C b)]
  conv_lhs => rw [← pow_one X, reflect_C_mul_X_pow]
  simp [add_comm]

open Polynomial in
/-- The degree and the constant term of the polynomial of a string. -/
theorem krPolynomial_natDegree (N : ℕ) (a : ℂˣ) :
    (krPolynomial slTwo q 0 N a).natDegree = N ∧ (krPolynomial slTwo q 0 N a).coeff 0 = 1 := by
  have h (c : ℂˣ) : (1 - C (c : ℂ) * X : ℂ[X]).natDegree = 1 := by
    rw [← natDegree_neg, neg_sub, ← C_1, natDegree_sub_C, natDegree_C_mul_X _ c.ne_zero]
  refine ⟨?_, ?_⟩
  · rw [krPolynomial, natDegree_prod _ _ fun t _ h0 => ?_]
    · simp only [h, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    · have := h (a * qPow slTwo q 0 ^ (2 * t))
      rw [h0] at this
      simp at this
  · simp [krPolynomial, coeff_zero_eq_eval_zero, eval_prod]

/-- The Cartan–Drinfeld elements on the top vector. -/
theorem truncRep_phi (s : ℤˣ) (n : ℕ) :
    truncRep hv N 1 (phi slTwo q s 0 (s * n)) (truncVector N 0) =
      (if n = 0 then ((q ^ (s * N : ℤ) : ℂˣ) : ℂ) else
        ((s : ℤ) : ℂ) * ((q : ℂ) ^ N - ((q : ℂ) ^ N)⁻¹)) • truncVector N 0 := by
  have h1 : vermaRep slTwo q (qPow slTwo q 0 ^ N) 1 hv (phi slTwo q s 0 (s * n)) (Pi.single 0 1) =
      (if n = 0 then ((q ^ (s * N : ℤ) : ℂˣ) : ℂ) else
        ((s : ℤ) : ℂ) * ((q : ℂ) ^ N - ((q : ℂ) ^ N)⁻¹)) • Pi.single 0 1 := by
    have h2 := sub_inv_mul_qInt q N
    have h3 := vermaCoeff_eq hv N 0
    have h4 : (s : ℤ) * (s * n) = n := by
      rw [← mul_assoc, Int.units_coe_mul_self, one_mul]
    rw [Nat.cast_zero, zero_add, sub_zero] at h3
    funext l
    simp only [vermaRep, phi, lift_mk, verma_freePhi hv, h4]
    obtain rfl | hl := Nat.eq_zero_or_pos l
    · obtain rfl | hn := Nat.eq_zero_or_pos n
      · simp [vermaWeight, qPow_slTwo, zpow_mul, mul_comm (s : ℤ)]
      · rw [qInt_one, one_mul, qPow_slTwo] at h3
        have h5 : ((q : ℂ) - (q : ℂ)⁻¹) * qInt q N = (q : ℂ) ^ N - ((q : ℂ) ^ N)⁻¹ := by
          simpa using h2
        simp [hn.ne', vermaCoeff_neg_one, vermaPoint, h3, mul_assoc, qPow_slTwo, h5]
    · simp [hl.ne']
  rw [truncVector, truncRep_restrictFirst, h1, map_smul]

open Polynomial in
/-- The top vector has the string `q^{1-2N}, q^{3-2N}, …, q⁻¹` as highest ℓ-weight. -/
theorem isHighestLWeightVector_trunc :
    IsHighestLWeightVector slTwo q (RepModule (truncRep hv N 1))
      (fun j => if j = 0 then krPolynomial slTwo q 0 N (q ^ (1 - 2 * N : ℤ)) else 1)
      (RepModule.of _ (truncVector N 0)) := by
  have h := q.ne_zero
  set v := RepModule.of (truncRep hv N 1) (truncVector N 0)
  refine ⟨?_, ?_, fun i r => ?_, fun i => ?_⟩
  · intro h0
    have h1 := congrFun ((RepModule.of (truncRep hv N 1)).injective (h0.trans (map_zero _).symm)) 0
    simp [truncVector] at h1
  · rw [RepModule.smul_of, truncRep_cHalf, Module.End.one_apply]
  · rw [RepModule.smul_of, truncVector, truncRep_restrictFirst, Fin.eq_zero i, x, freeX,
      vermaRep_mk_ι, show vermaGen slTwo q (qPow slTwo q 0 ^ N) 1 (Sum.inl (1, 0, r))
        (Pi.single 0 1) = 0 from funext fun l => by simp [vermaGen, vermaRaise], map_zero, map_zero]
  · obtain rfl := Fin.eq_zero i
    obtain ⟨h1, h2⟩ := krPolynomial_natDegree (q := q) N (q ^ (1 - 2 * N : ℤ))
    simp only [if_true, qPow_slTwo, h1]
    set Ψ : ℤˣ → PowerSeries ℂ := fun s => PowerSeries.mk fun n =>
      if n = 0 then ((q ^ (s * N : ℤ) : ℂˣ) : ℂ) else
        ((s : ℤ) : ℂ) * ((q : ℂ) ^ N - ((q : ℂ) ^ N)⁻¹) with hΨ
    have h3 (s : ℤˣ) : (1 - PowerSeries.X) * Ψ s = PowerSeries.C ((q ^ (s * N : ℤ) : ℂˣ) : ℂ) -
        PowerSeries.C ((q ^ (-(s : ℤ) * N) : ℂˣ) : ℂ) * PowerSeries.X := by
      have h6 : ((s : ℤ) : ℂ) * ((q : ℂ) ^ N - ((q : ℂ) ^ N)⁻¹) =
          ((q ^ (s * N : ℤ) : ℂˣ) : ℂ) - ((q ^ (-(s : ℤ) * N) : ℂˣ) : ℂ) := by
        obtain rfl | rfl := Int.units_eq_one_or s <;> simp
      rw [sub_mul, one_mul]
      ext n
      obtain _ | _ | n := n
      · simp [Ψ]
      · simp [Ψ, h6, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C]
      · simp [Ψ, PowerSeries.coeff_succ_X_mul]
    have h4 : (1 - PowerSeries.X : PowerSeries ℂ) ≠ 0 := fun h => by
      have := congrArg (PowerSeries.coeff 0) h
      simp at this
    refine ⟨h2, Ψ, fun s n => ?_, mul_left_cancel₀ h4 ?_, mul_left_cancel₀ h4 ?_⟩
    · rw [RepModule.smul_of, truncRep_phi, map_smul, PowerSeries.coeff_mk]
    · have h5 := congrArg (fun p : ℂ[X] => (p : PowerSeries ℂ)) (string_telescope (q := q) N)
      rw [← mul_assoc, h3]
      simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_C, Polynomial.coe_X,
        Polynomial.coe_one] at h5 ⊢
      simpa using h5
    · have h7 : (C ((q : ℂ) ^ N) - C ((q : ℂ) ^ N)⁻¹ * X).reverse =
          -(C ((q : ℂ) ^ N)⁻¹ - C ((q : ℂ) ^ N) * X) := by
        have := reverse_linear ((q : ℂ) ^ N) (neg_ne_zero.2 (inv_ne_zero (pow_ne_zero N h)))
        rw [C_neg, neg_mul, ← sub_eq_add_neg] at this
        rw [this, neg_sub, neg_add_eq_sub]
      have h8 : (1 - X : ℂ[X]).reverse = -(1 - X) := by
        have := reverse_linear 1 (neg_ne_zero.2 (one_ne_zero (α := ℂ)))
        rw [C_neg, C_1, neg_mul, one_mul, ← sub_eq_add_neg] at this
        rw [this, neg_sub, neg_add_eq_sub]
      have h5 := congrArg reverse (string_telescope (q := q) N)
      rw [reverse_mul_of_domain, reverse_mul_of_domain, reverse_mul_of_domain, h7, h8, reverse_C,
        neg_mul, neg_mul, neg_inj] at h5
      replace h5 := congrArg (fun p : ℂ[X] => (p : PowerSeries ℂ)) h5
      rw [← mul_assoc, h3]
      simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_C, Polynomial.coe_X,
        Polynomial.coe_one] at h5 ⊢
      simpa using h5

/-- The truncated module is the Kirillov–Reshetikhin module `W_{N,q^{1-2N}}`. -/
theorem isKirillovReshetikhin_truncModule (hq : ¬ IsOfFinOrder q) :
    IsKirillovReshetikhin slTwo q (truncModule hv N 1) 0 N (q ^ (1 - 2 * N : ℤ)) := by
  have h : IsKirillovReshetikhin slTwo q (RepModule (truncRep hv N 1)) 0 N
      (q ^ (1 - 2 * N : ℤ)) :=
    ⟨(truncModule hv N 1).finite, (truncModule hv N 1).typeOne, isSimpleModule_truncModule hv N hq,
      _, by convert isHighestLWeightVector_trunc hv N⟩
  exact h

/-- The action of `k` in coordinates. -/
theorem truncRep_k_coord (s : ℤˣ) (f : Fin (N + 1) → ℂ) (j : ℕ) :
    extendFirst N (truncRep hv N 1 (QuantumAffine.k slTwo q s 0) f) j =
      (q : ℂ) ^ ((s : ℤ) * (N - 2 * j)) * extendFirst N f j := by
  obtain hj | hj := lt_or_ge j (N + 1)
  · have h : extendFirst N (truncRep hv N 1 (QuantumAffine.k slTwo q s 0) f) j =
        truncRep hv N 1 (QuantumAffine.k slTwo q s 0) f ⟨j, hj⟩ := dif_pos hj
    have h1 : vermaWeight slTwo q (qPow slTwo q 0 ^ N) j ^ (s : ℤ) =
        q ^ ((s : ℤ) * (N - 2 * j)) := by
      rw [vermaWeight, qPow_slTwo, ← zpow_natCast, ← zpow_add, ← zpow_mul]
      congr 1
      ring
    rw [h, ← restrictFirst_extendFirst N f, truncRep_restrictFirst, QuantumAffine.k, freeK,
      vermaRep_mk_ι, restrictFirst_extendFirst, ← Units.val_zpow_eq_zpow_val, ← h1]
    simp [vermaGen]
  · have h (g : Fin (N + 1) → ℂ) : extendFirst N g j = 0 := dif_neg hj.not_gt
    rw [h, h, mul_zero]

/-- The action of the lowering currents in coordinates. -/
theorem truncRep_lower_coord (r : ℤ) (f : Fin (N + 1) → ℂ) :
    extendFirst N (truncRep hv N 1 (x slTwo q (-1) 0 r) f) 0 = 0 ∧
      ∀ j < N, extendFirst N (truncRep hv N 1 (x slTwo q (-1) 0 r) f) (j + 1) =
        ((q ^ (-2 * j * r : ℤ) : ℂˣ) : ℂ) * extendFirst N f j := by
  have h (j) (hj : j < N + 1) : extendFirst N (truncRep hv N 1 (x slTwo q (-1) 0 r) f) j =
      vermaLower slTwo q 1 r (extendFirst N f) j := by
    have h : extendFirst N (truncRep hv N 1 (x slTwo q (-1) 0 r) f) j =
        truncRep hv N 1 (x slTwo q (-1) 0 r) f ⟨j, hj⟩ := dif_pos hj
    rw [h, ← restrictFirst_extendFirst N f, truncRep_restrictFirst, x, freeX, vermaRep_mk_ι,
      restrictFirst_extendFirst]
    simp [vermaGen]
  refine ⟨h 0 N.succ_pos, fun j hj => (h (j + 1) (by omega)).trans ?_⟩
  simp [vermaLower, vermaPoint, qPow_slTwo, zpow_mul]

end trunc

/-- The module `W_{N,q^{1-2N}}` has a basis of vectors of a string. -/
theorem exists_isString (hq : ¬ IsOfFinOrder q) {e₀ : borel slTwo q}
    (he₀ : (e₀ : QuantumLoop slTwo q) = toLoop _ q (k slTwo q (-1) 0 * x slTwo q (-1) 0 1))
    {N : ℕ} {W : TypeOneModule slTwo q}
    (hW : IsKirillovReshetikhin slTwo q W 0 N (q ^ (1 - 2 * N : ℤ))) :
    ∃ (b : Module.Basis (Fin (N + 1)) ℂ W) (w : ℕ → W) (ψ : ℕ → W →ₗ[ℂ] ℂ),
      IsString e₀ N w ψ ∧ ∀ i : Fin (N + 1), w i = b i ∧ ψ i = b.coord i := by
  have hC : slTwo.IsFiniteType := CartanDatum.isFiniteType_typeA 1
  have h0 := q.ne_zero
  have hv : (qPow slTwo q 0 : ℂ) - ((qPow slTwo q 0)⁻¹ : ℂˣ) ≠ 0 := by
    rw [qPow_slTwo]
    exact FurtherTheory.SlTwoNode.sub_inv_ne_zero hq
  have hT := isKirillovReshetikhin_truncModule hv N hq
  have := hW.2.2.1
  have := hT.2.2.1
  obtain ⟨e⟩ := nonempty_equiv_of_hasTopMonomial hC hq W (truncModule hv N 1)
    (GarsideBaxter.hasTopMonomial_of_isKirillovReshetikhin hC hq hW)
    (GarsideBaxter.hasTopMonomial_of_isKirillovReshetikhin hC hq hT)
  set E : W ≃ₗ[ℂ] (Fin (N + 1) → ℂ) :=
    (e.restrictScalars ℂ).trans (RepModule.of (truncRep hv N 1)).symm with hE
  have hact (a : QuantumAffine slTwo q) (y : W) :
      E (W.loopEnd (toLoop _ q a) y) = truncRep hv N 1 a (E y) := by
    rw [GarsideBaxter.Baxter.loopEnd_toLoop_apply]
    exact e.map_smul a y
  have hext {y y' : W} (h : ∀ l, extendFirst N (E y) l = extendFirst N (E y') l) : y = y' :=
    E.injective (extendFirst_injective N (funext h))
  have hk (s : ℤˣ) (y : W) (l : ℕ) : extendFirst N (E (W.loopEnd (Borel.k slTwo q s 0) y)) l =
      (q : ℂ) ^ ((s : ℤ) * (N - 2 * l)) * extendFirst N (E y) l :=
    (congrArg (extendFirst N · l) (hact _ y)).trans (truncRep_k_coord hv N s (E y) l)
  have he (y : W) (l : ℕ) : extendFirst N (E (W.loopEnd (Borel.e slTwo q 0) y)) l =
      stringCoeff q N l * extendFirst N (E y) (l + 1) :=
    (congrArg (extendFirst N · l) (hact _ y)).trans (truncRep_raise hv N (E y) l)
  have hf (y : W) : extendFirst N (E (W.loopEnd e₀ y)) 0 = 0 ∧
      ∀ l < N, extendFirst N (E (W.loopEnd e₀ y)) (l + 1) =
        (q : ℂ) ^ (2 - N : ℤ) * extendFirst N (E y) l := by
    obtain ⟨h1, h2⟩ := truncRep_lower_coord hv N 1 (E y)
    rw [he₀, hact, map_mul, Module.End.mul_apply]
    refine ⟨by rw [truncRep_k_coord, h1, mul_zero], fun l hl => ?_⟩
    rw [truncRep_k_coord, h2 l hl, ← mul_assoc, Units.val_zpow_eq_zpow_val, ← zpow_add₀ h0]
    congr 2
    push_cast
    ring
  have hlt (f : Fin (N + 1) → ℂ) {l : ℕ} (hl : N < l) : extendFirst N f l = 0 :=
    dif_neg (by omega)
  have hN : stringCoeff q N N = 0 := by simp [stringCoeff]
  set w : ℕ → W := fun j => E.symm (truncVector N j) with hw
  set ψ : ℕ → W →ₗ[ℂ] ℂ := fun j => LinearMap.proj j ∘ₗ extendFirst N ∘ₗ E.toLinearMap with hψ
  have hwl (j l : ℕ) : extendFirst N (E (w j)) l = if l = j ∧ l ≤ N then 1 else 0 := by
    rw [hw, LinearEquiv.apply_symm_apply, extendFirst_truncVector]
  refine ⟨.ofEquivFun E, w, ψ, ⟨fun s j => hext fun l => ?_, hext fun l => ?_,
    fun j => hext fun l => ?_, fun j => hext fun l => ?_,
    fun s j => LinearMap.ext fun y => hk s y j, fun j => LinearMap.ext fun y => he y j,
    LinearMap.ext fun y => (hf y).1, fun j => LinearMap.ext fun y => ?_⟩, fun i => ⟨?_, ?_⟩⟩
  · rw [hk, map_smul, map_smul, Pi.smul_apply, hwl]
    split_ifs with h
    · rw [h.1, smul_eq_mul]
    · simp
  · simp [he, hwl]
  · rw [he, map_smul, map_smul, Pi.smul_apply, hwl, hwl, smul_eq_mul]
    obtain rfl | hl := eq_or_ne l j
    · obtain hl | rfl | hl := lt_trichotomy l N
      · simp [hl.le, Nat.succ_le_of_lt hl]
      · simp [hN]
      · simp [hl.not_ge, (Nat.lt_succ_of_lt hl).not_ge]
    · simp [hl]
  · rw [map_smul, map_smul, Pi.smul_apply, hwl, smul_eq_mul]
    obtain _ | l := l
    · simp [(hf _).1]
    · obtain hl | hl := lt_or_ge l N
      · rw [(hf _).2 l hl, hwl]
        simp [hl.le, Nat.succ_le_of_lt hl]
      · rw [hlt _ (by omega), if_neg (by omega), mul_zero]
  · change stringCoeff q N j * extendFirst N (E (W.loopEnd e₀ y)) (j + 1) =
      stringCoeff q N j * (q : ℂ) ^ (2 - N : ℤ) * extendFirst N (E y) j
    obtain hl | rfl | hl := lt_trichotomy j N
    · rw [(hf y).2 j hl, mul_assoc]
    · rw [hN, zero_mul, zero_mul, zero_mul]
    · rw [hlt _ hl, hlt _ (by omega), mul_zero, mul_zero]
  · rw [Module.Basis.coe_ofEquivFun]
    exact congrArg E.symm (truncVector_eq N i)
  · refine LinearMap.ext fun y => ?_
    rw [Module.Basis.coord_apply, Module.Basis.ofEquivFun_repr_apply]
    exact dif_pos i.2

end FurtherNotions.TransferMatrix
