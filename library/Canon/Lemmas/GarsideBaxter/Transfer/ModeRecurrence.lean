/-
The recurrence of the lowering modes on the highest vector of a simple module.
-/
import Canon.Lemmas.GarsideBaxter.Baxter.PlusSeries
import Canon.Lemmas.GarsideBaxter.Transfer.HighestMonomial
import Canon.Lemmas.QuantumAffine.HighestVectorMonomial

/-!
# The recurrence of the lowering modes on a highest vector

On the highest vector `w` of a simple type 1 module the series of `φ^±_l` are the expansions at
zero and at infinity of one rational function `N / P`, of degree `K = ω_l` in numerator and
denominator.  So every `x^+_{i,t}` kills `∑_k P_{K-k} x^-_{l,1+k} w`, and this vector is zero.

## Main statements

* `GarsideBaxter.Transfer.exists_polynomial_variablesAt`: the two expansions of a product of
  variables at one node.
* `GarsideBaxter.Transfer.exists_modeRecurrence`.
-/

open Module Polynomial QuantumGroup QuantumGroup.QuantumAffine
open _root_.QuantumAffine hiding IsTypeOne

namespace GarsideBaxter.Transfer

/-- The series of a product of variables with one more variable at the same node. -/
theorem monomialSeries_variablesAt_cons {I : Type} (r : I → ℂˣ) (l : I) (a : ℂˣ)
    (μ : Multiset ℂˣ) :
    ((monomialSeries r l (variablesAt l (a ::ₘ μ))).toMul : (PowerSeries ℂ)ˣ) =
      variableSeries (r l) a * (monomialSeries r l (variablesAt l μ)).toMul := by
  classical
  simp [variablesAt, monomialSeries_single]

/-- The constant term of a product of variables at one node. -/
theorem constantCoeff_monomialSeries_variablesAt {I : Type} (r : I → ℂˣ) (l : I)
    (μ : Multiset ℂˣ) :
    PowerSeries.constantCoeff
        (((monomialSeries r l (variablesAt l μ)).toMul : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) =
      (r l : ℂ) ^ Multiset.card μ := by
  induction μ using Multiset.induction_on with
  | empty => simp [variablesAt]
  | cons a μ ih =>
    rw [monomialSeries_variablesAt_cons, Units.val_mul, map_mul, ih, Multiset.card_cons, pow_succ']
    simp [variableSeries]

/-- **A product of variables at one node is one rational function.** Its series at zero and at
infinity are the expansions of `N / P`, numerator and denominator of degree the number of
variables. -/
theorem exists_polynomial_variablesAt {I : Type} (r : I → ℂˣ) (l : I) (μ : Multiset ℂˣ) :
    ∃ P N : ℂ[X], P.natDegree ≤ Multiset.card μ ∧ N.natDegree ≤ Multiset.card μ ∧
      P.coeff 0 = 1 ∧ P.coeff (Multiset.card μ) ≠ 0 ∧
      N.coeff (Multiset.card μ) =
        (((r l)⁻¹ : ℂˣ) : ℂ) ^ Multiset.card μ * P.coeff (Multiset.card μ) ∧
      (P : PowerSeries ℂ) * ((monomialSeries r l (variablesAt l μ)).toMul : (PowerSeries ℂ)ˣ) =
        (N : PowerSeries ℂ) ∧
      (P.reflect (Multiset.card μ) : PowerSeries ℂ) *
          ((monomialSeriesInfty r l (variablesAt l μ)).toMul : (PowerSeries ℂ)ˣ) =
        (N.reflect (Multiset.card μ) : PowerSeries ℂ) := by
  induction μ using Multiset.induction_on with
  | empty => exact ⟨1, 1, by simp, by simp, by simp, by simp, by simp, by simp [variablesAt],
      by simp [variablesAt]⟩
  | cons a μ ih =>
    obtain ⟨P, N, hP, hN, hP0, hPK, hNK, h1, h2⟩ := ih
    set K := Multiset.card μ with hK
    set p : ℂ[X] := 1 - C ((a * r l : ℂˣ) : ℂ) * X with hp
    set n : ℂ[X] := C (r l : ℂ) - C (a : ℂ) * X with hn
    have hpdeg : p.natDegree ≤ 1 := (natDegree_sub_le _ _).trans <| max_le (by simp) <|
      natDegree_mul_le.trans (by simp [-map_mul, -Units.val_mul])
    have hndeg : n.natDegree ≤ 1 := (natDegree_sub_le _ _).trans <| max_le (by simp) <|
      natDegree_mul_le.trans (by simp)
    rw [Multiset.card_cons]
    refine ⟨P * p, N * n, natDegree_mul_le.trans (add_le_add hP hpdeg),
      natDegree_mul_le.trans (add_le_add hN hndeg), ?_, ?_, ?_, ?_, ?_⟩
    · simp [hp, hP0, mul_coeff_zero]
    · rw [coeff_mul_add_eq_of_natDegree_le hP hpdeg]
      simpa [hp, coeff_one] using hPK
    · rw [coeff_mul_add_eq_of_natDegree_le hP hpdeg, coeff_mul_add_eq_of_natDegree_le hN hndeg,
        hNK]
      simp [hp, hn, coeff_one, coeff_C, pow_succ, ← hK]
      field_simp
    · have hone : (variableSeries (r l) a : PowerSeries ℂ) * (p : PowerSeries ℂ) =
          (n : PowerSeries ℂ) := by
        rw [show (p : PowerSeries ℂ) = (linearUnit (a * r l) : PowerSeries ℂ) by simp [hp],
          variableSeries, ← Units.val_mul, inv_mul_cancel_right]
        simp only [hn, Units.val_mul, coe_constUnit, coe_linearUnit, Polynomial.coe_sub,
          Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
        rw [mul_sub, mul_one, ← mul_assoc, ← map_mul]
        congr 3
        simp
        field_simp
      rw [monomialSeries_variablesAt_cons, Units.val_mul, Polynomial.coe_mul, Polynomial.coe_mul,
        ← h1, ← hone]
      ring
    · have hinf : ((monomialSeriesInfty r l (variablesAt l (a ::ₘ μ))).toMul : (PowerSeries ℂ)ˣ) =
          variableSeries (r l)⁻¹ a⁻¹ * (monomialSeriesInfty r l (variablesAt l μ)).toMul := by
        simp only [monomialSeriesInfty, AddMonoidHom.comp_apply, invertPoints_variablesAt,
          Multiset.map_cons, monomialSeries_variablesAt_cons]
      have hone : (variableSeries (r l)⁻¹ a⁻¹ : PowerSeries ℂ) * (p.reflect 1 : PowerSeries ℂ) =
          (n.reflect 1 : PowerSeries ℂ) := by
        have hpr : (p.reflect 1 : PowerSeries ℂ) =
            PowerSeries.C (-((a * r l : ℂˣ) : ℂ)) *
              (linearUnit (a⁻¹ * (r l)⁻¹) : PowerSeries ℂ) := by
          rw [hp, Polynomial.reflect_sub, Polynomial.reflect_one, Polynomial.reflect_C_mul,
            show reflect 1 (X : ℂ[X]) = 1 by simp [reflect_one_X]]
          simp only [coe_linearUnit, pow_one, mul_one, Polynomial.coe_sub, Polynomial.coe_X,
            Polynomial.coe_C]
          rw [mul_sub, mul_one, ← mul_assoc, ← map_mul,
            show -((a * r l : ℂˣ) : ℂ) * ((a⁻¹ * (r l)⁻¹ : ℂˣ) : ℂ) = -1 by
              simp only [Units.val_mul, Units.val_inv_eq_inv_val]
              field_simp, map_neg, map_neg, map_one, neg_one_mul]
          ring
        rw [hpr, variableSeries, inv_inv, mul_left_comm, ← Units.val_mul, inv_mul_cancel_right,
          hn, Polynomial.reflect_sub, Polynomial.reflect_C, Polynomial.reflect_C_mul,
          show reflect 1 (X : ℂ[X]) = 1 by simp [reflect_one_X]]
        simp only [Units.val_mul, coe_constUnit, coe_linearUnit, pow_one, mul_one,
          Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
        rw [← mul_assoc, ← map_mul, mul_sub, mul_one, ← mul_assoc, ← map_mul,
          show -((a : ℂ) * (r l : ℂ)) * (((r l)⁻¹ : ℂˣ) : ℂ) = -(a : ℂ) by simp,
          show -(a : ℂ) * (((a⁻¹ : ℂˣ) : ℂ) * (r l : ℂ)) = -(r l : ℂ) by simp, map_neg, map_neg]
        ring
      rw [hinf, Units.val_mul, Polynomial.reflect_mul P p hP hpdeg,
        Polynomial.reflect_mul N n hN hndeg, Polynomial.coe_mul, Polynomial.coe_mul, ← h2, ← hone]
      ring

/-- The coefficients of a product with a polynomial of degree at most `K`, in every degree. -/
theorem sum_coeff_mul_eq {P N : ℂ[X]} {f : PowerSeries ℂ} {K : ℕ} (hP : P.natDegree ≤ K)
    (h : (P : PowerSeries ℂ) * f = (N : PowerSeries ℂ)) (n : ℤ) :
    ∑ j ∈ Finset.range (K + 1),
        P.coeff j * (if 0 ≤ n - j then PowerSeries.coeff (n - j).toNat f else 0) =
      if 0 ≤ n then N.coeff n.toNat else 0 := by
  rcases n with m | m
  · rw [if_pos (by simp)]
    simp only [Int.ofNat_eq_natCast, Int.toNat_natCast]
    rw [← Polynomial.coeff_coe, ← h, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        fun a b => PowerSeries.coeff a (P : PowerSeries ℂ) * PowerSeries.coeff b f]
    set F : ℕ → ℂ := fun j =>
      P.coeff j * if 0 ≤ (m : ℤ) - j then PowerSeries.coeff ((m : ℤ) - j).toNat f else 0 with hF
    rw [show ∑ k ∈ Finset.range m.succ, PowerSeries.coeff k (P : PowerSeries ℂ) *
        PowerSeries.coeff (m - k) f = ∑ k ∈ Finset.range m.succ, F k from
      Finset.sum_congr rfl fun j hj => by
        rw [Finset.mem_range] at hj
        simp only [hF]
        rw [if_pos (by omega), Polynomial.coeff_coe,
          show ((m : ℤ) - j).toNat = m - j by omega]]
    refine (Finset.sum_subset (f := F) (Finset.range_subset_range.2
      (show K + 1 ≤ K + m + 1 by omega)) fun j _ hj => ?_).trans
      (Finset.sum_subset (f := F) (Finset.range_subset_range.2
        (show m.succ ≤ K + m + 1 by omega)) fun j _ hj => ?_).symm
    · rw [Finset.mem_range] at hj
      simp only [hF]
      rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    · rw [Finset.mem_range] at hj
      simp only [hF]
      rw [if_neg (by omega), mul_zero]
  · rw [if_neg (by simp)]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg (by omega), mul_zero]

/-- **Two expansions of one rational function cancel.** -/
theorem sum_coeff_mul_difference_eq_zero {P N : ℂ[X]} {f g : PowerSeries ℂ} {K : ℕ}
    (hP : P.natDegree ≤ K) (hN : N.natDegree ≤ K)
    (hf : (P : PowerSeries ℂ) * f = (N : PowerSeries ℂ))
    (hg : (P.reflect K : PowerSeries ℂ) * g = (N.reflect K : PowerSeries ℂ)) (n : ℤ) :
    ∑ j ∈ Finset.range (K + 1), P.coeff j *
      ((if 0 ≤ n - j then PowerSeries.coeff (n - j).toNat f else 0) -
        if n - j ≤ 0 then PowerSeries.coeff (-(n - j)).toNat g else 0) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [sum_coeff_mul_eq hP hf, sub_eq_zero]
  have hPr : (P.reflect K).natDegree ≤ K := natDegree_reflect_le.trans (max_le le_rfl hP)
  have h := sum_coeff_mul_eq hPr hg (K - n)
  rw [← Finset.sum_range_reflect] at h
  have hterm : ∀ j ∈ Finset.range (K + 1), (P.reflect K).coeff (K + 1 - 1 - j) *
      (if 0 ≤ (K : ℤ) - n - (K + 1 - 1 - j : ℕ) then
        PowerSeries.coeff ((K : ℤ) - n - (K + 1 - 1 - j : ℕ)).toNat g else 0) =
      P.coeff j * if n - j ≤ 0 then PowerSeries.coeff (-(n - j)).toNat g else 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [coeff_reflect, revAt_le (by omega), show K - (K + 1 - 1 - j) = j by omega,
      show (K : ℤ) - n - (K + 1 - 1 - j : ℕ) = -(n - j) by omega]
    congr 1
    exact if_congr (by omega) rfl rfl
  rw [Finset.sum_congr rfl hterm] at h
  rw [h]
  by_cases h0 : 0 ≤ n <;> by_cases hK : n ≤ K
  · rw [if_pos h0, if_pos (by omega), coeff_reflect, revAt_le (by omega)]
    congr 1
    omega
  · rw [if_pos h0, if_neg (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
  · rw [if_neg h0, if_pos (by omega), coeff_reflect, revAt_eq_self_of_lt (by omega),
      coeff_eq_zero_of_natDegree_lt (by omega)]
  · omega

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- **The recurrence of the lowering modes on the highest vector of a simple module.** -/
theorem exists_modeRecurrence (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) {W : TypeOneModule C q} [hS : IsSimpleModule (QuantumAffine C q) W]
    {ω : I → ℤ} {top : I × ℂˣ →₀ ℤ} (h : IsHighestMonomial C q W ω top) {w : W} (hw0 : w ≠ 0)
    (hw : w ∈ QuantumAffine.weightSpace C q W ω) (l : I) :
    ∃ (K : ℕ) (P N : ℂ[X]), P.coeff 0 = 1 ∧ P.natDegree ≤ K ∧ N.natDegree ≤ K ∧
      P.coeff K ≠ 0 ∧
      N.coeff K = ((q ^ (-((C.d l : ℤ) * ω l)) : ℂˣ) : ℂ) * P.coeff K ∧
      (P : PowerSeries ℂ) * Baxter.monomialLWeight C q top l = (N : PowerSeries ℂ) ∧
      (∀ n : ℕ, phi C q 1 l n • w =
        PowerSeries.coeff n (Baxter.monomialLWeight C q top l) • w) ∧
      ∑ k ∈ Finset.range (K + 1), P.coeff (K - k) • (x C q (-1) l (1 + k) • w) = 0 := by
  obtain ⟨m, v, -, hv0, hvm, hvp, hm⟩ := exists_highest_hasTopMonomial hC hq W
  obtain ⟨hω, hmtop⟩ := eq_of_isHighestMonomial hC hq hm h
  subst hmtop
  have hd : ∀ i, (qPow C q i : ℂ) - (qPow C q i : ℂ)⁻¹ ≠ 0 := qPow_sub_inv_ne_zero hq
  set A := loopAction C q W W.typeOne.1 (qPow_sub_inv_ne_zero hq)
  have hphi : ∀ (i : I) (n : ℕ) (u : W), phi C q 1 i n • u = A.cartan (.inl (i, n)) u := by
    intro i n u
    simp [A, loopAction, phiMode]
  have hvw : v ∈ QuantumAffine.weightSpace C q W ω := fun i => by
    have h0 := (hphi i 0 v).trans (hvm (.inl (i, 0)))
    rw [Nat.cast_zero, phi_zero, monomialEigen_zero_mode, ← hω] at h0
    exact h0
  -- the highest vector spans its weight space
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
    ((weightSpace_highest_eq_span hC hind hq h hv0 hvw).le hw)
  have heig : ∀ y, A.cartan y w = monomialEigen C.d q top y • w := fun y => by
    rw [← hc, map_smul, hvm, smul_comm]
  have hkill : ∀ i n, x C q 1 i n • w = 0 := fun i n => by
    rw [← hc, smul_comm, hvp, smul_zero]
  -- the node `l`
  obtain ⟨μ, hμ⟩ := exists_variablesAt_of_singular W.typeOne hq l (N := (⊥ : Submodule ℂ W))
    ⟨fun _ _ => by simp, fun _ _ => by simp,
      fun y => by simp⟩
    (v := w) (p := monomialEigen C.d q top) (by simpa using hw0)
    (fun n => by simpa using hkill l n) (fun y => by simp [heig, A])
  set r : I → ℂˣ := fun i => q ^ C.d i
  set f : PowerSeries ℂ :=
    (((monomialSeries r l (variablesAt l μ)).toMul : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) with hfdef
  set g : PowerSeries ℂ :=
    (((monomialSeriesInfty r l (variablesAt l μ)).toMul : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)
    with hgdef
  have hf : ∀ n, monomialEigen C.d q top (.inl (l, n)) = PowerSeries.coeff n f :=
    fun n => (hμ n).1
  have hg : ∀ n, monomialEigen C.d q top (.inr (l, n)) = PowerSeries.coeff n g :=
    fun n => (hμ n).2
  obtain ⟨P, N, hP, hN, hP0, hPK, hNK, h1, h2⟩ := exists_polynomial_variablesAt r l μ
  set K := Multiset.card μ with hK
  have hser : Baxter.monomialLWeight C q top l = f :=
    PowerSeries.ext fun n => by rw [Baxter.coeff_monomialLWeight, hf]
  have hweight : qPow C q l ^ ω l = qPow C q l ^ (K : ℤ) := by
    refine Units.ext ?_
    rw [hω, show qPow C q l = q ^ C.d l from rfl, ← monomialEigen_zero_mode, hf]
    show PowerSeries.coeff 0 f = _
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hfdef,
      constantCoeff_monomialSeries_variablesAt, zpow_natCast, Units.val_pow_eq_pow_val]
    simp [hK]
  refine ⟨K, P, N, hP0, hP, hN, hPK, ?_, by rw [hser]; exact h1, fun n => ?_, ?_⟩
  · rw [hNK]
    congr 1
    rw [← Units.val_pow_eq_pow_val, inv_pow, zpow_neg, zpow_mul, zpow_natCast,
      show q ^ C.d l = qPow C q l from rfl, hweight, zpow_natCast]
    rfl
  · rw [hphi, heig, Baxter.coeff_monomialLWeight]
  -- the combination is killed by every raising mode
  set u := ∑ k ∈ Finset.range (K + 1), P.coeff (K - k) • (x C q (-1) l (1 + k) • w) with hu
  have hsing : ∀ i t, x C q 1 i t • u = 0 := by
    intro i t
    rw [hu, Finset.smul_sum]
    simp only [smul_comm (x C q 1 i t) (P.coeff _)]
    rcases eq_or_ne i l with rfl | hil
    · have hcomm : ∀ n : ℤ, ((q : ℂ) ^ C.d i - ((q : ℂ) ^ C.d i)⁻¹) •
          (x C q 1 i t • x C q (-1) i n • w) =
            ((if 0 ≤ t + n then PowerSeries.coeff (t + n).toNat f else 0) -
              if t + n ≤ 0 then PowerSeries.coeff (-(t + n)).toNat g else 0) • w := by
        intro n
        have hc' := LinearMap.congr_fun (isFull_loopAction W.typeOne.1 hd i t n) w
        simp only [LinearMap.smul_apply, LinearMap.sub_apply, End.mul_apply] at hc'
        rw [show A.xPlus i t w = 0 from hkill i t, map_zero, sub_zero] at hc'
        refine hc'.trans ?_
        change cartanDifference A.cartan i (t + n) w = _
        unfold cartanDifference
        simp only [← hf, ← hg]
        split_ifs <;> simp [heig, sub_smul]
      refine smul_right_injective W (sub_inv_pow_ne_zero hq (C.d_pos i)) ?_
      change _ • (∑ k ∈ Finset.range (K + 1), P.coeff (K - k) •
        (x C q 1 i t • x C q (-1) i (1 + k) • w)) = _ • (0 : W)
      rw [smul_zero, Finset.smul_sum,
        Finset.sum_congr rfl fun k _ => by rw [smul_comm, hcomm, smul_smul],
        ← Finset.sum_smul]
      refine smul_eq_zero.2 (.inl ?_)
      rw [← Finset.sum_range_reflect]
      refine Eq.trans (Finset.sum_congr rfl fun j hj => ?_)
        (sum_coeff_mul_difference_eq_zero hP hN h1 h2 (t + 1 + K))
      rw [Finset.mem_range] at hj
      rw [show K - (K + 1 - 1 - j) = j by omega,
        show t + (1 + ((K + 1 - 1 - j : ℕ) : ℤ)) = t + 1 + K - j by omega]
    · refine Finset.sum_eq_zero fun k _ => ?_
      have hc' := LinearMap.congr_fun (A.commutator_ne i l t (1 + (k : ℤ)) hil).eq w
      rw [End.mul_apply, End.mul_apply, show A.xPlus i t w = 0 from hkill i t, map_zero] at hc'
      rw [show x C q 1 i t • x C q (-1) l (1 + (k : ℤ)) • w = 0 from hc', smul_zero]
  have hbot := A.iSup_layer_succ_inf_singularVectors C.cartan_diag C.cartan_nonpos C.d_pos hq
    hC.shortStrings heig hw0 (isSimple_loopAction W.typeOne.1 hd)
  refine (Submodule.mem_bot ℂ).1 (hbot.le ⟨le_iSup (fun k => A.layer w (k + 1)) 0 ?_,
    A.mem_singularVectors.2 hsing⟩)
  exact sum_mem fun k _ => Submodule.smul_mem _ _
    (A.xMinus_mem_lowered (Submodule.mem_span_singleton_self w) l _)

end GarsideBaxter.Transfer
