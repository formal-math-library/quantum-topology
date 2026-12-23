/-
The identification of series with the series `f` of a monomial.
-/
import Canon.Lemmas.GarsideBaxter.Transfer.BaxterSeries
import Canon.Lemmas.GarsideBaxter.Transfer.ModeRecurrence

/-!
# Series whose ratios are the expansions at infinity

The ℓ-weight of a monomial at a node is the expansion at zero of a rational function `N / P`, and
its expansion at infinity is that of the reflected numerator and denominator. Series `g` whose
ratio at each `A_{l,a}`, for one point `a`, is that expansion rescaled by `a` are the series `f`
of the monomial.

## Main statements

* `GarsideBaxter.Transfer.reflect_mul_monomialSeriesInfty`: the expansion at infinity is read off
  any numerator and denominator of the expansion at zero.
* `GarsideBaxter.Transfer.eq_baxterSeries_of_reflect`: the identification.
-/

open PowerSeries QuantumGroup QuantumGroup.QuantumAffine
open _root_.QuantumAffine hiding IsTypeOne

namespace GarsideBaxter.Transfer

variable {I : Type}

/-- The series of a monomial at a node, at zero and at infinity, are the two expansions of one
rational function. -/
theorem exists_polynomial_monomialSeries (r : I → ℂˣ) (l : I) (m : I × ℂˣ →₀ ℤ) :
    ∃ (n : ℕ) (P N : Polynomial ℂ), P.natDegree ≤ n ∧ N.natDegree ≤ n ∧
      P.coeff 0 ≠ 0 ∧ P.coeff n ≠ 0 ∧
      (P : PowerSeries ℂ) * ((monomialSeries r l m).toMul : (PowerSeries ℂ)ˣ) = N ∧
      (P.reflect n : PowerSeries ℂ) * ((monomialSeriesInfty r l m).toMul : (PowerSeries ℂ)ˣ) =
        (N.reflect n : PowerSeries ℂ) := by
  classical
  have hm : m ∈ AddSubgroup.closure (Set.range fun x : I × ℂˣ => Finsupp.single x (1 : ℤ)) := by
    induction m using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add a b ha hb => exact add_mem ha hb
    | single x e =>
      rw [← Finsupp.smul_single_one x e]
      exact zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self x)) e
  induction hm using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨x, rfl⟩ := hy
    by_cases hx : x.1 = l
    · obtain ⟨P, N, hP, hN, hP0, hPn, -, h1, h2⟩ := exists_polynomial_variablesAt r l {x.2}
      rw [show variablesAt l {x.2} = Finsupp.single x 1 by simp [variablesAt, ← hx]] at h1 h2
      exact ⟨_, P, N, hP, hN, by simp [hP0], hPn, h1, h2⟩
    · exact ⟨0, 1, 1, by simp [monomialSeries_single, monomialSeriesInfty, invertPoints, hx]⟩
  | zero => exact ⟨0, 1, 1, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨n, P, N, hP, hN, hP0, hPn, h1, h2⟩ := ha
    obtain ⟨n', P', N', hP', hN', hP0', hPn', h1', h2'⟩ := hb
    refine ⟨n + n', P * P', N * N', Polynomial.natDegree_mul_le.trans (add_le_add hP hP'),
      Polynomial.natDegree_mul_le.trans (add_le_add hN hN'),
      by simp [Polynomial.mul_coeff_zero, hP0, hP0'], ?_, ?_, ?_⟩
    · rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hP hP']
      exact mul_ne_zero hPn hPn'
    · rw [map_add, toMul_add, Units.val_mul, Polynomial.coe_mul, Polynomial.coe_mul, ← h1, ← h1']
      ring
    · rw [map_add, toMul_add, Units.val_mul, Polynomial.reflect_mul _ _ hP hP',
        Polynomial.reflect_mul _ _ hN hN', Polynomial.coe_mul, Polynomial.coe_mul, ← h2, ← h2']
      ring
  | neg a _ ha =>
    obtain ⟨n, P, N, hP, hN, hP0, hPn, h1, h2⟩ := ha
    refine ⟨n, N, P, hN, hP, fun h0 => ?_, fun h0 => ?_,
      by rw [map_neg, toMul_neg, ← h1, mul_assoc, Units.mul_inv, mul_one],
      by rw [map_neg, toMul_neg, ← h2, mul_assoc, Units.mul_inv, mul_one]⟩
    · have := congrArg constantCoeff h1
      rw [map_mul, Polynomial.constantCoeff_coe, Polynomial.constantCoeff_coe, h0] at this
      exact mul_ne_zero hP0 ((Units.isUnit _).map _).ne_zero this
    · have := congrArg constantCoeff h2
      rw [map_mul, Polynomial.constantCoeff_coe, Polynomial.constantCoeff_coe,
        Polynomial.coeff_reflect, Polynomial.coeff_reflect, Polynomial.revAt_le (Nat.zero_le n),
        Nat.sub_zero, h0] at this
      exact mul_ne_zero hPn ((Units.isUnit _).map _).ne_zero this

/-- The expansion at infinity is the quotient of the reflected numerator and denominator of any
rational form of the expansion at zero. -/
theorem reflect_mul_monomialSeriesInfty {r : I → ℂˣ} {l : I} {m : I × ℂˣ →₀ ℤ} {K : ℕ}
    {P N : Polynomial ℂ} (hP : P.natDegree ≤ K) (hN : N.natDegree ≤ K)
    (h : (P : PowerSeries ℂ) * ((monomialSeries r l m).toMul : (PowerSeries ℂ)ˣ) = N) :
    (P.reflect K : PowerSeries ℂ) * ((monomialSeriesInfty r l m).toMul : (PowerSeries ℂ)ˣ) =
      (N.reflect K : PowerSeries ℂ) := by
  obtain ⟨n, P', N', hP', hN', -, hPn, h1, h2⟩ := exists_polynomial_monomialSeries r l m
  have hcross : N * P' = P * N' := Polynomial.coe_injective ℂ <| by
    rw [Polynomial.coe_mul, Polynomial.coe_mul, ← h, ← h1]
    ring
  have hrefl : (N.reflect K : PowerSeries ℂ) * (P'.reflect n : PowerSeries ℂ) =
      (P.reflect K : PowerSeries ℂ) * (N'.reflect n : PowerSeries ℂ) := by
    rw [← Polynomial.coe_mul, ← Polynomial.coe_mul, ← Polynomial.reflect_mul _ _ hN hP',
      ← Polynomial.reflect_mul _ _ hP hN', hcross]
  have hne : (P'.reflect n : PowerSeries ℂ) ≠ 0 := fun h0 => hPn <| by
    have := congrArg constantCoeff h0
    rwa [Polynomial.constantCoeff_coe, Polynomial.coeff_reflect,
      Polynomial.revAt_le (Nat.zero_le n), Nat.sub_zero, map_zero] at this
  refine mul_right_cancel₀ hne ?_
  rw [hrefl, ← h2]
  ring

variable [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

omit [Fintype I] in
/-- The expansion at infinity at the node `l`, rescaled by `a` and normalised, is the product of
`((1 - z a q_l / b) / (1 - z a q_l⁻¹ / b))^{u_{l,b}}`. -/
theorem constUnit_mul_rescale_monomialSeriesInfty (top : I × ℂˣ →₀ ℤ) (l : I) (a : ℂˣ) :
    constUnit (q ^ ((C.d l : ℤ) * top.sum fun x e => if x.1 = l then e else 0)) *
        Units.map (rescale (a : ℂ)).toMonoidHom (monomialSeriesInfty (qPow C q) l top).toMul =
      top.prod fun x e => (if x.1 = l then linearUnit (a * q ^ C.d l * x.2⁻¹) /
        linearUnit (a * (q ^ C.d l)⁻¹ * x.2⁻¹) else 1) ^ e := by
  induction top using Finsupp.induction_linear with
  | zero => simp [constUnit]
  | add m m' hm hm' =>
    rw [Finsupp.sum_add_index' (fun x => by simp) (fun x e e' => by split_ifs <;> simp),
      Finsupp.prod_add_index' (fun x => zpow_zero _) (fun x e e' => zpow_add _ e e'), mul_add,
      zpow_add, constUnit_mul, map_add, toMul_add, map_mul, mul_mul_mul_comm, hm, hm']
  | single x e =>
    rw [Finsupp.sum_single_index (by simp), Finsupp.prod_single_index (zpow_zero _)]
    by_cases hx : x.1 = l
    · have hrC : ∀ c : ℂ, rescale (a : ℂ) (PowerSeries.C c) = PowerSeries.C c := fun c => by
        ext n
        rw [coeff_rescale, coeff_C]
        split_ifs with hn <;> simp [hn]
      have hconst : ∀ c : ℂˣ,
          Units.map (rescale (a : ℂ)).toMonoidHom (constUnit c) = constUnit c := fun c =>
        Units.ext (hrC c)
      have hlin : ∀ c : ℂˣ, Units.map (rescale (a : ℂ)).toMonoidHom (linearUnit c) =
          linearUnit (a * c) := fun c =>
        Units.ext (by
          simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, coe_linearUnit,
            map_sub, map_one, map_mul, rescale_X, Units.val_mul]
          rw [hrC]
          ring)
      have hseries : (monomialSeriesInfty (qPow C q) l (Finsupp.single x e)).toMul =
          variableSeries (qPow C q l)⁻¹ x.2⁻¹ ^ e := by
        simp [monomialSeriesInfty, invertPoints, monomialSeries_single, hx]
      rw [if_pos hx, if_pos hx, hseries, map_zpow, zpow_mul, zpow_natCast,
        show constUnit ((q ^ C.d l) ^ e) = constUnit (q ^ C.d l) ^ e from map_zpow _ _ e,
        ← mul_zpow, variableSeries, map_mul, map_mul, map_inv, hconst, hlin, hlin, inv_inv,
        ← mul_assoc, ← mul_assoc, ← constUnit_mul, show qPow C q l = q ^ C.d l from rfl,
        mul_inv_cancel, constUnit_one, one_mul, div_eq_mul_inv]
      simp only [mul_comm, mul_left_comm]
    · simp [monomialSeriesInfty, invertPoints, monomialSeries_single, hx, constUnit]

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hgcd : Finset.univ.gcd C.d = 1)
  (hq : ¬ IsOfFinOrder q)
include hC hind hgcd hq

/-- **Identification.** Series `g` with constant term `1` are the series `f` of `top` when, at
every node, the ℓ-weight of `top` has a rational form `N / P` whose reflection rescaled by `a` is
the ratio `D / F`, and `D / F` is `q_l^{ω_l}` times the ratio of `g` at `A_{l,a}⁻¹`. -/
theorem eq_baxterSeries_of_reflect {top : I × ℂˣ →₀ ℤ} {ω : I → ℤ}
    (hω : ∀ l, (top.sum fun x e => if x.1 = l then e else 0) = ω l)
    {g : I → PowerSeries ℂ} (hg : ∀ i, constantCoeff (g i) = 1) (a : ℂˣ)
    (h : ∀ l, ∃ (K : ℕ) (P N : Polynomial ℂ) (F D : PowerSeries ℂ),
      P.natDegree ≤ K ∧ N.natDegree ≤ K ∧ P.coeff K ≠ 0 ∧
      (P : PowerSeries ℂ) * Baxter.monomialLWeight C q top l = N ∧ constantCoeff F ≠ 0 ∧
      D * rescale (a : ℂ) (N.reflect K : PowerSeries ℂ) =
        F * rescale (a : ℂ) (P.reflect K : PowerSeries ℂ) ∧
      D = F * PowerSeries.C ((q ^ ((C.d l : ℤ) * ω l) : ℂˣ) : ℂ) *
        (monomialRatio C q g hg (-aExponent C q l a) : (PowerSeries ℂ)ˣ)) :
    g = baxterSeries C q top := by
  refine eq_of_monomialRatio_aExponent hC hind hgcd hq hg (constantCoeff_baxterSeries C q top) a
    fun l => ?_
  obtain ⟨K, P, N, F, D, hP, hN, hPK, hf, hF, hD, hDg⟩ := h l
  have hinf := reflect_mul_monomialSeriesInfty (r := qPow C q) hP hN hf
  rw [monomialRatio_baxterSeries_aExponent hC hind hgcd hq,
    ← constUnit_mul_rescale_monomialSeriesInfty, hω]
  rw [monomialRatio_neg] at hDg
  set R := monomialRatio C q g hg (aExponent C q l a)
  set κ := q ^ ((C.d l : ℤ) * ω l)
  set J := ((monomialSeriesInfty (qPow C q) l top).toMul : (PowerSeries ℂ)ˣ)
  have hFne : F ≠ 0 := fun h0 => hF (by simp [h0])
  have hPne : rescale (a : ℂ) (P.reflect K : PowerSeries ℂ) ≠ 0 := fun h0 => hPK <| by
    have := congrArg constantCoeff h0
    rwa [constantCoeff_rescale, Polynomial.constantCoeff_coe, Polynomial.coeff_reflect,
      Polynomial.revAt_le (Nat.zero_le K), Nat.sub_zero, map_zero] at this
  rw [← hinf, map_mul, hDg] at hD
  refine Units.ext (mul_right_cancel₀ (mul_ne_zero hFne hPne) ?_)
  rw [Units.val_mul, coe_constUnit, Units.coe_map]
  linear_combination (R : PowerSeries ℂ) * hD.symm + (F * PowerSeries.C (κ : ℂ) *
    rescale (a : ℂ) (P.reflect K : PowerSeries ℂ) * rescale (a : ℂ) (J : PowerSeries ℂ)) *
      R.mul_inv

end GarsideBaxter.Transfer
