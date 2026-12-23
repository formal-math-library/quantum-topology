/-
The coloured superpolynomial in the colour one at `t = -1`.
-/
import Canon.Homfly.Polynomial
import Canon.KnotsQuivers.ColouredHomology
import Canon.Lemmas.FoamCategories.KRSS.ColourOne
import Canon.Lemmas.Soergel.Yified.Lefschetz.Parity
import Canon.Lemmas.Soergel.Yified.ReducedEuler
import Canon.Lemmas.Soergel.Yified.ReducedFinite

/-!
# The colour one at `t = -1`

A reduced symmetric superpolynomial of a knot has in the colour one, at `t = -1`, the reduced
HOMFLY-PT polynomial of the knot in the variables `l = a⁻¹` and `m = q - q⁻¹`, so the invariant
with the value `1` on the unknot and `a P(L₊) - a⁻¹ P(L₋) = (q - q⁻¹) P(L₀)`.

## Main results

* `FurtherTheory.ColouredEulerOne.eval_neg_one_superpolynomial_one`: this equality.
-/

noncomputable section

namespace FurtherTheory.ColouredEulerOne

open Soergel KnotsQuivers Homfly
open LaurentPolynomial (T C)
open scoped Manifold

/-- A finite sum of monomials in `t` is evaluated at `-1` term by term. -/
theorem eval_neg_one_sum_zpow {ι K : Type} [Field K] (s : Finset ι) (c : ι → K) (e : ι → ℤ) :
    RatFunc.eval (RingHom.id K) (-1) (∑ i ∈ s, RatFunc.C (c i) * RatFunc.X ^ e i) =
      ∑ i ∈ s, c i * (-1 : K) ^ e i := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ i ∈ s, 0 ≤ e i + M :=
    ⟨∑ i ∈ s, (e i).natAbs, fun i hi => by
      have := Finset.single_le_sum (f := fun i => (e i).natAbs) (fun _ _ => Nat.zero_le _) hi
      omega⟩
  set p : Polynomial K := ∑ i ∈ s, Polynomial.C (c i) * Polynomial.X ^ (e i + M).toNat with hp
  set x := ∑ i ∈ s, RatFunc.C (c i) * RatFunc.X ^ e i with hxdef
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have hx : x * RatFunc.X ^ M = algebraMap _ _ p := by
    rw [hxdef, hp, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, mul_assoc,
      ← zpow_natCast RatFunc.X M, ← zpow_natCast RatFunc.X (e i + M).toNat, ← zpow_add₀ hX,
      Int.toNat_of_nonneg (hM i hi)]
  have hden : Polynomial.eval₂ (RingHom.id K) (-1) x.denom ≠ 0 := by
    obtain ⟨d, hd⟩ : x.denom ∣ Polynomial.X ^ M := by
      have h := RatFunc.denom_div_dvd p (Polynomial.X ^ M)
      rwa [map_pow, RatFunc.algebraMap_X, ← hx, mul_div_cancel_right₀ _ (pow_ne_zero _ hX)] at h
    intro h0
    have := congrArg (Polynomial.eval₂ (RingHom.id K) (-1)) hd
    simp [Polynomial.eval₂_mul, h0] at this
  have hXM : Polynomial.eval₂ (RingHom.id K) (-1) (RatFunc.X ^ M : RatFunc K).denom ≠ 0 := by
    rw [← RatFunc.algebraMap_X, ← map_pow, RatFunc.denom_algebraMap]
    simp
  have h := congrArg (RatFunc.eval (RingHom.id K) (-1)) hx
  rw [RatFunc.eval_mul (f := RingHom.id K) (a := -1) hden hXM, ← RatFunc.algebraMap_X, ← map_pow,
    RatFunc.eval_algebraMap, RatFunc.eval_algebraMap] at h
  simp only [Algebra.algebraMap_self, RingHom.id_apply, hp, Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X] at h
  refine mul_right_cancel₀ (pow_ne_zero M (neg_ne_zero.2 (one_ne_zero (α := K)))) (h.trans ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mul_assoc, ← zpow_natCast (-1 : K) M, ← zpow_natCast (-1 : K) (e i + M).toNat,
    ← zpow_add₀ (neg_ne_zero.2 one_ne_zero), Int.toNat_of_nonneg (hM i hi)]

/-- `q - q⁻¹` is not zero in `ℚ(a, q)`. -/
theorem q_sub_inv_ne_zero : (AQField.q : AQField) - (AQField.q : AQField)⁻¹ ≠ 0 := by
  intro h
  have hq : (AQField.q : AQField) ≠ 0 := AQField.q.ne_zero
  field_simp at h
  have h2 : (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℚ) = 1 :=
    IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) AQField (by
      rw [map_pow, map_one]
      simp only [AQField.q, AQField.var, Units.val_mk0] at h
      linear_combination h)
  have := congrArg (MvPolynomial.aeval fun _ => (2 : ℚ)) h2
  norm_num at this

/-- The HOMFLY-PT polynomial at `l = a⁻¹` and `m = q - q⁻¹`. -/
def polynomialValue : LaurentPolynomial (LaurentPolynomial ℤ) →+* AQField :=
  LaurentPolynomial.eval₂ (LaurentPolynomial.eval₂ (Int.castRingHom AQField) AQField.a⁻¹)
    (Units.mk0 _ q_sub_inv_ne_zero)

/-- The variable `q` as a unit of the series. -/
def seriesQ : (LaurentSeries (LaurentPolynomial ℤ))ˣ :=
  ⟨HahnSeries.single 1 1, HahnSeries.single (-1) 1, by simp, by simp⟩

/-- Laurent polynomials in `q` as series. -/
def toSeries : LaurentPolynomial (LaurentPolynomial ℤ) →+* LaurentSeries (LaurentPolynomial ℤ) :=
  LaurentPolynomial.eval₂ HahnSeries.C
    seriesQ

/-- The coefficients of the series are those of the Laurent polynomial. -/
theorem coeff_toSeries (f : LaurentPolynomial (LaurentPolynomial ℤ)) (j : ℤ) :
    (toSeries f).coeff j = f.coeff j := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | C_mul_T i x =>
    have hu : ∀ i : ℤ, (seriesQ ^ i).val = HahnSeries.single i 1 := by
      intro i
      induction i using Int.induction_on with
      | zero => simp
      | succ i ih => rw [zpow_add_one, Units.val_mul, ih]; simp [seriesQ]
      | pred i ih =>
        rw [zpow_sub_one, Units.val_mul, ih, seriesQ, Units.inv_mk]
        simp [sub_eq_add_neg]
    rw [toSeries, LaurentPolynomial.eval₂_C_mul_T, hu, HahnSeries.C_apply,
      HahnSeries.single_mul_single, zero_add, mul_one, HahnSeries.coeff_single,
      ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
    rcases eq_or_ne j i with rfl | hji
    · simp
    · rw [if_neg hji, Finsupp.single_eq_of_ne hji]

/-- A finite sum of monomials which as a series is the reduced series of a link has the value of
its polynomial. -/
theorem eval_eq_polynomialValue {ι : Type} (s : Finset ι) (c : ι → LaurentPolynomial ℤ)
    (d : ι → ℤ) {n : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ}
    (h : ∀ j, (reducedSeries L).coeff j = (∑ i ∈ s, (C (c i) * T (d i) :
      LaurentPolynomial (LaurentPolynomial ℤ))).coeff j) :
    ∑ i ∈ s, LaurentPolynomial.eval₂ (Int.castRingHom AQField) AQField.a⁻¹ (c i) *
        (AQField.q : AQField) ^ (-d i) = polynomialValue (polynomial L) := by
  set V : LaurentPolynomial (LaurentPolynomial ℤ) := ∑ i ∈ s, C (c i) * T (d i) with hV
  obtain ⟨N, f, hf⟩ := LaurentPolynomial.exists_T_pow (polynomial L)
  let φ : LaurentPolynomial (LaurentPolynomial ℤ) →+* AQField :=
    LaurentPolynomial.eval₂ (LaurentPolynomial.eval₂ (Int.castRingHom AQField) AQField.a⁻¹)
      AQField.q⁻¹
  set z : LaurentPolynomial (LaurentPolynomial ℤ) := T (-1) - T 1 with hz
  have hser : toSeries z = qInvSubQ.val := by
    simp [hz, toSeries, seriesQ, qInvSubQ]
  have hC : ∀ x, toSeries (C x) = HahnSeries.C x := fun x => LaurentPolynomial.eval₂_C _ _ _
  have hV' : toSeries V = reducedSeries L := by
    ext1; funext j
    rw [coeff_toSeries, h]
  have key : V * z ^ N = Polynomial.eval₂ C z f := by
    have e : toSeries (V * z ^ N) = toSeries (Polynomial.eval₂ C z f) := by
      have e := congrArg (LaurentPolynomial.eval₂ HahnSeries.C qInvSubQ) hf
      rw [map_mul, LaurentPolynomial.eval₂_toLaurent, LaurentPolynomial.eval₂_T, zpow_natCast,
        Units.val_pow_eq_pow_val] at e
      rw [map_mul, map_pow, hV', hser, Polynomial.hom_eval₂,
        show toSeries.comp C = HahnSeries.C from RingHom.ext hC, hser, e, reducedSeries]
    refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun j => ?_)
    rw [← coeff_toSeries, ← coeff_toSeries, e]
  have hφz : φ z = (AQField.q : AQField) - (AQField.q : AQField)⁻¹ := by
    simp [φ, hz]
  have e1 := congrArg φ key
  rw [map_mul, map_pow, Polynomial.hom_eval₂, hφz] at e1
  have e2 := congrArg polynomialValue hf
  rw [map_mul, polynomialValue, LaurentPolynomial.eval₂_toLaurent, LaurentPolynomial.eval₂_T,
    zpow_natCast, Units.val_pow_eq_pow_val] at e2
  have hcomp : φ.comp C = LaurentPolynomial.eval₂ (Int.castRingHom AQField) AQField.a⁻¹ := by
    refine RingHom.ext fun x => ?_
    simp only [φ, RingHom.comp_apply, LaurentPolynomial.eval₂_C]
  rw [hcomp] at e1
  refine mul_right_cancel₀ (pow_ne_zero N q_sub_inv_ne_zero) (Eq.trans ?_ (e1.trans e2))
  congr 1
  simp only [hV, map_sum, map_mul, φ, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T,
    Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, inv_zpow, zpow_neg]

/-- The value of `P 1` at `t = -1` is the reduced HOMFLY-PT polynomial of the knot, at `l = a⁻¹`
and `m = q - q⁻¹`. -/
theorem eval_neg_one_superpolynomial_one {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {P : ℕ → AQTField} (h : IsReducedSymmetricSuperpolynomial L P) :
    RatFunc.eval (RingHom.id AQField) (-1) (P 1) =
      polynomialValue (polynomial (n := 0) L.toSphere) := by
  classical
  obtain ⟨⟨S, hS⟩, n, w, hL, hw⟩ := h.2
  have hn : 0 < n := by
    obtain ⟨-, -, -, ⟨f, -⟩, -⟩ := id hL
    exact (f 0).pos
  have hσ : ∀ i, (Braid.BraidGroup.toPerm n
      (Braid.BraidGroup.mk n (FreeGroup.mk w)))⁻¹.SameCycle ⟨0, hn⟩ i := fun i =>
    Braid.strandPerm_eq_toPerm_inv w ▸ hL.sameCycle_strandPerm _ i
  rw [(hw 1 le_rfl S hS).2.2, FoamCat.finsum_colouredMonomial_one hS hn w rfl]
  -- the finitely many degrees of reduced homology
  have hfinite : Module.Finite ℚ (ReducedHomology ℚ n w ⟨0, hn⟩) :=
    moduleFinite_reducedHomology ℚ n w ⟨0, hn⟩ hσ
  have hne : {d : ℤ × ℤ × ℤ | reducedPiece ℚ n w ⟨0, hn⟩ d.1 d.2.1 d.2.2 ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep
      (isInternal_reducedPiece ℚ n w ⟨0, hn⟩).submodule_iSupIndep
  set s := hne.toFinset with hs
  let R : ℤ × ℤ × ℤ → ℕ := fun d =>
    Module.finrank ℚ ↥(reducedPiece ℚ n w ⟨0, hn⟩ d.1 d.2.1 d.2.2)
  have hR : ∀ d, d ∉ s → R d = 0 := fun d hd => by
    have hb : reducedPiece ℚ n w ⟨0, hn⟩ d.1 d.2.1 d.2.2 = ⊥ := by
      by_contra hne'
      exact hd (hne.mem_toFinset.2 hne')
    show Module.finrank ℚ ↥(reducedPiece ℚ n w ⟨0, hn⟩ d.1 d.2.1 d.2.2) = 0
    rw [hb, finrank_bot]
  have heven : ∀ d ∈ s, Even d.2.1 := fun d hd => by
    by_contra hodd
    exact hne.mem_toFinset.1 hd
      (reducedPiece_eq_bot_of_odd n w ⟨0, hn⟩ hσ d.1 d.2.1 d.2.2 (Int.not_even_iff_odd.1 hodd))
  rw [finsum_eq_sum_of_support_subset _ (s := s) (fun d hd => Finset.mem_coe.2 (by
    by_contra hd'
    exact hd (show R d • _ = 0 by rw [hR d hd', zero_smul])))]
  rw [Finset.sum_congr rfl (g := fun d => RatFunc.C ((R d : AQField) *
      ((AQField.a : AQField) ^ (-d.1) * (AQField.q : AQField) ^ (-d.2.1))) *
        RatFunc.X ^ (d.2.1 - d.2.2)) (fun d _ => by
    rw [nsmul_eq_mul, map_mul, map_mul, map_natCast, map_zpow₀, map_zpow₀, ← mul_assoc]
    rfl)]
  rw [eval_neg_one_sum_zpow]
  rw [← eval_eq_polynomialValue s
    (fun d => ((d.2.2.negOnePow : ℤ) * (R d : ℤ)) • T d.1) (fun d => d.2.1) (fun j => ?_)]
  · refine Finset.sum_congr rfl fun d hd => ?_
    have hsign : (-1 : AQField) ^ (d.2.1 - d.2.2) = ((d.2.2.negOnePow : ℤ) : AQField) := by
      rw [Int.cast_negOnePow, zpow_sub₀ (neg_ne_zero.2 one_ne_zero), (heven d hd).neg_one_zpow,
        one_div, ← inv_zpow, inv_neg_one]
    rw [hsign, map_zsmul, LaurentPolynomial.eval₂_T, zsmul_eq_mul, Units.val_zpow_eq_zpow_val,
      Units.val_inv_eq_inv_val, inv_zpow, ← zpow_neg]
    push_cast
    ring
  · rw [← finsum_negOnePow_finrank_reducedPiece_eq_reducedSeries (m := 0) w ⟨0, hn⟩ hL
      (Knot.Link.Equivalent.refl _) j, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    rw [finsum_eq_sum_of_support_subset _
      (s := (s.filter fun d => d.2.1 = j).image fun d => (d.1, d.2.2)) ?_, Finset.sum_image]
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply]
      split_ifs with hj
      · subst hj; rfl
      · rfl
    · intro x hx y hy hxy
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
      simp only [Prod.mk.injEq] at hxy
      exact Prod.ext hxy.1 (Prod.ext (hx.2.trans hy.2.symm) hxy.2)
    · intro x hx
      refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨(x.1, j, x.2), Finset.mem_filter.2
        ⟨?_, rfl⟩, rfl⟩)
      by_contra hd
      refine hx ?_
      have := hR (x.1, j, x.2) hd
      simp only [R] at this
      simp [this]

end FurtherTheory.ColouredEulerOne

end
