/-
Gukov–Manolescu series whose coefficients have finitely many terms.
-/
import Canon.Lemmas.FurtherNotions.GukovManolescu.ConvergentSum

/-!
# Expansions of finite series

A series in rational powers of `q` with finitely many terms is determined by its expansion at
`q = e ^ h`.  If the coefficients of the balanced expansion of `(x^{1/2} - x^{-1/2}) / Δ(x)` are
values at `q = 1` of such series with one denominator, the polynomial `Δ` is monic up to sign.

* `FurtherNotions.GukovManolescu.eq_of_hasExpExpansion`: a finite series is determined.
* `FurtherNotions.GukovManolescu.isUnit_coeff_of_boundaryCoeff`,
  `FurtherNotions.GukovManolescu.isUnit_coeff_of_finite_support`: the leading coefficient is a unit.
-/

open GukovManolescu HomogeneousBraid LaurentPolynomial
open scoped LaurentPolynomial

namespace FurtherNotions.GukovManolescu

/-- The expansion at `q = e ^ h` of a series with finitely many terms. -/
theorem expansion_eq_sum {f : HahnSeries ℚ ℚ} {s : Finset ℚ} (hf : f.support ⊆ s) {a : ℕ → ℝ}
    (ha : HasExpExpansion f a) (k : ℕ) :
    a k = ((∑ e ∈ s, f.coeff e * e ^ k / (k.factorial : ℚ) : ℚ) : ℝ) := by
  have h := BorelRay.hasExpExpansion_sum s f.coeff
  rw [show ∑ e ∈ s, HahnSeries.single e (f.coeff e) = f from ?_] at h
  · rw [BorelRay.eq_of_hasExpExpansion ha h, Rat.cast_sum]
  · ext e
    rw [HahnSeries.coeff_sum]
    by_cases he : e ∈ s
    · rw [Finset.sum_eq_single e (fun e' _ he' => HahnSeries.coeff_single_of_ne he'.symm)
        fun h => absurd he h, HahnSeries.coeff_single_same]
    · rw [Finset.sum_eq_zero fun e' he' =>
        HahnSeries.coeff_single_of_ne (ne_of_mem_of_not_mem he' he).symm]
      exact (not_not.1 fun h => he (hf h)).symm

/-- **A series with finitely many terms is determined by its expansion at `q = e ^ h`.** -/
theorem eq_of_hasExpExpansion {f g : HahnSeries ℚ ℚ} (hf : f.support.Finite)
    (hg : g.support.Finite) {a : ℕ → ℝ} (ha : HasExpExpansion f a) (hb : HasExpExpansion g a) :
    f = g := by
  set s := hf.toFinset ∪ hg.toFinset with hs
  have hfs : f.support ⊆ s := fun e he => by simp [hs, he]
  have hgs : g.support ⊆ s := fun e he => by simp [hs, he]
  ext e
  by_cases he : e ∈ s
  · refine sub_eq_zero.1 (Finset.eq_zero_of_forall_sum_mul_pow_eq_zero s
      (fun e => f.coeff e - g.coeff e) id Function.injective_id.injOn (fun k => ?_) he)
    have h : ∑ e ∈ s, f.coeff e * e ^ k / (k.factorial : ℚ) =
        ∑ e ∈ s, g.coeff e * e ^ k / (k.factorial : ℚ) := by
      exact_mod_cast (expansion_eq_sum hfs ha k).symm.trans (expansion_eq_sum hgs hb k)
    rw [← Finset.sum_div, ← Finset.sum_div,
      div_left_inj' (by exact_mod_cast k.factorial_ne_zero)] at h
    simp only [id, sub_mul, Finset.sum_sub_distrib, h, sub_self]
  · rw [not_not.1 fun h => he (hfs h), not_not.1 fun h => he (hgs h)]

/-- If `V * D = N • R` for integral Laurent series and no prime divides `D`, then `N` divides
`V`. -/
theorem exists_nsmul_of_mul_eq {D R : LaurentSeries ℤ}
    (hD : ∀ p : ℕ, p.Prime → ∃ k, ¬(p : ℤ) ∣ D.coeff k) {N : ℕ} (hN : N ≠ 0)
    {V : LaurentSeries ℤ} (h : V * D = N • R) : ∃ V', V' * D = R ∧ V = N • V' := by
  induction N using Nat.recOnMul generalizing V R with
  | zero => exact absurd rfl hN
  | one => exact ⟨V, by simpa using h, (one_smul ℕ V).symm⟩
  | prime p hp =>
    have := Fact.mk hp
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hsmul : ∀ (S : LaurentSeries ℤ) k, (p • S).coeff k = p * S.coeff k := fun S k => by
      rw [HahnSeries.coeff_smul, nsmul_eq_mul]
    set φ : ℤ →ₙ+* ZMod p := (Int.castRingHom (ZMod p) : ℤ →ₙ+* ZMod p)
    have hφ : ∀ {S : LaurentSeries ℤ}, S.map φ = 0 ↔ ∀ k, (p : ℤ) ∣ S.coeff k := fun {S} => by
      simp only [HahnSeries.ext_iff, funext_iff, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact Iff.rfl
    have hmod : V.map φ * D.map φ = 0 := by
      rw [← HahnSeries.map_mul, h, hφ]
      exact fun k => ⟨R.coeff k, hsmul R k⟩
    choose v hv using hφ.1 ((mul_eq_zero.1 hmod).resolve_right fun h0 => by
      obtain ⟨k, hk⟩ := hD p hp
      exact hk (hφ.1 h0 k))
    have hV : V = p • (⟨v, V.isPWO_support.mono fun k hk h0 => hk (by
        rw [hv k] at h0
        exact (mul_eq_zero.1 h0).resolve_left hp0)⟩ : LaurentSeries ℤ) := by
      ext k
      rw [hsmul, hv k]
    refine ⟨_, ?_, hV⟩
    rw [hV, smul_mul_assoc] at h
    ext k
    have hk := congrArg (fun S => HahnSeries.coeff S k) h
    simp only [hsmul] at hk
    exact mul_left_cancel₀ hp0 hk
  | mul a b ha hb =>
    obtain ⟨V', h1, rfl⟩ := ha (R := b • R) (left_ne_zero_of_mul hN) (by rw [h, mul_smul])
    obtain ⟨V'', h2, rfl⟩ := hb (right_ne_zero_of_mul hN) h1
    exact ⟨V'', h2, by rw [mul_smul]⟩

/-- The value at `T = 1` is the sum of the coefficients. -/
theorem eval₂_one_eq_sum (Δ : ℤ[T;T⁻¹]) :
    eval₂ (RingHom.id ℤ) 1 Δ = Δ.coeff.sum fun _ a => a := by
  induction Δ using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq, AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index' (by simp) (by simp)]
  | C_mul_T n a =>
    rw [eval₂_C_mul_T, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      Finsupp.sum_single_index rfl]
    simp

/-- The balanced expansion of `(x^{1/2} - x^{-1/2}) / Δ(x)` in terms of the expansion at `x = 0` of
`(x - 1) / Δ(x)`. -/
theorem two_mul_boundaryCoeff {Δ : ℤ[T;T⁻¹]} (hΔ : LaurentPolynomial.invert Δ = Δ) (hΔ0 : Δ ≠ 0)
    {P : ℕ → ℚ[T;T⁻¹]} (hP : P 0 = 1) {U : LaurentSeries ℚ}
    (hU : U * expandAtZero (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ) =
      expandAtZero (T 1 - 1)) (i : ℤ) :
    2 * boundaryCoeff Δ P 0 (2 * i - 1) = U.coeff i - U.coeff (1 - i) := by
  set φ : ℤ[T;T⁻¹] →+* ℚ[T;T⁻¹] := AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) with hφ
  have hφinv : LaurentPolynomial.invert (φ Δ) = φ Δ := by
    conv_rhs => rw [← hΔ]
    ext k
    simp [hφ]
  have hφ0 : doubleExponents (φ Δ) ≠ 0 := fun h => hΔ0 <| by
    ext k
    have h1 := coeff_doubleSeries_two_mul (expandAtZero (φ Δ)) k
    rw [← expandAtZero_doubleExponents, h, map_zero, coeff_expandAtZero] at h1
    simpa [hφ] using h1.symm
  have hS : HahnSeries.single (-1 : ℤ) (1 : ℚ) * doubleSeries U *
      expandAtZero (doubleExponents (φ Δ)) ^ (2 * 0 + 1) =
        expandAtZero ((T 1 - T (-1)) * doubleExponents (P 0)) := by
    have h1 : doubleExponents (T 1 - 1) = T 2 - 1 := by
      rw [map_sub, map_one, ← one_mul (T 1), ← map_one C, doubleExponents_C_mul_T, map_one, one_mul,
        mul_one]
    rw [mul_zero, zero_add, pow_one, expandAtZero_doubleExponents, mul_assoc, ← map_mul, hU,
      ← expandAtZero_doubleExponents, hP, map_one doubleExponents, ← expandAtZero_T, ← map_mul, h1,
      mul_sub, ← T_add, mul_one, mul_one]
    norm_num
  have hodd : ∀ j, (HahnSeries.single (-1 : ℤ) (1 : ℚ) * doubleSeries U).coeff (2 * j - 1) =
      U.coeff j := fun j => by
    rw [HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add, sub_add_cancel,
      coeff_doubleSeries_two_mul]
  rw [boundaryCoeff_eq hφinv hφ0 (by rw [hP, map_one]) hS, hodd,
    show -(2 * i - 1) = 2 * (1 - i) - 1 by ring, hodd]
  ring

/-- **Integral boundary values.**  Let `Δ` be symmetric with `Δ(1) = 1`.  If the coefficients of
the balanced expansion of `(x^{1/2} - x^{-1/2}) / Δ(x)` have a common denominator, then `Δ` is monic
up to sign and their doubles are integers. -/
theorem isUnit_coeff_of_boundaryCoeff {Δ : ℤ[T;T⁻¹]} (hΔ : LaurentPolynomial.invert Δ = Δ)
    (hΔ1 : eval₂ (RingHom.id ℤ) 1 Δ = 1) {P : ℕ → ℚ[T;T⁻¹]} (hP : P 0 = 1) {N : ℕ} (hN : N ≠ 0)
    (h : ∀ m : ℤ, Odd m → 0 < m → ∃ b : ℤ, N * (2 * boundaryCoeff Δ P 0 m) = b) :
    (∃ k, IsUnit (Δ.coeff k) ∧ ∀ j, k < j → Δ.coeff j = 0) ∧
      ∀ m : ℤ, Odd m → ∃ b : ℤ, 2 * boundaryCoeff Δ P 0 m = b := by
  have hsymm : ∀ k, Δ.coeff (-k) = Δ.coeff k := fun k => by
    conv_rhs => rw [← hΔ]
    simp
  have hΔ0 : Δ ≠ 0 := fun h0 => by simp [h0] at hΔ1
  set D : LaurentSeries ℤ := ⟨fun k => Δ.coeff k, Δ.coeff.hasFiniteSupport.isPWO⟩
  have hDcoeff : ∀ k, D.coeff k = Δ.coeff k := fun k => rfl
  have hD : ∀ p : ℕ, p.Prime → ∃ k, ¬(p : ℤ) ∣ D.coeff k := fun p hp => by
    by_contra! hdvd
    have h1 : (p : ℤ) ∣ 1 := by
      rw [← hΔ1, eval₂_one_eq_sum]
      exact Finset.dvd_sum fun k _ => hdvd k
    exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h1)
  set E : LaurentSeries ℚ :=
    expandAtZero (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ) with hE
  have hEcoeff : ∀ k, E.coeff k = (D.coeff k : ℚ) := fun k => by
    rw [hE, coeff_expandAtZero]
    simp [hDcoeff]
  have hE0 : E ≠ 0 := fun h0 => hΔ0 <| by
    ext k
    have := hEcoeff k
    rw [h0, HahnSeries.coeff_zero, hDcoeff] at this
    exact_mod_cast this.symm
  set R : LaurentSeries ℤ := HahnSeries.single 1 1 - HahnSeries.single 0 1 with hR
  have hRcoeff : ∀ k, (expandAtZero (T 1 - 1)).coeff k = (R.coeff k : ℚ) := fun k => by
    rw [map_sub, expandAtZero_T, ← T_zero, expandAtZero_T, hR, HahnSeries.coeff_sub,
      HahnSeries.coeff_sub, HahnSeries.coeff_single, HahnSeries.coeff_single,
      HahnSeries.coeff_single, HahnSeries.coeff_single]
    split_ifs <;> simp
  set U : LaurentSeries ℚ := expandAtZero (T 1 - 1) / E
  have hU : U * E = expandAtZero (T 1 - 1) := div_mul_cancel₀ _ hE0
  have hbd := two_mul_boundaryCoeff hΔ hΔ0 hP hU
  -- the coefficients of `N • U` are integers
  have hint : ∀ j, ∃ b : ℤ, (N : ℚ) * U.coeff j = b := by
    by_cases hneg : ∃ k < 0, Δ.coeff k ≠ 0
    · obtain ⟨k, hk, hk0⟩ := hneg
      have hU0 : ∀ j ≤ 0, U.coeff j = 0 := fun j hj => by
        refine HahnSeries.coeff_eq_zero_of_lt_order (hj.trans_lt ?_)
        have hR0 : (expandAtZero (T 1 - 1)).coeff 0 ≠ 0 := by rw [hRcoeff]; simp [hR]
        have hRne := HahnSeries.ne_zero_of_coeff_ne_zero hR0
        have h1 : 0 ≤ (expandAtZero (T 1 - 1)).order := by
          by_contra! hlt
          refine hRne (HahnSeries.coeff_order_eq_zero.1 ?_)
          rw [hRcoeff, hR, HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne (by omega),
            HahnSeries.coeff_single_of_ne hlt.ne, sub_zero, Int.cast_zero]
        have h2 : E.order ≤ k := HahnSeries.order_le_of_coeff_ne_zero (by
          rw [hEcoeff]
          exact_mod_cast hk0)
        rw [← hU, HahnSeries.order_mul (left_ne_zero_of_mul (hU ▸ hRne)) hE0] at h1
        omega
      intro j
      rcases le_or_gt j 0 with hj | hj
      · exact ⟨0, by rw [hU0 j hj]; simp⟩
      · have h1 := h (2 * j - 1) ⟨j - 1, by ring⟩ (by omega)
        rwa [hbd, hU0 (1 - j) (by omega), sub_zero] at h1
    · push Not at hneg
      have hzero : ∀ k, k ≠ 0 → Δ.coeff k = 0 := fun k hk => by
        rcases lt_or_gt_of_ne hk with hk | hk
        · exact hneg k hk
        · rw [← hsymm]
          exact hneg _ (by omega)
      have hone : Δ.coeff 0 = 1 := by
        rw [← hΔ1, eval₂_one_eq_sum, Finsupp.sum_eq_single 0 (fun k _ hk => hzero k hk) (by simp)]
      have hE1 : E = 1 := by
        ext k
        rw [hEcoeff, hDcoeff, HahnSeries.coeff_one]
        split_ifs with hk
        · rw [hk, hone, Int.cast_one]
        · rw [hzero k hk, Int.cast_zero]
      intro j
      refine ⟨N * R.coeff j, ?_⟩
      rw [← mul_one U, ← hE1, hU, hRcoeff]
      push_cast
      ring
  choose v hv using hint
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN
  have hV : (⟨v, U.isPWO_support.mono fun k hk h0 => hk (by
      have := hv k
      rw [h0, mul_zero] at this
      exact_mod_cast this.symm)⟩ : LaurentSeries ℤ) * D = N • R := by
    set V₀ : LaurentSeries ℤ := ⟨v, _⟩
    set ψ : ℤ →ₙ+* ℚ := (Int.castRingHom ℚ : ℤ →ₙ+* ℚ)
    have h1 : (V₀ * D).map ψ = (N : ℚ) • expandAtZero (T 1 - 1) := by
      rw [HahnSeries.map_mul, ← hU, ← smul_mul_assoc]
      congr 1
      · ext j
        exact (hv j).symm
      · ext j
        exact (hEcoeff j).symm
    ext j
    have h2 := congrArg (fun S => HahnSeries.coeff S j) h1
    rw [HahnSeries.coeff_smul, nsmul_eq_mul]
    simp only [HahnSeries.coeff_smul, hRcoeff, smul_eq_mul] at h2
    have h3 : (((V₀ * D).coeff j : ℤ) : ℚ) = N * R.coeff j := h2
    exact_mod_cast h3
  obtain ⟨V, hVD, hVN⟩ := exists_nsmul_of_mul_eq hD hN hV
  have hUV : ∀ j, U.coeff j = V.coeff j := fun j => by
    have h1 : v j = N * V.coeff j := by
      have := congrArg (fun S => HahnSeries.coeff S j) hVN
      rwa [HahnSeries.coeff_smul, nsmul_eq_mul] at this
    refine mul_left_cancel₀ hN' ?_
    rw [hv j, h1]
    push_cast
    rfl
  refine ⟨?_, ?_⟩
  · have hD0 : D ≠ 0 := fun h0 => by
      obtain ⟨k, hk⟩ := hD 2 Nat.prime_two
      simp [h0] at hk
    have hV0 : V ≠ 0 := fun h0 => by
      have := congrArg (fun S => HahnSeries.coeff S 0) hVD
      simp [h0, hR] at this
    have hunit : ∀ k, R.coeff k ≠ 0 → IsUnit (R.coeff k) := fun k hk => by
      rw [hR, HahnSeries.coeff_sub, HahnSeries.coeff_single, HahnSeries.coeff_single] at hk ⊢
      split_ifs at hk ⊢ <;> first | omega | simp
    have hlead := HahnSeries.coeff_mul_order_add_order V D
    have hne := mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.2 hV0)
      (HahnSeries.leadingCoeff_ne_zero.2 hD0)
    rw [← hlead, hVD] at hne
    refine ⟨-D.order, ?_, fun j hj => ?_⟩
    · rw [hsymm, ← hDcoeff, ← HahnSeries.leadingCoeff_eq]
      rw [hVD] at hlead
      exact isUnit_of_mul_isUnit_right (hlead ▸ hunit _ hne)
    · rw [← hsymm]
      exact HahnSeries.coeff_eq_zero_of_lt_order (x := D) (by omega)
  · rintro m ⟨i, rfl⟩
    refine ⟨V.coeff (i + 1) - V.coeff (-i), ?_⟩
    rw [show 2 * i + 1 = 2 * (i + 1) - 1 by ring, hbd, hUV, hUV]
    push_cast
    congr 3
    ring

/-- **Finite coefficients need a monic Alexander polynomial.**  If `½ ∑ f_m (x^{m/2} - x^{-m/2})`,
with all `f_m` in one `2^{-c} q^d ℤ[q, q⁻¹]`, has at `q = e^h` the balanced expansion of
`(x^{1/2} - x^{-1/2}) ∑ P_r(x) Δ(x)^{-(2r+1)} h^r`, then `Δ` is monic up to sign and the doubles of
the coefficients at `h^0` are integers. -/
theorem isUnit_coeff_of_finite_support {Δ : ℤ[T;T⁻¹]} (hΔ : LaurentPolynomial.invert Δ = Δ)
    (hΔ1 : eval₂ (RingHom.id ℤ) 1 Δ = 1) {P : ℕ → ℚ[T;T⁻¹]} (hP : P 0 = 1) {c : ℕ} {d : ℚ}
    {f : ℤ → HahnSeries ℚ ℚ}
    (hf : ∀ m : ℤ, Odd m → 0 < m → IsTwoPowerIntegral c d (f m) ∧ (f m).support.Finite)
    (hexp : ∀ m : ℤ, HasExpExpansion (antisymmetrization f m) fun r => boundaryCoeff Δ P r m) :
    (∃ k, IsUnit (Δ.coeff k) ∧ ∀ j, k < j → Δ.coeff j = 0) ∧
      ∀ m : ℤ, Odd m → ∃ b : ℤ, 2 * boundaryCoeff Δ P 0 m = b := by
  refine isUnit_coeff_of_boundaryCoeff hΔ hΔ1 hP (pow_ne_zero c two_ne_zero) fun m hm hpos => ?_
  obtain ⟨⟨g, hg, hg0⟩, hfin⟩ := hf m hm hpos
  have e : antisymmetrization f m = (1 / 2 : ℚ) • f m := by
    rw [antisymmetrization_eq_ite, if_pos hm, if_pos hpos]
  have hint : ∀ e : ℚ, ∃ b : ℤ, (2 : ℚ) ^ c * (f m).coeff e = b := fun e => by
    by_cases he : (f m).coeff e = 0
    · exact ⟨0, by simp [he]⟩
    · obtain ⟨a, rfl⟩ := hg0 e he
      exact ⟨g.coeff a, by rw [hg]; field_simp⟩
  choose b hb using hint
  refine ⟨∑ e ∈ hfin.toFinset, b e, ?_⟩
  have h1 := expansion_eq_sum (s := hfin.toFinset) (fun x hx => by simpa [e] using hx) (hexp m) 0
  have h2 : boundaryCoeff Δ P 0 m = ∑ x ∈ hfin.toFinset, (1 / 2) * (f m).coeff x := by
    rw [e] at h1
    refine (Rat.cast_injective (α := ℝ) h1).trans (Finset.sum_congr rfl fun x _ => ?_)
    simp
  rw [h2, Int.cast_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← hb]
  push_cast
  ring

end FurtherNotions.GukovManolescu
