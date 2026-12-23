/-
Superpolynomials of torus knots at a = -t^N in every rank that admits the colour.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.BoxValueLead
import Canon.Lemmas.DAHA.TypeA.Stable.IntegralData
import Canon.Lemmas.DAHA.TypeA.Stable.TorusBounds
import Canon.Lemmas.DAHA.TypeA.Stable.ValueBounds
import Canon.Lemmas.DAHA.TypeA.StableNormalised

/-!
# Superpolynomials in every rank

The value of a word of a torus knot at `P_λ` in the rank `n` is a monomial times the value at
`a = t^(n+1)` of one quotient `Q`.  In every rank that admits `λ`, and not only in large ones, this
value starts at the same power of `t`: the summands of the pairing whose partitions have more than
`n + 1` rows vanish there, and each of the others keeps its bound.  So the superpolynomial at
`a = -t^(n+1)` is a polynomial in `q` and `t` with constant term `1`.

## Main results

* `FurtherTheory.hasOrderGE_torusPairing_eval`: the bound of the pairing in a fixed rank.
* `FurtherTheory.exists_superpolynomial_uniform`: the superpolynomial, with the monomials by which
  the values of the words differ from it.
* `FurtherTheory.exists_superpolynomial_every_rank`: the superpolynomial.
-/

noncomputable section

open DAHA.TypeA YoungDiagram LaurentPolynomial

namespace FurtherTheory

section Values

variable {K F : Type*} [Field K] [Field F] {φ ψ : K →+* LaurentSeries F} {c v : Kˣ} {w : Fˣ}

/-- The expansion of the value of an element of `ℤ[q][t, t⁻¹]`, power by power of `t`. -/
theorem map_eval₂_eq_sum (χ : K →+* LaurentSeries F) (x : K) (y : Kˣ)
    (g : LaurentPolynomial (Polynomial ℤ)) :
    χ (LaurentPolynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom K) x) y g) =
      g.coeff.sum fun j a => χ (a.eval₂ (Int.castRingHom K) x) * χ ((y ^ j : Kˣ) : K) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single g, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [single_eq_C_mul_T, eval₂_C_mul_T, map_mul, Polynomial.coe_eval₂RingHom]

/-- The expansion at `t = 0` of a value at `q = c²`, `t = v²`. -/
theorem coeff_right_eval₂ (hv : ψ (v : K) = HahnSeries.single 1 1)
    (hc : ψ (c : K) = HahnSeries.single 0 (w : F)) (g : LaurentPolynomial (Polynomial ℤ)) (j : ℤ) :
    (ψ (LaurentPolynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom K) ((c : K) ^ 2))
      (v ^ 2) g)).coeff (2 * j) = (g.coeff j).eval₂ (Int.castRingHom F) ((w : F) ^ 2) := by
  have hq : ∀ a : Polynomial ℤ, ψ (a.eval₂ (Int.castRingHom K) ((c : K) ^ 2)) =
      HahnSeries.C (a.eval₂ (Int.castRingHom F) ((w : F) ^ 2)) := fun a => by
    rw [Polynomial.hom_eval₂, Polynomial.hom_eval₂, map_pow, map_pow, hc, HahnSeries.C_apply]
    congr 1
    exact RingHom.ext_int _ _
  have ht : ∀ i : ℤ, ψ (((v ^ 2) ^ i : Kˣ) : K) = HahnSeries.single (2 * i) 1 := fun i => by
    rw [← zpow_natCast, ← zpow_mul, Units.val_zpow_eq_zpow_val, map_zpow₀, hv,
      ← RatFunc.single_zpow]
    rfl
  rw [map_eval₂_eq_sum, Finsupp.sum, HahnSeries.coeff_sum, Finset.sum_eq_single j]
  · rw [hq, ht, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, HahnSeries.coeff_single_same,
      smul_eq_mul, mul_one]
  · intro i _ hi
    rw [hq, ht, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
      HahnSeries.coeff_single_of_ne (by omega), smul_zero]
  · intro h
    rw [Finsupp.notMem_support_iff.1 h]
    simp

/-- The expansion at `q = 0` of a value at `q = c²`, `t = v²`. -/
theorem coeff_left_eval₂ (hc : φ (c : K) = HahnSeries.single 1 1)
    (hv : φ (v : K) = HahnSeries.single 0 (w : F)) (g : LaurentPolynomial (Polynomial ℤ)) :
    (φ (LaurentPolynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom K) ((c : K) ^ 2))
      (v ^ 2) g)).coeff 0 = g.coeff.sum fun j a => ((a.coeff 0 : ℤ) : F) * (w : F) ^ (2 * j) := by
  have hq : ∀ a : Polynomial ℤ, (φ (a.eval₂ (Int.castRingHom K) ((c : K) ^ 2))).coeff 0 =
      (a.coeff 0 : ℤ) := fun a => by
    have hz : ∀ z : ℤ, (φ.comp (Int.castRingHom K)) z = HahnSeries.C (z : F) := fun z => by simp
    rw [Polynomial.hom_eval₂, map_pow, hc, Polynomial.eval₂_eq_sum_range, HahnSeries.coeff_sum,
      Finset.sum_eq_single 0]
    · rw [hz, pow_zero, mul_one, HahnSeries.C_apply, HahnSeries.coeff_single_same]
    · intro i _ hi
      rw [hz, HahnSeries.single_pow, HahnSeries.single_pow, HahnSeries.C_mul_eq_smul,
        HahnSeries.coeff_smul, HahnSeries.coeff_single_of_ne (by simpa using hi), smul_zero]
    · simp
  have ht : ∀ i : ℤ, φ (((v ^ 2) ^ i : Kˣ) : K) = HahnSeries.C ((w : F) ^ (2 * i)) := fun i => by
    rw [← zpow_natCast, ← zpow_mul, Units.val_zpow_eq_zpow_val, map_zpow₀, hv,
      ← HahnSeries.C_apply, ← map_zpow₀]
    rfl
  rw [map_eval₂_eq_sum, Finsupp.sum, HahnSeries.coeff_sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ht, mul_comm, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, hq, smul_eq_mul, mul_comm]

/-- **Normalised values lie in `ℤ[q, t]`**: an element of `ℤ[q][t, t⁻¹]` whose value has no
negative powers of `t` and becomes `1` at `q = 0`. -/
theorem exists_qtToLaurent_of_orders (hw : LinearIndependent ℤ fun j : ℤ => (w : F) ^ j)
    (hc : φ (c : K) = HahnSeries.single 1 1) (hv : φ (v : K) = HahnSeries.single 0 (w : F))
    (hv' : ψ (v : K) = HahnSeries.single 1 1) (hc' : ψ (c : K) = HahnSeries.single 0 (w : F))
    {g : LaurentPolynomial (Polynomial ℤ)}
    (ht : HasOrderGE ψ 0 (LaurentPolynomial.eval₂
      (Polynomial.eval₂RingHom (Int.castRingHom K) ((c : K) ^ 2)) (v ^ 2) g))
    (hq : (φ (LaurentPolynomial.eval₂
      (Polynomial.eval₂RingHom (Int.castRingHom K) ((c : K) ^ 2)) (v ^ 2) g)).coeff 0 = 1) :
    ∃ p, MvPolynomial.coeff 0 p = 1 ∧ qtToLaurent p = g := by
  obtain ⟨p, hp⟩ := exists_qtToLaurent_eq (g := g) fun j hj => by
    have h := coeff_right_eval₂ hv' hc' g j
    rw [ht _ (by omega), Polynomial.eval₂_eq_sum_range] at h
    have hli := hw.comp (fun i : ℕ => 2 * (i : ℤ)) fun a b hab => by simpa using hab
    refine Polynomial.ext fun i => ?_
    by_cases hi : i ∈ Finset.range ((g.coeff j).natDegree + 1)
    · refine linearIndependent_iff'.1 hli _ (fun i => (g.coeff j).coeff i) ?_ i hi
      rw [h]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [zsmul_eq_mul, zpow_mul, zpow_natCast]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hi), Polynomial.coeff_zero]
  refine ⟨p, ?_, hp⟩
  have hli := hw.comp (fun i : ℤ => 2 * i) fun a b hab => by simpa using hab
  rw [← coeff_qtToLaurent_zero, hp]
  have h := coeff_left_eval₂ hc hv g
  rw [hq] at h
  have h1 : g.coeff.mapRange (fun a : Polynomial ℤ => a.coeff 0) (Polynomial.coeff_zero 0) =
      Finsupp.single 0 1 := by
    refine hli ?_
    rw [Finsupp.linearCombination_single, Finsupp.linearCombination_apply]
    refine (Finsupp.sum_mapRange_index (h := fun i (z : ℤ) => z • (w : F) ^ (2 * i))
      fun i => zero_smul ℤ _).trans ?_
    simpa [zsmul_eq_mul] using h.symm
  simpa using congrArg (fun f => f 0) h1

end Values

/-- The product over the boxes vanishes at `a = t^(n+1)` for a partition with more than `n + 1`
rows. -/
theorem eval_boxValue_eq_zero {K : Type*} [Field K] (q v : Kˣ) {κ : YoungDiagram} {n : ℕ}
    (h : n + 1 < κ.colLen 0) : (boxValue q v κ).eval (((v : K) ^ 2) ^ (n + 1)) = 0 := by
  rw [boxValue, Polynomial.eval_prod]
  refine Finset.prod_eq_zero (i := (n + 1, 0))
    ((YoungDiagram.mem_cells _).2 (YoungDiagram.mem_iff_lt_colLen.2 h)) ?_
  simp

/-- The value of the Macdonald polynomial of the empty partition is `1`. -/
theorem value_bot_right {K : Type*} [Field K] {c v : Kˣ} (hgen : IndependentParameters (c ^ 2) v)
    (D : MacdonaldData c v) (κ : YoungDiagram) : D.value κ ⊥ = 1 := by
  refine eq_of_eval_rank_eq hgen (κ.colLen 0) fun n hn => ?_
  rw [← D.value_eq κ ⊥ n (by omega) (by rw [colLen_bot]; omega), D.poly_bot, map_one,
    Polynomial.eval_one]

variable {r v : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ}
  (hr : (r : FractionRing (MvPolynomial (Fin 2) ℚ)) =
    algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 0))
  (hv : (v : FractionRing (MvPolynomial (Fin 2) ℚ)) =
    algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 1))
  (D : MacdonaldData r v)
  (hJ : ∀ ν, ∃ J : Family (FractionRing (MvPolynomial (Fin 2) ℚ)),
    IsStable (Subring.closure {(((r ^ 2)⁻¹ : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ) :
      FractionRing (MvPolynomial (Fin 2) ℚ)), (v : FractionRing (MvPolynomial (Fin 2) ℚ)) ^ 2})
      v (ν.colLen 0) 0 J ∧
      ∀ n, ν.colLen 0 ≤ n + 1 → boxNorm (r ^ 2) v ν • D.poly ν n = J n)
include hr hv hJ

/-- The value of `P_κ` at `t^(-ρ)` in a rank that admits `κ` starts at `t^(n(κ))`, with the
coefficient `1`. -/
theorem hasOrderGE_value_eval {κ : YoungDiagram} {n : ℕ} (h : κ.colLen 0 ≤ n + 1) :
    HasOrderGE rightOrderHom (2 * (rowMoment κ : ℤ)) ((D.value ⊥ κ).eval
        (((v : FractionRing (MvPolynomial (Fin 2) ℚ)) ^ 2) ^ (n + 1))) ∧
      (rightOrderHom ((D.value ⊥ κ).eval
        (((v : FractionRing (MvPolynomial (Fin 2) ℚ)) ^ 2) ^ (n + 1)))).coeff
          (2 * (rowMoment κ : ℤ)) = 1 := by
  have hreg : ∀ b, HasOrderGE rightOrderHom 0 ((D.poly κ n).coeff b) := fun b =>
    hasOrderGE_right_of_mem_closure hr hv le_rfl (coeff_mul_boxNorm_mem D hJ κ n b h)
  have hP := D.isMacdonald κ n h
  rw [← D.value_eq ⊥ κ n (by rw [colLen_bot]; omega) h]
  refine ⟨hasOrderGE_right_rowEval hr hv h hP.triangular hreg, ?_⟩
  rw [coeff_right_rowEval hr hv h hP.triangular hP.monic hreg, rowDot_bot_left]
  simp

/-- **The bound of the pairing in a fixed rank**: at `a = t^(n+1)` the pairing of `(m, k)` at the
empty partitions starts at `t^((m + k) n(λ))`. -/
theorem hasOrderGE_torusPairing_eval
    (hval : ∀ ν, D.value ⊥ ν =
      Polynomial.C (boxNorm (r ^ 2) v ν)⁻¹ * boxValue (r ^ 2) v ν)
    {w : (RatFunc ℚ)ˣ} (hw : Function.Injective fun z : ℤ => w ^ z)
    (hT : D.ValueBoundsT rightOrderHom w) {lam : YoungDiagram} {m k : ℕ}
    (htb : D.TBound rightOrderHom lam m k)
    {θ : YoungDiagram →₀ FractionRing (MvPolynomial (Fin 2) ℚ)}
    (hθ : D.IsTorusExpansion lam m k ⊥ θ) (n : ℕ) :
    HasOrderGE rightOrderHom (2 * ((m + k : ℤ) * rowMoment lam)) ((D.torusPairing θ ⊥).eval
      (((v : FractionRing (MvPolynomial (Fin 2) ℚ)) ^ 2) ^ (n + 1))) := by
  have hgen := independentParameters_sq_variables hr hv
  rw [MacdonaldData.torusPairing, Finsupp.sum, Polynomial.eval_finsetSum]
  refine HasOrderGE.sum fun κ _ => ?_
  rw [value_bot_right hgen D κ, one_mul, Polynomial.eval_mul, Polynomial.eval_C]
  rcases le_or_gt (κ.colLen 0) (n + 1) with h | h
  · refine ((D.hasOrderGE_of_tBound hT hw htb hθ κ).mul
      (hasOrderGE_value_eval hr hv D hJ h).1).mono (le_of_eq ?_)
    rw [rowMoment_bot]
    push_cast
    ring
  · rw [hval, Polynomial.eval_mul, eval_boxValue_eq_zero _ _ h, mul_zero, mul_zero]
    exact hasOrderGE_zero _ _

/-- The quotient whose values at `a = t^(n+1)` are the values of the words of a torus knot up to
powers of `t`, with its bounds at `q = 0` and at `t = 0`. -/
theorem exists_jonesQuotient (hval : ∀ ν, D.value ⊥ ν =
      Polynomial.C (boxNorm (r ^ 2) v ν)⁻¹ * boxValue (r ^ 2) v ν)
    {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (hcop : m.Coprime k) (lam : YoungDiagram) :
    let K := FractionRing (MvPolynomial (Fin 2) ℚ)
    let w : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
    ∃ (Q : Polynomial K) (σ M : ℤ) (L : ℕ),
      (∀ i, Q.coeff i * ((r ^ (-σ) : Kˣ) : K) ∈ parameterRing (r ^ 2) v) ∧
      (∀ i, HasOrderGE leftOrderHom (-M) (Q.coeff i)) ∧
      seriesPart leftOrderHom (-M) Q = Polynomial.C ((w : RatFunc ℚ) ^ (2 * L)) ∧
      HasOrderGE rightOrderHom (2 * (L : ℤ)) (Q.coeff 0) ∧
      ∀ n, lam.colLen 0 ≤ n + 1 →
        HasOrderGE rightOrderHom (2 * (L : ℤ)) (Q.eval (((v : K) ^ 2) ^ (n + 1))) ∧
        evalRho v (D.poly lam n) ≠ 0 ∧ ∀ g : FreeGroup (Fin 2),
          (modularImage g).1 0 0 = (m : ℤ) → (modularImage g).1 1 0 = (k : ℤ) →
            evaluation n (r ^ 2) v (tauWord n r v g (ofLaurent (D.poly lam n))) /
              evalRho v (D.poly lam n) =
                ((v ^ (-((n : ℤ) * ((m + k - 1) * lam.card))) : Kˣ) : K) *
                  Q.eval (((v : K) ^ 2) ^ (n + 1)) := by
  intro K w
  have hgen := independentParameters_sq_variables hr hv
  have hl : ∀ a b : ℤ, leftOrderHom ((r ^ a * v ^ b : Kˣ) : K) =
      HahnSeries.single a ((w : RatFunc ℚ) ^ b) := leftOrderHom_monomial hr hv
  have hR : ∀ a b : ℤ, rightOrderHom ((r ^ a * v ^ b : Kˣ) : K) =
      HahnSeries.single b ((w : RatFunc ℚ) ^ a) := rightOrderHom_monomial hr hv
  have hc : leftOrderHom (r : K) = HahnSeries.single 1 1 := by simpa using hl 1 0
  have hv₁ : leftOrderHom (v : K) = HahnSeries.single 0 (w : RatFunc ℚ) := by simpa using hl 0 1
  have hv₂ : rightOrderHom (v : K) = HahnSeries.single 1 1 := by simpa using hR 0 1
  have hc₂ : rightOrderHom (r : K) = HahnSeries.single 0 (w : RatFunc ℚ) := by simpa using hR 1 0
  have hw : Function.Injective fun z : ℤ => w ^ z := fun a b h =>
    linearIndependent_zpow_X.injective (by simpa [w] using congrArg Units.val h)
  have hQ := valueBoundsQ_variables hr hv D hJ
    (fun ν => by rw [hval ν]; exact seriesPart_normalizedBoxValue_ne_zero hc hv₁ hw ν)
    (fun ν b hb => by rw [hval, hval]; exact seriesPart_normalizedBoxValue_scaleRows hc hv₁ hw ν hb)
  have hT := valueBoundsT_variables hr hv D hJ
  -- the bounds along the torus words
  have hex : ∀ m k, 0 < m → m.Coprime k → ∀ ν, ∃ θ, D.IsTorusExpansion lam m k ν θ :=
    fun m k hm hcop ν => D.exists_torusExpansion lam hm hcop ν
  have hqb : ∀ {m k : ℕ}, 0 < m → m.Coprime k → D.QBound leftOrderHom lam m k := fun hm hcop =>
    D.qBound hgen lam hex leftOrderHom (D.qBound_base hgen hQ)
      (fun _ _ _ _ _ hq hθ μ i => D.qBound_twist hgen hc hv₁ hQ hq hθ μ i) hm hcop
  have hql : D.QLead leftOrderHom w lam m k := by
    refine D.qLead hgen lam hex leftOrderHom w (D.qLead_base hQ fun ν θ hθ μ => ?_)
      (fun m k a b θ hm hcop hl hθ => D.qLead_twist hc hv₁ hQ hm b hθ
        (D.rowsLE_of_qBound hgen hQ (hqb hm hcop) hθ)
        (D.coeff_of_qBound hgen hQ (hqb hm hcop) hθ) hl) hm hcop
    obtain ⟨θ₁, hθ₁, h₁⟩ := D.exists_torusExpansion_base hgen lam ν
    rw [D.torusPairing_congr hgen Nat.one_pos (Nat.coprime_one_left 0) hθ hθ₁, h₁]
  have htb : D.TBound rightOrderHom lam m k :=
    D.tBound hgen lam hex rightOrderHom (D.tBound_base hgen hT)
      (fun _ _ _ _ hm hcop hb hθ μ => D.tBound_twist hv₂ hc₂ hT hw hb hθ
        (D.rowsLE_of_qBound hgen hQ (hqb hm hcop) hθ) μ) hm hcop
  obtain ⟨θ, Q, hθ, hQe, hord, hlead, hordT⟩ :=
    D.exists_torusPairing_quotient hgen lam hQ hT hm hk hcop (hqb hm hcop) hql htb
  -- the coefficients are integral
  obtain ⟨J, hJs, hJD⟩ := hJ lam
  set A := Subring.closure {(((r ^ 2)⁻¹ : Kˣ) : K), (v : K) ^ 2}
  have hA : A ≤ parameterRing (r ^ 2) v := Subring.closure_le.2 (by
    rintro x (rfl | rfl)
    · exact Subring.subset_closure (by simp)
    · exact Subring.subset_closure (by simp))
  have hb := boxNorm_ne_zero hgen lam
  obtain ⟨R, σ, hRA, hRv⟩ := exists_rankPolynomial_evaluation (c := r) (v := v) (J := J)
    (d := lam.card) (A := A) (Subring.subset_closure (by simp)) (Subring.subset_closure (by simp))
    hJs (fun n hn => by
      rw [← hJD n hn]
      exact Submodule.smul_mem _ _ (D.degree lam n hn))
    (fun n hn i => by
      rw [← hJD n hn, map_smul, (D.isMacdonald lam n hn).symmetric]) hm hcop
  obtain ⟨hPR, hJones⟩ := D.jonesValue_eq hgen hm hcop hθ hQe
    (R := Polynomial.C ((boxNorm (r ^ 2) v lam)⁻¹ * ((r ^ σ : Kˣ) : K)) * R) fun n hn g h0 h1 => by
      have h := hRv n hn g h0 h1
      rw [← hJD n hn, map_smul, map_smul, map_smul, smul_eq_mul] at h
      rw [Polynomial.eval_mul, Polynomial.eval_C]
      field_simp
      linear_combination h
  have hbox : Q * boxValue (r ^ 2) v lam = Polynomial.C ((r ^ σ : Kˣ) : K) * R := by
    rw [hQe, hval, map_mul] at hPR
    refine mul_left_cancel₀ (Polynomial.C_ne_zero.2 (inv_ne_zero hb)) ?_
    rw [← mul_assoc, ← mul_assoc, mul_right_comm, hPR]
  have hint : ∀ i, Q.coeff i * ((r ^ (-σ) : Kˣ) : K) ∈ parameterRing (r ^ 2) v :=
    coeff_mem_of_mul_boxValue_eq lam hbox fun i => by
      rw [Polynomial.coeff_C_mul, mul_right_comm, ← Units.val_mul, ← zpow_add, add_neg_cancel,
        zpow_zero, Units.val_one, one_mul]
      exact hA (hRA i)
  have hL : 2 * ((m : ℤ) + k - 1) * rowMoment lam =
      2 * (((m + k - 1) * rowMoment lam : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast
    ring
  refine ⟨Q, σ, _, (m + k - 1) * rowMoment lam, hint, hord, hlead, hL ▸ hordT, fun n hn => ?_⟩
  have hne : evalRho v (D.poly lam n) ≠ 0 := by
    rw [D.evalRho_poly hn, hval, Polynomial.eval_mul, Polynomial.eval_C]
    exact mul_ne_zero (Units.ne_zero _)
      (mul_ne_zero (inv_ne_zero hb) (boxValue_eval_ne_zero hgen lam hn))
  refine ⟨?_, hne, hJones n hn hne⟩
  -- the quotient in the rank `n`
  obtain ⟨h1, h2⟩ := hasOrderGE_value_eval hr hv D hJ hn
  have h3 := hasOrderGE_torusPairing_eval hr hv D hJ hval hw hT htb hθ n
  rw [hQe, Polynomial.eval_mul] at h3
  have h0 : (D.value ⊥ lam).eval (((v : K) ^ 2) ^ (n + 1)) ≠ 0 := fun e => by simp [e] at h2
  have h4 := (h1.inv (by rw [h2]; exact one_ne_zero)).1.mul h3
  rw [inv_mul_cancel_left₀ h0] at h4
  refine h4.mono (le_of_eq ?_)
  rw [← hL]
  ring

omit hJ in
/-- **The superpolynomial in every rank**: for every colour there is a polynomial in `a` over
`ℤ[q][t, t⁻¹]` that becomes at `a = -t^(n+1)`, in every rank `n` that admits the colour, a
polynomial in `q` and `t` of constant term `1`, and the values of the words of the torus knot are
monomials times it; these change with the rank by a power of `v^n` alone. -/
theorem exists_superpolynomial_uniform {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hcop : m.Coprime k) (μ : YoungDiagram) :
    let K := FractionRing (MvPolynomial (Fin 2) ℚ)
    ∃ (HD : Polynomial (LaurentPolynomial (Polynomial ℤ))) (J : ℕ → MvPolynomial (Fin 2) ℤ)
      (c d : ℤ),
      (((HD.coeff 0).coeff 0).coeff 0 = 1 ∧ ∀ j : ℤ, j < 0 → (HD.coeff 0).coeff j = 0) ∧
      ∀ n, μ.colLen 0 ≤ n + 1 →
        MvPolynomial.coeff 0 (J n) = 1 ∧ HD.eval (-T ((n : ℤ) + 1)) = qtToLaurent (J n) ∧
        (∃! P, IsMacdonaldPolynomial (n := n) (r ^ 2) v μ P) ∧
        ∀ P, IsMacdonaldPolynomial (n := n) (r ^ 2) v μ P →
          evalRho v P ≠ 0 ∧ ∀ g : FreeGroup (Fin 2),
            (modularImage g).1 0 0 = (m : ℤ) → (modularImage g).1 1 0 = (k : ℤ) →
              evaluation n (r ^ 2) v (tauWord n r v g (ofLaurent P)) / evalRho v P =
                ((r ^ c * v ^ (d - n * ((m + k - 1) * μ.card)) : Kˣ) : K) *
                  MvPolynomial.eval₂ (Int.castRingHom K) ![(r : K) ^ 2, (v : K) ^ 2] (J n) := by
  intro K
  have hgen := independentParameters_sq_variables hr hv
  obtain ⟨D, hJ, hval⟩ := exists_integral_macdonaldData hgen
  set w : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
  have hl : ∀ a b : ℤ, leftOrderHom ((r ^ a * v ^ b : Kˣ) : K) =
      HahnSeries.single a ((w : RatFunc ℚ) ^ b) := leftOrderHom_monomial hr hv
  have hR : ∀ a b : ℤ, rightOrderHom ((r ^ a * v ^ b : Kˣ) : K) =
      HahnSeries.single b ((w : RatFunc ℚ) ^ a) := rightOrderHom_monomial hr hv
  have hc : leftOrderHom (r : K) = HahnSeries.single 1 1 := by simpa using hl 1 0
  have hv₁ : leftOrderHom (v : K) = HahnSeries.single 0 (w : RatFunc ℚ) := by simpa using hl 0 1
  have hv₂ : rightOrderHom (v : K) = HahnSeries.single 1 1 := by simpa using hR 0 1
  have hc₂ : rightOrderHom (r : K) = HahnSeries.single 0 (w : RatFunc ℚ) := by simpa using hR 1 0
  have hlin : LinearIndependent ℤ fun j : ℤ => (w : RatFunc ℚ) ^ j := linearIndependent_zpow_X
  obtain ⟨Q, σ, M, L, hint, hord, hlead, hordT, hQ⟩ :=
    exists_jonesQuotient hr hv D hJ hval hm hk hcop μ
  obtain ⟨HD₀, HD₁, e, h1, heval⟩ :=
    exists_superpolynomial_of_bounds hlin hc hv₁ hv₂ hc₂ hint hord hlead hordT
  obtain ⟨HD, hHD, hHDe⟩ := exists_normalised_stable HD₀ HD₁ e h1
  -- the value of the superpolynomial at `a = -t^(n+1)` is the normalised quotient
  have key : ∀ n : ℕ, LaurentPolynomial.eval₂
      (Polynomial.eval₂RingHom (Int.castRingHom K) ((r : K) ^ 2)) (v ^ 2)
        (HD.eval (-T ((n : ℤ) + 1))) =
      ((r ^ M * v ^ (2 * -(L : ℤ)) : Kˣ) : K) * Q.eval (((v : K) ^ 2) ^ (n + 1)) := fun n => by
    rw [heval, ← eval₂_neg_pow, hHDe, Units.val_pow_eq_pow_val]
  have hp : ∀ n, ∃ p : MvPolynomial (Fin 2) ℤ, μ.colLen 0 ≤ n + 1 →
      MvPolynomial.coeff 0 p = 1 ∧ qtToLaurent p = HD.eval (-T ((n : ℤ) + 1)) := fun n => by
    by_cases hn : μ.colLen 0 ≤ n + 1
    swap
    · exact ⟨0, fun h => absurd h hn⟩
    obtain ⟨p, hp⟩ := exists_qtToLaurent_of_orders hlin hc hv₁ hv₂ hc₂
      (g := HD.eval (-T ((n : ℤ) + 1))) (by
        rw [key]
        exact ((hasOrderGE_of_eq_single (hR M (2 * -(L : ℤ)))).mul (hQ n hn).1).mono (by omega)) (by
        obtain ⟨ht, -⟩ := leftOrderHom_sq hr hv
        have hval : HasOrderGE leftOrderHom (-M) (Q.eval (((v : K) ^ 2) ^ (n + 1))) :=
          fun j hj => by
            rw [coeff_eval_pow ht]
            exact Finset.sum_eq_zero fun i _ => by rw [hord i j hj, zero_mul]
        have h := coeff_mul_of_hasOrderGE (hasOrderGE_of_eq_single (hl M (2 * -(L : ℤ)))) hval
        rw [add_neg_cancel, hl, HahnSeries.coeff_single_same, coeff_eval_pow ht,
          Finset.sum_eq_single 0, ← coeff_seriesPart, hlead, Polynomial.coeff_C_zero, pow_zero,
          mul_one] at h
        · rw [key, h, ← zpow_natCast, ← zpow_add₀ w.ne_zero]
          rw [show (2 * -(L : ℤ)) + ((2 * L : ℕ) : ℤ) = 0 by push_cast; ring, zpow_zero]
        · intro i _ hi
          rw [← coeff_seriesPart, hlead, Polynomial.coeff_C_of_ne_zero hi, zero_mul]
        · simp)
    exact ⟨p, fun _ => hp⟩
  choose J hJn using hp
  refine ⟨HD, J, -M, 2 * L, hHD, fun n hn => ⟨(hJn n hn).1, (hJn n hn).2.symm, ⟨D.poly μ n,
    D.isMacdonald μ n hn, fun P hP => hP.unique hgen (D.isMacdonald μ n hn)⟩, fun P hP => ?_⟩⟩
  rw [hP.unique hgen (D.isMacdonald μ n hn)]
  obtain ⟨-, hne, hJones⟩ := hQ n hn
  refine ⟨hne, fun g h0 h1 => ?_⟩
  have h := key n
  rw [← (hJn n hn).2, eval₂_qtToLaurent, Units.val_pow_eq_pow_val] at h
  rw [hJones g h0 h1, h, ← mul_assoc _ _ (Polynomial.eval _ Q), ← Units.val_mul,
    mul_mul_mul_comm, ← zpow_add, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
  congr 3
  ring

omit hJ in
/-- The superpolynomial with monomials in each rank. -/
theorem exists_superpolynomial_every_rank {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hcop : m.Coprime k) (μ : YoungDiagram) :
    let K := FractionRing (MvPolynomial (Fin 2) ℚ)
    ∃ (HD : Polynomial (LaurentPolynomial (Polynomial ℤ))) (J : ℕ → MvPolynomial (Fin 2) ℤ),
      (((HD.coeff 0).coeff 0).coeff 0 = 1 ∧ ∀ j : ℤ, j < 0 → (HD.coeff 0).coeff j = 0) ∧
      ∀ n, μ.colLen 0 ≤ n + 1 →
        MvPolynomial.coeff 0 (J n) = 1 ∧ HD.eval (-T ((n : ℤ) + 1)) = qtToLaurent (J n) ∧
        (∃! P, IsMacdonaldPolynomial (n := n) (r ^ 2) v μ P) ∧
        ∀ P, IsMacdonaldPolynomial (n := n) (r ^ 2) v μ P →
          evalRho v P ≠ 0 ∧ ∃ c d : ℤ, ∀ g : FreeGroup (Fin 2),
            (modularImage g).1 0 0 = (m : ℤ) → (modularImage g).1 1 0 = (k : ℤ) →
              evaluation n (r ^ 2) v (tauWord n r v g (ofLaurent P)) / evalRho v P =
                ((r ^ c * v ^ d : Kˣ) : K) * MvPolynomial.eval₂ (Int.castRingHom K)
                  ![(r : K) ^ 2, (v : K) ^ 2] (J n) := by
  obtain ⟨HD, J, c, d, h0, h⟩ := exists_superpolynomial_uniform hr hv hm hk hcop μ
  exact ⟨HD, J, h0, fun n hn => ⟨(h n hn).1, (h n hn).2.1, (h n hn).2.2.1, fun P hP =>
    ⟨((h n hn).2.2.2 P hP).1, c, _, ((h n hn).2.2.2 P hP).2⟩⟩⟩

end FurtherTheory
