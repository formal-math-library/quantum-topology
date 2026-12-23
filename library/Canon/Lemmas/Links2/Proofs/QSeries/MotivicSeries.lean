import Canon.Lemmas.QuiverSeries.Fields

/-!
# The motivic series of a quiver and its functional equations

The proof of Efimov's theorem describes the motivic series of a symmetric quiver by its constant
term and one functional equation at each vertex.

## Main results

* `Published2.Links.QSeries.isMotivic_iff`: over every field that contains `ℚ(q)`, the equations for
  an integer matrix `C` have a solution exactly when `C` is symmetric, and the only solution is the
  official motivic series with its variables divided by `q`.
-/

noncomputable section

namespace Published2.Links.QSeries

open KnotsQuivers MvPowerSeries QuiverSeries

variable {σ K : Type*} [Fintype σ] [DecidableEq σ] [Field K] {q : Kˣ} {C : σ → σ → ℤ}
  {P P' : MvPowerSeries σ K}

/-- The recursion for the coefficients of a series that satisfies the functional equations. -/
theorem coeff_add_single (h : IsMotivic q C P) (d : σ →₀ ℕ) (i : σ) :
    (1 - (q : K) ^ (2 * (d i + 1))) * coeff (d + Finsupp.single i 1) P =
      (((-q) ^ C i i * q ^ (2 * pairing (C i) d) : Kˣ) : K) * coeff d P := by
  have h1 := congrArg (coeff (d + Finsupp.single i 1)) (h.single i)
  have h2 : (2 * pairing (Pi.single i 1 : σ → ℤ) (d + Finsupp.single i 1) : ℤ) =
      ((2 * (d i + 1) : ℕ) : ℤ) := by simp [pairing, Pi.single_apply]
  rw [map_sub, coeff_shift, h2, zpow_natCast, Units.val_pow_eq_pow_val, mul_assoc,
    coeff_C_mul, X_def, coeff_monomial_mul, if_pos le_add_self, add_tsub_cancel_right, one_mul,
    coeff_shift] at h1
  rw [sub_mul, one_mul, h1, Units.val_mul, mul_assoc]

/-- If `q` is not a root of unity, then the functional equations have at most one solution. -/
theorem eq_of_isMotivic (hq : ∀ n : ℕ, n ≠ 0 → (q : K) ^ n ≠ 1) (h : IsMotivic q C P)
    (h' : IsMotivic q C P') : P = P' := by
  refine MvPowerSeries.ext fun d => ?_
  induction hn : d.degree generalizing d with
  | zero =>
    rw [Finsupp.degree_eq_zero_iff] at hn
    rw [hn, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, h.constantCoeff,
      h'.constantCoeff]
  | succ n ih =>
    obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
      by_contra hd
      push Not at hd
      rw [(Finsupp.ext hd : d = 0), map_zero] at hn
      omega
    obtain ⟨e, rfl⟩ : ∃ e, d = e + Finsupp.single i 1 :=
      ⟨_, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))).symm⟩
    have he : e.degree = n := by
      rw [map_add, Finsupp.degree_single] at hn
      omega
    refine mul_left_cancel₀ (sub_ne_zero.2 (hq (2 * (e i + 1)) (by omega)).symm) ?_
    rw [coeff_add_single h, coeff_add_single h', ih e he]

/-- If `q` is not a root of unity and the functional equations have a solution, then the matrix is
symmetric. -/
theorem apply_comm_of_isMotivic (hq : ∀ n : ℕ, n ≠ 0 → (q : K) ^ n ≠ 1) (h : IsMotivic q C P)
    (i j : σ) : C i j = C j i := by
  rcases eq_or_ne i j with rfl | hij
  · rfl
  have key : ∀ i j, i ≠ j → (1 - (q : K) ^ 2) * ((1 - (q : K) ^ 2) *
      coeff (Finsupp.single j 1 + Finsupp.single i 1) P) =
        (((-q) ^ C i i * (-q) ^ C j j * q ^ (2 * C i j) : Kˣ) : K) := by
    intro i j hij
    have h1 := coeff_add_single h (Finsupp.single j 1) i
    have h2 := coeff_add_single h 0 j
    have h3 : pairing (C i) (Finsupp.single j 1) = C i j := by
      simp [pairing, Finsupp.single_apply]
    have h4 : pairing (C j) 0 = 0 := by simp [pairing]
    rw [Finsupp.single_eq_of_ne hij, h3] at h1
    rw [h4, coeff_zero_eq_constantCoeff_apply, h.constantCoeff] at h2
    simp only [Finsupp.coe_zero, Pi.zero_apply, zero_add, mul_one, mul_zero, zpow_zero] at h1 h2
    rw [h1, mul_left_comm, h2, ← Units.val_mul]
    exact congrArg _ (mul_right_comm _ _ _)
  have hinj : Function.Injective fun n : ℤ => q ^ n :=
    injective_zpow_iff_not_isOfFinOrder.2 fun hfin => by
      obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
      exact hq n hn.ne' (by rw [← Units.val_pow_eq_pow_val, e, Units.val_one])
  have h1 := key i j hij
  rw [add_comm (Finsupp.single j 1), key j i hij.symm, mul_comm ((-q) ^ C i i)] at h1
  exact (mul_left_cancel₀ two_ne_zero (hinj (mul_left_cancel (Units.ext h1)))).symm

/-- **The functional equations describe the motivic series.** Let `f` be an embedding of `ℚ(q)` into
a field `K` and let `C` be a square integer matrix. A power series over `K` satisfies the functional
equations `QuiverSeries.IsMotivic` for the parameter `f q` exactly when `C` is symmetric and the
series is the official motivic series of `C` with every variable `x` replaced by `x / q`. -/
theorem isMotivic_iff (f : RatFunc ℚ →+* K) {C : Matrix σ σ ℤ} {P : MvPowerSeries σ K} :
    IsMotivic (Units.map f ratFuncX) (fun i j => C i j) P ↔
      C.IsSymm ∧ P = map f (rescale (fun _ => RatFunc.X⁻¹) (motivicSeries C)) := by
  have hq : ∀ n : ℕ, n ≠ 0 → ((Units.map f ratFuncX : Kˣ) : K) ^ n ≠ 1 := fun n hn h =>
    pow_ne_one_of_injective evalAt_ratFuncX_injective hn
      (f.injective ((map_pow f _ n).trans (h.trans (map_one f).symm)))
  have h0 : C.IsSymm → IsMotivic (Units.map f ratFuncX) (fun i j => C i j)
      (map f (rescale (fun _ => RatFunc.X⁻¹) (motivicSeries C))) := fun hC => by
    have h := isMotivic_motivicSeries hC
    refine ⟨by rw [constantCoeff_map, h.constantCoeff, map_one], fun i => ?_⟩
    rw [← map_shift, ← map_shift, ← map_sub, h.single i, map_mul, map_mul, map_C, map_X,
      Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, map_zpow₀, Units.val_neg, map_neg]
    rfl
  refine ⟨fun h => ?_, fun ⟨hC, hP⟩ => hP ▸ h0 hC⟩
  have hC : C.IsSymm := Matrix.IsSymm.ext fun i j => (apply_comm_of_isMotivic hq h i j).symm
  exact ⟨hC, eq_of_isMotivic hq h (h0 hC)⟩

end Published2.Links.QSeries
