/-
The common numerators of the Verma-type and the inverted state sum.
-/
import Canon.Lemmas.HomogeneousBraid.Assembly
import Canon.Lemmas.HomogeneousBraid.JetFunctional

/-!
# The two state sums share their numerators

By MacMahon's theorem the inverted classical sum with parameters inverts, up to one sign, the
same determinant as the Verma-type one.  Hence the coefficient of every power of `Q - 1` of both
sums, times the power of `det (1 - cutMatrix)`, tends to the same numerator up to that sign.

* `HomogeneousBraid.det_one_sub_pivotMatrix_jetData`: the determinant of the pivoted system.
* `HomogeneousBraid.exists_hasCommonNumerators`: the conclusion, for a braid word with a knot
  closure and one sign in every column.

Lemma-level file: no notion of the library is defined here.
-/

open MvPolynomial MelvinMorton MelvinMorton.Signed

namespace HomogeneousBraid

variable {ι : Type*} [DecidableEq ι] [Fintype ι] (w : List (Crossing ι)) (n : ℕ)

omit [Fintype ι] in
/-- The classical value of the first parameter of a crossing of a word. -/
theorem twist_rev {A : Type*} [CommRing A] (t : Aˣ) (u : Fin w.length) :
    twist t w (Sum.inl ((u.rev : ℕ), 0)) = 1 - (w.get u).tau t := by
  induction w with
  | nil => exact u.elim0
  | cons c w ih =>
    induction u using Fin.cases with
    | zero => simpa using twist_cons_self t c w
    | succ v =>
      rw [Fin.rev_succ, Fin.val_castSucc, twist_cons_of_lt t c w (Fin.is_lt _), ih]
      rfl

omit [Fintype ι] in
/-- A product of matrices in a chain, the first factor split off on the right. -/
theorem chainProd_succ' {R : Type*} [CommRing R] [Fintype ι] (M : ℕ → Matrix ι ι R) (k : ℕ) :
    Matrix.chainProd M (k + 1) = Matrix.chainProd (fun u => M (u + 1)) k * M 0 := by
  induction k with
  | zero => simp [Matrix.chainProd]
  | succ k ih => rw [Matrix.chainProd, ih, Matrix.chainProd, Matrix.mul_assoc]

/-- The matrix of a word as a product of a chain. -/
theorem chainProd_eq_wordMatrixIdx {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S)
    (Mc : ℕ → Crossing ι → Matrix ι ι R) (M : ℕ → Matrix ι ι S)
    (h : ∀ u : Fin w.length, M u = (Mc (u.rev : ℕ) (w.get u)).map g) :
    Matrix.chainProd M w.length = (wordMatrixIdx Mc w).map g := by
  induction w generalizing M with
  | nil => simp [Matrix.chainProd, wordMatrixIdx]
  | cons c w ih =>
    rw [List.length_cons, chainProd_succ', wordMatrixIdx, Matrix.map_mul,
      ih (fun u => M (u + 1)) fun u => ?_]
    · congr 1
      simpa using h 0
    · simpa using h u.succ

omit [Fintype ι] in
/-- The matrix of a crossing of slice data in the form of `MelvinMorton.pmatrix`. -/
theorem crossingMatrix_eq {R : Type*} [CommRing R] [Fintype ι] {T : ℕ}
    (c : Fin T → Crossing ι) (D : SliceData R ι T) (u : Fin T) :
    crossingMatrix c D u = Matrix.diagonal (fun j => if j = (c u).tgt then D.δ u else 1) *
      elemMatrix (c u).src (c u).tgt (D.α u) (D.β u) := by
  ext p q
  have hne := (c u).ne
  simp only [crossingMatrix, Matrix.of_apply, Matrix.diagonal_mul, elemMatrix, stdRow,
    Crossing.src, Crossing.tgt]
  rcases Bool.eq_false_or_eq_true (c u).pos with hp | hp <;>
    by_cases h1 : p = (c u).left <;> by_cases h2 : p = (c u).right <;>
    by_cases h3 : q = (c u).left <;> by_cases h4 : q = (c u).right <;>
    simp_all [Pi.single_apply, hne.symm] <;> simp [eq_comm]

/-- The coefficients `ℚ⟦t⟧` in the truncated parameters. -/
noncomputable abbrev jetCoeff : PowerSeries ℚ →+* JetRing w n :=
  (jetMap w n).comp ((intJetMk w n).comp C)

/-- A polynomial in the parameters over the Laurent polynomials in the truncated parameters. -/
noncomputable abbrev jetPoly :
    MvPolynomial (MelvinMorton.Param ι) (LaurentPolynomial ℚ) →+* JetRing w n :=
  (Ideal.Quotient.mk _).comp (MvPolynomial.map expandAtZero)

omit [DecidableEq ι] [Fintype ι] in
/-- `tRat` expands to `tUnit`. -/
theorem map_tRat_expandAtZero :
    Units.map (expandAtZero : LaurentPolynomial ℚ →* LaurentSeries ℚ) tRat = tUnit := by
  ext1
  rw [Units.coe_map, MonoidHom.coe_coe, tRat_val, expandAtZero_T]
  rfl

/-- **The determinant of the pivoted system** of the classical model with parameters. -/
theorem det_one_sub_pivotMatrix_jetData {inv : ι → Bool} {o : ι} {lev : ι → ℕ}
    (hc : Fits w.get o (sgn inv) lev) :
    jetMap w n (Matrix.det (1 - pivotMatrix w.get o (sgn inv)
        (jetData w ((intJetMk w n).comp C) 0 (jetParam w n)))) =
      jetMap w n (∏ f, pivotFactor w.get (sgn inv)
          (jetData w ((intJetMk w n).comp C) 0 (jetParam w n)) f) *
        ((Equiv.Perm.sign (pivotPerm w.get (sgn inv)) : ℤ) : JetRing w n) *
          jetPoly w n (Matrix.det (1 - pcut tRat w o)) := by
  classical
  set par : Var w → (JetRing w n)ˣ := fun v =>
    Units.map (jetMap w n).toMonoidHom (jetParam w n v) with hpar
  set t' : JetRing w n := Ideal.Quotient.mk _ (C ((tUnit⁻¹ : (LaurentSeries ℚ)ˣ) :
    LaurentSeries ℚ)) with ht'
  set D := jetData w (jetCoeff w n) t' par with hD
  have hC : ∀ f, jetCoeff w n f =
      Ideal.Quotient.mk _ (C (HahnSeries.ofPowerSeries ℤ ℚ f)) := fun f => by
    rw [jetCoeff, RingHom.comp_apply, RingHom.comp_apply, jetMap_intJetMk, jetSubst, eval₂Hom_C]
    rfl
  have hX : jetCoeff w n PowerSeries.X * t' = 1 := by
    rw [hC, HahnSeries.ofPowerSeries_X, ht', ← map_mul, ← C_mul,
      show (HahnSeries.single (1 : ℤ) (1 : ℚ)) = ((tUnit : (LaurentSeries ℚ)ˣ) : LaurentSeries ℚ)
        from rfl, Units.mul_inv, C_1, map_one]
  have hFv : ∀ u : Fin w.length, jetCoeff w n (factor (1 : ℚˣ) (w.get u) 0 : (PowerSeries ℚ)ˣ) =
      if (w.get u).pos then 1 - jetCoeff w n PowerSeries.X else jetCoeff w n PowerSeries.X - 1 :=
    fun u => by
      simp only [factor, IsUnit.unit_spec, zpow_zero, Units.val_one, map_one, one_mul]
      split_ifs <;> simp
  have hcomp : Compatible w.get (sgn inv) D := by
    have h := jetData_inverses (jetCoeff w n) t' par hX
    exact ⟨fun u _ => ⟨(h u).1, (h u).2.2.2.1⟩,
      fun u _ _ => ⟨(h u).2.2.1, (h u).2.1, (h u).2.2.2.2⟩, fun p _ => Units.mul_inv _⟩
  have hmap : (pivotMatrix w.get o (sgn inv)
      (jetData w ((intJetMk w n).comp C) 0 (jetParam w n))).map (jetMap w n) =
      pivotMatrix w.get o (sgn inv) D := by
    rw [pivotMatrix_map, hD, pivotMatrix_jetData (jetCoeff w n) t' par hc (jetMap w n 0)]
    congr 1
    simp only [SliceData.map, jetData, Function.comp_def, hpar, map_mul, apply_ite (jetMap w n),
      map_sub, map_one]
    rfl
  have hPi : jetMap w n (∏ f, pivotFactor w.get (sgn inv)
      (jetData w ((intJetMk w n).comp C) 0 (jetParam w n)) f) =
      ∏ f, pivotFactor w.get (sgn inv) D f := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun ⟨t, p⟩ _ => ?_
    unfold pivotFactor
    induction t using Fin.lastCases with
    | last => simp [hD, jetData, hpar, apply_ite (jetMap w n)]
    | cast u =>
      cases hu : (w.get u).pos <;>
        simp [hD, jetData, hpar, apply_ite (jetMap w n), hu, -List.get_eq_getElem]
  have hrho : ∀ c : Crossing ι, expandAtZero (c.tau tRat) = c.tau tUnit := fun c => by
    rw [Crossing.map_tau, map_tRat_expandAtZero]
  have hpval : ∀ v, (par v : JetRing w n) =
      Ideal.Quotient.mk _ (C (twist tUnit w (varParam w v))⁻¹ * X (varParam w v)) := fun v =>
    jetMap_jetParam w n v
  have hcross : ∀ u : Fin w.length, sliceMatrix w.get o D (u : ℕ) =
      (pmatrix tRat (u.rev : ℕ) (w.get u)).map (jetPoly w n) := by
    intro u
    have ha : jetPoly w n (X (Sum.inl ((u.rev : ℕ), 0))) =
        Ideal.Quotient.mk _ (C (1 - (w.get u).tau tUnit)) *
          (par (Sum.inl (u, 0)) : JetRing w n) := by
      rw [hpval, varParam, twist_rev, ← map_mul, ← mul_assoc, ← C_mul, mul_inv_cancel₀, C_1,
        one_mul, jetPoly, RingHom.comp_apply, MvPolynomial.map_X]
      rw [← twist_rev]
      exact twist_ne_zero w _
    have hbd : ∀ k : Fin 3, k ≠ 0 → jetPoly w n (X (Sum.inl ((u.rev : ℕ), k))) =
        (par (Sum.inl (u, k)) : JetRing w n) := by
      intro k hk
      rw [hpval, varParam, twist_inl_of_ne_zero _ _ _ hk, inv_one, C_1, one_mul, jetPoly,
        RingHom.comp_apply, MvPolynomial.map_X]
    have htau : jetPoly w n (C ((w.get u).tau tRat)) =
        if (w.get u).pos then jetCoeff w n PowerSeries.X else t' := by
      rw [jetPoly, RingHom.comp_apply, MvPolynomial.map_C, hrho, Crossing.tau]
      split_ifs
      · rw [hC, HahnSeries.ofPowerSeries_X]
        rfl
      · rfl
    have halpha : Ideal.Quotient.mk _ (C (1 - (w.get u).tau tUnit)) =
        (if (w.get u).pos then jetCoeff w n (factor (1 : ℚˣ) (w.get u) 0 : (PowerSeries ℚ)ˣ)
          else 1 - t' : JetRing w n) := by
      rw [map_sub, map_sub, C_1, map_one, Crossing.tau]
      split_ifs with hp
      · rw [hFv u, if_pos hp, hC, HahnSeries.ofPowerSeries_X]
        rfl
      · rfl
    rw [sliceMatrix, dif_pos u.isLt, Fin.eta, crossingMatrix_eq, pmatrix, Matrix.map_mul,
      Matrix.diagonal_map (map_zero _), elemMatrix_map, map_mul, ha, hbd 1 (by decide), htau,
      halpha]
    congr 1
    congr 1
    funext j
    split_ifs
    · exact (hbd 2 (by decide)).symm
    · rw [map_one]
  have hcut : sliceMatrix w.get o D w.length =
      (Matrix.diagonal fun j => if j = o then 0 else X (Sum.inr j)).map (jetPoly w n) := by
    rw [sliceMatrix, dif_neg (lt_irrefl _), Matrix.diagonal_map (map_zero _)]
    congr 1
    funext j
    split_ifs
    · rw [map_zero]
    · simp only [hD, jetData]
      rw [hpval, varParam, twist_inr, inv_one, C_1, one_mul, jetPoly,
        RingHom.comp_apply, MvPolynomial.map_X]
  rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_sub _ (map_sub _),
    Matrix.map_one _ (map_zero _) (map_one _), hmap, det_one_sub_pivotMatrix hc D hcomp, hPi,
    RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_sub _ (map_sub _),
    Matrix.map_one _ (map_zero _) (map_one _), pcut, Matrix.map_mul, ← hcut,
    ← chainProd_eq_wordMatrixIdx w (jetPoly w n) (pmatrix tRat) _ hcross, Matrix.chainProd]

/-- The product of the pivots is invertible over `ℚ((t))`. -/
theorem isUnit_jetMap_prod_pivotFactor (inv : ι → Bool) :
    IsUnit (jetMap w n (∏ f, pivotFactor w.get (sgn inv)
      (jetData w ((intJetMk w n).comp C) 0 (jetParam w n)) f)) := by
  set ψ : PowerSeries ℚ →+* IntJetRing w n := (intJetMk w n).comp C with hψ
  have hX : IsUnit (jetMap w n (ψ PowerSeries.X)) := by
    rw [hψ, RingHom.comp_apply, jetMap_intJetMk, jetSubst, eval₂Hom_C, RingHom.comp_apply,
      HahnSeries.ofPowerSeries_X]
    exact ((Units.isUnit tUnit).map C).map (Ideal.Quotient.mk _)
  have hp : ∀ z : (IntJetRing w n)ˣ, IsUnit (jetMap w n (z : IntJetRing w n)) :=
    fun z => z.isUnit.map (jetMap w n)
  have hF : ∀ z : (PowerSeries ℚ)ˣ, IsUnit (jetMap w n (ψ (z : PowerSeries ℚ))) :=
    fun z => (z.isUnit.map ψ).map (jetMap w n)
  have hαi : ∀ u, IsUnit (jetMap w n ((jetData w ψ 0 (jetParam w n)).αi u)) := by
    intro u
    simp only [jetData]
    split_ifs
    · rw [one_mul, map_mul]
      exact (hF _).mul (hp _)
    · rw [map_mul, map_mul]
      exact (hX.mul (hF _)).mul (hp _)
  have hβi : ∀ u, (w.get u).pos = false →
      IsUnit (jetMap w n ((jetData w ψ 0 (jetParam w n)).βi u)) := by
    intro u hu
    simp only [jetData, hu, Bool.false_eq_true, if_false]
    rw [map_mul]
    exact hX.mul (hp _)
  have hδi : ∀ u, IsUnit (jetMap w n ((jetData w ψ 0 (jetParam w n)).δi u)) := fun u => by
    simp only [jetData]
    exact hp _
  have hzi : ∀ q, IsUnit (jetMap w n ((jetData w ψ 0 (jetParam w n)).zi q)) := fun q => by
    simp only [jetData]
    exact hp _
  have hneg : ∀ a, IsUnit (jetMap w n a) → IsUnit (jetMap w n (-a)) := fun a h => by
    rw [map_neg]
    exact h.neg
  have hone : IsUnit (jetMap w n 1) := by
    rw [map_one]
    exact isUnit_one
  rw [map_prod]
  refine IsUnit.prod_univ_iff.mpr fun f => ?_
  obtain ⟨u, p⟩ := f
  unfold pivotFactor
  induction u using Fin.lastCases with
  | last =>
    simp only [Fin.lastCases_last]
    split_ifs
    · exact hone
    · exact hneg _ (hzi _)
  | cast u =>
    simp only [Fin.lastCases_castSucc]
    split_ifs with _ _ hu
    · exact hone
    · exact hneg _ (hαi u)
    · exact hneg _ (hβi u (Bool.eq_false_of_not_eq_true hu))
    · exact hneg _ (hαi u)
    · exact hneg _ (hδi u)
    · exact hneg _ hone

/-- The inverse of the determinant of the perturbed model in the truncated ring. -/
theorem jetPoly_mul_det (o : ι) {U : MvPolynomial (MelvinMorton.Param ι) (LaurentPolynomial ℚ)}
    (hU : U * Matrix.det (1 - pcut tRat w o) -
      C (Matrix.det (1 - cutMatrix tRat w o)) ^ (2 * n + 1) ∈ pIdeal tRat w ^ (2 * n + 1)) :
    jetPoly w n U * jetPoly w n (Matrix.det (1 - pcut tRat w o)) = Ideal.Quotient.mk _
      (C (expandAtZero (Matrix.det (1 - cutMatrix tRat w o)) ^ (2 * n + 1))) := by
  have h := map_mem_pIdeal_pow expandAtZero tRat w hU
  rw [map_tRat_expandAtZero, map_sub, map_mul, map_pow, MvPolynomial.map_C] at h
  rw [C_pow, jetPoly, RingHom.comp_apply, RingHom.comp_apply, ← map_mul]
  exact Ideal.Quotient.eq.mpr h

/-- Solving a congruence for the sum when the signs square to one. -/
theorem mul_eq_add_of_congr {R : Type*} [CommRing R] {S σ κ G U d X y : R} (v : Rˣ)
    (hσ : σ * σ = 1) (hU : U * G = d) (h : y * X = S * ((v : R) * σ * G) - κ * v) :
    S * d = κ * σ * U + σ * (X * (y * (((v⁻¹ : Rˣ) : R) * U))) := by
  linear_combination (-S) * hU - (σ * ((v⁻¹ : Rˣ) : R) * U) * h -
    (S * U * G * ((v : R) * ((v⁻¹ : Rˣ) : R))) * hσ -
    (S * U * G) * Units.mul_inv v + (κ * σ * U) * Units.mul_inv v

omit [Fintype ι] in
/-- A scalar in the truncated parameters acts by scalar multiplication. -/
theorem jetFunctional_C_mul (Λ : JetRing w n →ₗ[LaurentSeries ℚ] LaurentSeries ℚ)
    (a : LaurentSeries ℚ) (Z : JetRing w n) : Λ (Ideal.Quotient.mk _ (C a) * Z) = a * Λ Z :=
  (congrArg Λ (Algebra.smul_def a Z).symm).trans ((map_smul Λ _ _).trans (smul_eq_mul _ _))

/-- **The congruence at `t = 0`.**  The coefficient of `(Q - 1) ^ n` of the inverted sum times
the power of the determinant tends to the numerator of the Verma-type sum, up to the sign. -/
theorem exists_jet_congr {inv : ι → Bool} {o : ι} {lev : ι → ℕ}
    (hc : Fits w.get o (sgn inv) lev)
    {U : MvPolynomial (MelvinMorton.Param ι) (LaurentPolynomial ℚ)}
    (hU : U * Matrix.det (1 - pcut tRat w o) -
      C (Matrix.det (1 - cutMatrix tRat w o)) ^ (2 * n + 1) ∈ pIdeal tRat w ^ (2 * n + 1)) (D : ℕ) :
    ∃ M₀, ∀ M, M₀ ≤ M → ∃ E : PowerSeries ℚ,
      HahnSeries.ofPowerSeries ℤ ℚ
          (PowerSeries.coeff n (swapVars (stateSum (qSer ℚ) inv w o M))) *
          expandAtZero (Matrix.det (1 - cutMatrix tRat w o)) ^ (2 * n + 1) -
        ((((∏ f : Fin (w.length + 1) × ι, if inv f.2 then -1 else 1) *
          Equiv.Perm.sign (pivotPerm w.get (sgn inv)) : ℤˣ) : ℤ) : LaurentSeries ℚ) *
            expandAtZero (PowerSeries.coeff n (stateEval tRat w U)) =
        HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.X ^ D * E) := by
  classical
  obtain ⟨Λ, hΛ, hΛx⟩ := exists_jetFunctional w n inv o
  set ψ : PowerSeries ℚ →+* IntJetRing w n := (intJetMk w n).comp C with hψ
  obtain ⟨v, hv⟩ := isUnit_jetMap_prod_pivotFactor w n inv
  obtain ⟨b, hb⟩ := exists_jet_bound w n Λ (((v⁻¹ : (JetRing w n)ˣ) : JetRing w n) * jetPoly w n U)
  refine ⟨((Finset.univ.sup lev + 1) * (2 * w.length + 4) + 1) * (D + b) +
    (w.length + 1) * Fintype.card ι, fun M hM => ?_⟩
  have hmem := sum_stateTerm_mul_det_sub_mem ψ 0 (jetParam w n) hc
    (fun p => Finset.le_sup (Finset.mem_univ p)) (D + b) M hM
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hmem
  obtain ⟨y, hy⟩ := hmem
  obtain ⟨g, hg⟩ := hb y
  set S := ∑ x ∈ stateBox w M, ψ (stateWeight (1 : ℚˣ) inv w o x) *
    ((∏ v, jetParam w n v ^ exponent inv w x v : (IntJetRing w n)ˣ) : IntJetRing w n) with hS
  set κ : ℤˣ := ∏ f : Fin (w.length + 1) × ι, if inv f.2 then -1 else 1 with hκ
  set σ : ℤˣ := Equiv.Perm.sign (pivotPerm w.get (sgn inv)) with hσ
  have hκ' : jetMap w n (invSign inv w) = ((κ : ℤ) : JetRing w n) := by
    rw [hκ, Units.coe_prod, Int.cast_prod, map_prod]
    exact Finset.prod_congr rfl fun f _ => by split_ifs <;> simp
  have hy' := congrArg (jetMap w n) hy
  rw [map_mul, map_pow, map_sub, map_mul, map_mul, det_one_sub_pivotMatrix_jetData w n hc, hκ',
    ← hv] at hy'
  have key := mul_eq_add_of_congr v
    (by rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]) (jetPoly_mul_det w n o hU) hy'
  have hC : jetMap w n (ψ PowerSeries.X) = Ideal.Quotient.mk _
      (C ((tUnit : (LaurentSeries ℚ)ˣ) : LaurentSeries ℚ)) := by
    rw [hψ, RingHom.comp_apply, jetMap_intJetMk, jetSubst, eval₂Hom_C, RingHom.comp_apply,
      HahnSeries.ofPowerSeries_X]
    rfl
  have hpow : jetMap w n (ψ PowerSeries.X) ^ (D + b) = Ideal.Quotient.mk _
      (C (((tUnit : (LaurentSeries ℚ)ˣ) : LaurentSeries ℚ) ^ (D + b))) := by
    rw [hC, ← map_pow, C_pow]
  have h1 := congrArg Λ key
  rw [mul_comm (jetMap w n S), jetFunctional_C_mul, map_add, hpow,
    ← map_intCast (algebraMap (LaurentSeries ℚ) (JetRing w n)) (Equiv.Perm.sign _ : ℤ),
    ← map_intCast (algebraMap (LaurentSeries ℚ) (JetRing w n)) (κ : ℤ),
    ← map_mul (algebraMap (LaurentSeries ℚ) (JetRing w n)),
    ← Algebra.smul_def, ← Algebra.smul_def, map_smul, map_smul, jetFunctional_C_mul,
    smul_eq_mul, smul_eq_mul] at h1
  have hsum : Λ (jetMap w n S) = HahnSeries.ofPowerSeries ℤ ℚ
      (PowerSeries.coeff n (swapVars (stateSum (qSer ℚ) inv w o M))) := by
    simp only [hS, stateSum, map_sum]
    exact Finset.sum_congr rfl fun x _ => hΛx x
  have hr : Λ (jetPoly w n U) = expandAtZero (PowerSeries.coeff n (stateEval tRat w U)) := by
    rw [jetPoly, RingHom.comp_apply, hΛ, ← PowerSeries.coeff_map, map_stateEval,
      map_tRat_expandAtZero]
  rw [hsum, hr] at h1
  refine ⟨PowerSeries.C ((σ : ℤ) : ℚ) * g, ?_⟩
  rw [mul_comm, h1, map_mul (HahnSeries.ofPowerSeries ℤ ℚ),
    map_mul (HahnSeries.ofPowerSeries ℤ ℚ), ← hg, map_pow, HahnSeries.ofPowerSeries_X,
    ← hσ, Units.val_mul, Int.cast_mul, map_intCast, map_intCast, pow_add,
    show (HahnSeries.single (1 : ℤ) (1 : ℚ)) = ((tUnit : (LaurentSeries ℚ)ˣ) : LaurentSeries ℚ)
      from rfl]
  ring

/-- **The two state sums share their numerators**, for a fitting set of inverted positions. -/
theorem exists_hasCommonNumerators_of_fits {inv : ι → Bool} {o : ι} {lev : ι → ℕ}
    (hc : Fits w.get o (sgn inv) lev) (hw : (wordPerm w).IsCycleOn (Set.univ : Set ι)) :
    ∃ ε : ℤˣ, HasCommonNumerators inv w o ε := by
  refine ⟨(∏ f : Fin (w.length + 1) × ι, if inv f.2 then -1 else 1) *
    Equiv.Perm.sign (pivotPerm w.get (sgn inv)), fun n => ?_⟩
  obtain ⟨U, hU⟩ := exists_mul_det_sub_mem tRat w o (2 * n + 1)
  refine ⟨PowerSeries.coeff n (stateEval tRat w U), fun D M hM => ?_,
    exists_jet_congr w n hc hU⟩
  have hinj : Function.Injective
      (algebraMap (LaurentPolynomial ℚ) (FractionRing (LaurentPolynomial ℚ))) :=
    IsFractionRing.injective _ _
  refine coeff_stateSum_mul_det_pow_sub_mem _ hinj tRat (fun h => ?_) w hw o n hU D M hM
  rw [← map_one (algebraMap (LaurentPolynomial ℚ) (FractionRing (LaurentPolynomial ℚ)))] at h
  have h1 : (LaurentPolynomial.T 1 : LaurentPolynomial ℚ) = LaurentPolynomial.T 0 := by
    rw [LaurentPolynomial.T_zero]
    exact hinj h
  have h2 := congrArg LaurentPolynomial.degree h1
  rw [LaurentPolynomial.degree_T, LaurentPolynomial.degree_T] at h2
  exact absurd h2 (by decide)

/-- **The two state sums share their numerators.**  For a braid word on `m + 1` strands with a
knot closure, with the sign `sgn i` at every letter of column `i` and every column used. -/
theorem exists_hasCommonNumerators {m : ℕ} (w : List (Fin (m + 1 - 1) × Bool))
    (hw : (Braid.strandPerm w).IsCycleOn Set.univ) (sgn' : Fin m → Bool)
    (hsgn : ∀ x ∈ w, x.2 = sgn' x.1) (huse : ∀ i : Fin m, ∃ b, (i, b) ∈ w) :
    ∃ ε : ℤˣ, HasCommonNumerators (invertedOfSigns sgn')
      (w.reverse.map ColoredJones.toCrossing) 0 ε := by
  have hinv := isInvertedSet_invertedOfSigns sgn' w hsgn
  set c : List (Crossing (Fin (m + 1))) := w.reverse.map ColoredJones.toCrossing with hc
  have hcyc : (wordPerm c).IsCycleOn Set.univ := by
    rw [hc, ColoredJones.wordPerm_map_toCrossing, ColoredJones.strandPerm_reverse]
    exact hw.inv
  have hadj : ∀ x ∈ c, (x.right : ℕ) = x.left + 1 := by
    intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    rfl
  refine exists_hasCommonNumerators_of_fits c (lev := fun p => (p : ℕ)) ?_ hcyc
  refine ⟨by simp [sgn, hinv.base], fun u => ?_, fun u h => ?_, fun p hp => ?_, fun u => ?_⟩
  · change (!invertedOfSigns sgn' _) = _
    rw [hinv.right_eq _ (List.get_mem c u), Bool.not_not]
  · have := hadj _ (List.get_mem c u)
    rw [h] at this
    simp at this
  · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hp
    obtain ⟨b, hb⟩ := huse i
    have hm : ColoredJones.toCrossing ((i, b) : Fin (m + 1 - 1) × Bool) ∈ c :=
      List.mem_map.mpr ⟨_, List.mem_reverse.mpr hb, rfl⟩
    obtain ⟨u, hu⟩ := List.get_of_mem hm
    exact ⟨u, by rw [hu]; exact Fin.ext rfl⟩
  · have := hadj _ (List.get_mem c u)
    omega

end HomogeneousBraid
