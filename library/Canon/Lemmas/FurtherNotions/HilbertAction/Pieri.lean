/-
The Pieri rule for Macdonald functions from the duality of their spectral values.
-/
import Canon.Lemmas.EllipticHall.FixedPoint.PrincipalValue
import Canon.Lemmas.FurtherNotions.HilbertAction.CoverRows
import Canon.Lemmas.FurtherNotions.HilbertAction.SpectralPoints
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# The Pieri rule

The product of `p₁` with a Macdonald function is a combination of the Macdonald functions with one
box more.  The values of Macdonald functions at the spectral points of partitions are symmetric in
the two partitions up to their values at the point of the empty one, so the coefficients are those
of the Macdonald operator at a spectral point.

## Main definitions

* `FurtherNotions.HilbertAction.spectralValue`: the value at the spectral point of a partition.
* `FurtherNotions.HilbertAction.spectralWeight`: the coefficient of the Macdonald operator there.

## Main results

* `FurtherNotions.HilbertAction.spectralValue_mul_comm`: the duality.
* `FurtherNotions.HilbertAction.exists_pieri`: the coefficients of the Pieri rule.
-/

noncomputable section

namespace FurtherNotions.HilbertAction

open DAHA.TypeA Finset SkeinStructure SkeinStructure.Deformation SymmetricFunction

variable {K : Type*} [Field K]

/-- The value of a symmetric function at the spectral point of `κ` in `n + 1` variables. -/
def spectralValue (q v : Kˣ) (n : ℕ) (κ : YoungDiagram) : MvPolynomial ℕ K →ₐ[K] K :=
  (rowEval q v κ.rowLen).comp (projection K n)

/-- The coefficient of the `j`-th term of the Macdonald operator with inverse parameters at the
spectral point of `ν`. -/
def spectralWeight (q v : Kˣ) (n : ℕ) (ν : YoungDiagram) (j : Fin (n + 1)) : K :=
  ∏ l ∈ univ.erase j,
    (((v : K) ^ 2)⁻¹ * spectralPoint q v ν.rowLen j - spectralPoint q v ν.rowLen l) /
      (spectralPoint q v ν.rowLen j - spectralPoint q v ν.rowLen l)

/-- The coefficient vanishes unless the row can be made longer. -/
theorem spectralWeight_eq_zero (q v : Kˣ) {n : ℕ} {ν : YoungDiagram} {j : Fin (n + 1)}
    (h : ¬ ((j : ℕ) = 0 ∨ ν.rowLen j < ν.rowLen (j - 1))) : spectralWeight q v n ν j = 0 := by
  have hj : 0 < (j : ℕ) := by omega
  have hrow : ν.rowLen (j - 1) = ν.rowLen j := by
    have := ν.rowLen_anti (j - 1) j (Nat.sub_le _ _)
    omega
  refine prod_eq_zero (i := ⟨j - 1, by omega⟩) (mem_erase.2 ⟨fun e => ?_, mem_univ _⟩) ?_
  · have := congrArg Fin.val e
    simp only at this
    omega
  · have hv : (v : K) ^ 2 ≠ 0 := pow_ne_zero _ v.ne_zero
    have hp : ((v : K) ^ 2) ^ (j : ℕ) = (v : K) ^ 2 * ((v : K) ^ 2) ^ ((j : ℕ) - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hj]
    rw [div_eq_zero_iff]
    refine Or.inl (sub_eq_zero.2 ?_)
    rw [spectralPoint, spectralPoint, hp, hrow]
    field_simp

variable [CharZero K] {r v : Kˣ} {n : ℕ}

/-- **The duality** of the values of Macdonald functions at spectral points. -/
theorem spectralValue_mul_comm (hgen : IndependentParameters (r ^ 2) v) {μ κ : YoungDiagram}
    {P Q : MvPolynomial ℕ K} (hP : IsMacdonaldFunction ((r : K) ^ 2) ((v : K) ^ 2) μ P)
    (hQ : IsMacdonaldFunction ((r : K) ^ 2) ((v : K) ^ 2) κ Q) (hμ : μ.colLen 0 ≤ n + 1)
    (hκ : κ.colLen 0 ≤ n + 1) :
    spectralValue (r ^ 2) v n κ P * spectralValue (r ^ 2) v n ⊥ Q =
      spectralValue (r ^ 2) v n μ Q * spectralValue (r ^ 2) v n ⊥ P := by
  obtain ⟨D, -, -⟩ := exists_integral_macdonaldData hgen
  have hval : ∀ {α β : YoungDiagram} {F : MvPolynomial ℕ K}, α.colLen 0 ≤ n + 1 →
      β.colLen 0 ≤ n + 1 → IsMacdonaldFunction ((r : K) ^ 2) ((v : K) ^ 2) α F →
      spectralValue (r ^ 2) v n β F = (D.value β α).eval (((v : K) ^ 2) ^ (n + 1)) :=
    fun {α β F} hα hβ hF => by
      rw [spectralValue, AlgHom.comp_apply,
        (Macdonald.isMacdonaldPolynomial_projection hgen hF hα).unique hgen (D.isMacdonald α n hα),
        D.value_eq β α n hβ hα]
  have hbot : (⊥ : YoungDiagram).colLen 0 ≤ n + 1 := by
    rw [DAHA.TypeA.colLen_bot]
    exact Nat.zero_le _
  rw [hval hμ hκ hP, hval hκ hbot hQ, hval hκ hμ hQ, hval hμ hbot hP, ← Polynomial.eval_mul,
    ← Polynomial.eval_mul, D.value_mul_comm hgen]

/-- The value of a Macdonald function at the point of the empty partition is not zero. -/
theorem spectralValue_bot_ne_zero (hgen : IndependentParameters (r ^ 2) v) {μ : YoungDiagram}
    {P : MvPolynomial ℕ K} (hP : IsMacdonaldFunction ((r : K) ^ 2) ((v : K) ^ 2) μ P)
    (hμ : μ.colLen 0 ≤ n + 1) : spectralValue (r ^ 2) v n ⊥ P ≠ 0 := by
  obtain ⟨D, -, hval⟩ := exists_integral_macdonaldData hgen
  rw [spectralValue, AlgHom.comp_apply,
    (Macdonald.isMacdonaldPolynomial_projection hgen hP hμ).unique hgen (D.isMacdonald μ n hμ),
    D.value_eq ⊥ μ n (by rw [DAHA.TypeA.colLen_bot]; exact Nat.zero_le _) hμ, hval,
    Polynomial.eval_mul, Polynomial.eval_C]
  exact mul_ne_zero (inv_ne_zero (boxNorm_ne_zero hgen μ)) (boxValue_eval_ne_zero hgen μ hμ)

omit [CharZero K] in
/-- The value of `p₁` at a spectral point is an eigenvalue of the operator with inverse
parameters. -/
theorem spectralValue_powerSum_one (q v : Kˣ) (n : ℕ) (κ : YoungDiagram) :
    spectralValue q v n κ (powerSum K 1) =
      ((v : K) ^ 2) ^ n * macdonaldEigenvalue n q⁻¹ v⁻¹ κ := by
  rw [spectralValue, AlgHom.comp_apply, projection_powerSum one_pos, powerSumVars, map_sum,
    macdonaldEigenvalue, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Nat.cast_one, one_smul, rowEval_mon_eps, Units.val_mul, Units.val_pow_eq_pow_val,
    mul_left_comm]
  refine congrArg _ ?_
  rw [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, pow_mul, inv_pow, inv_pow,
    eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ (pow_ne_zero 2 v.ne_zero)), ← pow_add,
    Nat.add_sub_cancel' (Nat.le_of_lt_succ j.2)]

/-- The values of the Macdonald operator on a Macdonald function at a spectral point. -/
theorem sum_spectralWeight_mul (hgen : IndependentParameters (r ^ 2) v) {κ : YoungDiagram}
    {Q : MvPolynomial ℕ K} (hQ : IsMacdonaldFunction ((r : K) ^ 2) ((v : K) ^ 2) κ Q)
    (hκ : κ.colLen 0 ≤ n + 1) (ν : YoungDiagram) :
    ((v : K) ^ 2) ^ n * ∑ j : Fin (n + 1), spectralWeight (r ^ 2) v n ν j *
        rowEval (r ^ 2) v (Function.update ν.rowLen j (ν.rowLen j + 1)) (projection K n Q) =
      spectralValue (r ^ 2) v n κ (powerSum K 1) * spectralValue (r ^ 2) v n ν Q := by
  have hgen' : IndependentParameters (r⁻¹ ^ 2) v⁻¹ := by
    unfold IndependentParameters at hgen ⊢
    convert hgen.comp (fun p : ℤ × ℤ => (-p.1, -p.2))
      (fun a b h => by simpa [Prod.ext_iff] using h) using 1
    funext p
    simp [inv_pow, zpow_neg, mul_comm]
  have hQ' : IsMacdonaldFunction (((r⁻¹ : Kˣ) : K) ^ 2) (((v⁻¹ : Kˣ) : K) ^ 2) κ Q := by
    have h := Macdonald.isMacdonaldFunction_inv (pow_ne_zero 2 r.ne_zero)
      (pow_ne_zero 2 v.ne_zero) hQ
    rwa [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, inv_pow, inv_pow]
  have h := (Macdonald.isMacdonaldPolynomial_projection hgen' hQ' hκ).eigen
  rw [inv_pow] at h
  have h1 := congrArg (rowEval (r ^ 2) v ν.rowLen) h
  rw [rowEval_macdonaldOperator hgen _ fun i => simpleSwap_projection i Q, map_smul,
    smul_eq_mul] at h1
  rw [spectralValue_powerSum_one, mul_assoc]
  exact congrArg _ h1

omit [CharZero K] in
/-- The values at the spectral points of different partitions are different maps. -/
theorem eq_of_spectralValue_eq {q : Kˣ} (hgen : IndependentParameters q v) {μ κ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n + 1) (hκ : κ.colLen 0 ≤ n + 1)
    (h : spectralValue q v n μ (powerSum K 1) = spectralValue q v n κ (powerSum K 1)) : μ = κ := by
  have hval : ∀ {α : YoungDiagram}, α.colLen 0 ≤ n + 1 → spectralValue q v n α (powerSum K 1) =
      rowShift q v α + ∑ j ∈ range (n + 1), ((v : K) ^ 2) ^ j := fun {α} hα => by
    rw [rowShift_eq_sum α hα, ← sum_add_distrib, spectralValue, AlgHom.comp_apply,
      projection_powerSum one_pos, powerSumVars, map_sum, Finset.sum_range]
    refine sum_congr rfl fun j _ => ?_
    rw [Nat.cast_one, one_smul, rowEval_mon_eps, zpow_neg, zpow_natCast, ← inv_pow,
      Units.val_pow_eq_pow_val]
    ring
  rw [hval hμ, hval hκ, add_left_inj] at h
  exact rowShift_injective hgen h

/-- **The Pieri rule**: the coefficients of `p₁ P_ν` in the Macdonald functions, from the Macdonald
operator at a spectral point. -/
theorem exists_pieri (hgen : IndependentParameters (r ^ 2) v)
    (B : Module.Basis YoungDiagram K (MvPolynomial ℕ K))
    (hB : ∀ μ, IsMacdonaldFunction ((r : K) ^ 2) ((v : K) ^ 2) μ (B μ)) (ν : YoungDiagram) :
    ∃ n, ν.card ≤ n ∧ (∀ μ, ¬ ν ⋖ μ → B.repr (powerSum K 1 * B ν) μ = 0) ∧
      ∀ μ (j : Fin (n + 1)), μ.rowLen = Function.update ν.rowLen j (ν.rowLen j + 1) →
        B.repr (powerSum K 1 * B ν) μ * spectralValue (r ^ 2) v n ⊥ (B μ) =
          ((v : K) ^ 2) ^ n * spectralWeight (r ^ 2) v n ν j *
            spectralValue (r ^ 2) v n ⊥ (B ν) := by
  classical
  set c := B.repr (powerSum K 1 * B ν) with hc
  set n := max ν.card (c.support.sup YoungDiagram.card) with hn
  have hνn : ν.card ≤ n := le_max_left _ _
  set e : YoungDiagram → K := fun μ => ∑ j : Fin (n + 1),
    if μ.rowLen = Function.update ν.rowLen j (ν.rowLen j + 1) then
      spectralWeight (r ^ 2) v n ν j else 0
  have he : ∀ μ, e μ = ∑ j : Fin (n + 1),
      if μ.rowLen = Function.update ν.rowLen j (ν.rowLen j + 1) then
        spectralWeight (r ^ 2) v n ν j else 0 := fun _ => rfl
  set T := c.support ∪ ν.upperCovers with hT
  have hlen : ∀ μ ∈ T, μ.colLen 0 ≤ n + 1 := fun μ hμ => by
    refine (DAHA.TypeA.colLen_le_card μ).trans ?_
    rcases mem_union.1 hμ with h | h
    · exact ((le_sup (f := YoungDiagram.card) h).trans (le_max_right _ _)).trans (Nat.le_succ n)
    · rw [YoungDiagram.card_of_mem_upperCovers h]
      omega
  have hνlen : ν.colLen 0 ≤ n + 1 := (DAHA.TypeA.colLen_le_card ν).trans (by omega)
  -- the terms of the operator are values at the spectral points of the covers
  have hterm : ∀ f, ∑ j : Fin (n + 1), spectralWeight (r ^ 2) v n ν j *
      rowEval (r ^ 2) v (Function.update ν.rowLen j (ν.rowLen j + 1)) (projection K n f) =
        ∑ μ ∈ T, e μ * spectralValue (r ^ 2) v n μ f := fun f => by
    simp only [he, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : (j : ℕ) = 0 ∨ ν.rowLen j < ν.rowLen (j - 1)
    · obtain ⟨μ, hμ, hrow⟩ := exists_covBy_of_row hj
      rw [sum_eq_single μ (fun κ _ hne => ?_) (fun hn => absurd ?_ hn), if_pos hrow, ← hrow]
      · rfl
      · rw [if_neg fun h => hne (YoungDiagram.ext_rowLen fun a => by rw [h, hrow]), zero_mul]
      · exact mem_union_right _ (YoungDiagram.mem_upperCovers.2 (YoungDiagram.covBy_iff.1 hμ))
    · simp [spectralWeight_eq_zero _ _ hj]
  -- two linear forms that agree on the Macdonald functions
  have hform : ∀ f, ∑ μ ∈ T, (c μ * spectralValue (r ^ 2) v n ⊥ (B μ) -
      ((v : K) ^ 2) ^ n * spectralValue (r ^ 2) v n ⊥ (B ν) * e μ) *
        spectralValue (r ^ 2) v n μ f = 0 := fun f => by
    induction (B.mem_span f) using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨κ, rfl⟩ := hf
      rcases le_or_gt (κ.colLen 0) (n + 1) with hκ | hκ
      · have h1 : ∑ μ ∈ T, c μ * spectralValue (r ^ 2) v n ⊥ (B μ) *
            spectralValue (r ^ 2) v n μ (B κ) = spectralValue (r ^ 2) v n ⊥ (B κ) *
              spectralValue (r ^ 2) v n κ (powerSum K 1 * B ν) := by
          rw [← B.linearCombination_repr (powerSum K 1 * B ν), Finsupp.linearCombination_apply,
            ← hc, Finsupp.sum_of_support_subset c subset_union_left _ (by simp), map_sum, mul_sum]
          refine sum_congr rfl fun μ hμ => ?_
          rw [map_smul, smul_eq_mul, mul_assoc, mul_comm (spectralValue _ _ _ ⊥ (B μ)),
            ← spectralValue_mul_comm hgen (hB μ) (hB κ) (hlen μ hμ) hκ]
          ring
        have h2 := sum_spectralWeight_mul hgen (hB κ) hκ ν
        have h3 := spectralValue_mul_comm hgen (hB ν) (hB κ) hνlen hκ
        rw [hterm] at h2
        have h4 : ∀ a b : K, ∑ μ ∈ T, (c μ * spectralValue (r ^ 2) v n ⊥ (B μ) - a * b * e μ) *
            spectralValue (r ^ 2) v n μ (B κ) = ∑ μ ∈ T, c μ * spectralValue (r ^ 2) v n ⊥ (B μ) *
              spectralValue (r ^ 2) v n μ (B κ) -
                b * (a * ∑ μ ∈ T, e μ * spectralValue (r ^ 2) v n μ (B κ)) := fun a b => by
          rw [mul_sum, mul_sum, ← sum_sub_distrib]
          exact sum_congr rfl fun μ _ => by ring
        rw [h4, h1, h2, map_mul]
        linear_combination spectralValue (r ^ 2) v n κ (powerSum K 1) * h3
      · have h0 : ∀ μ, spectralValue (r ^ 2) v n μ (B κ) = 0 := fun μ => by
          rw [spectralValue, AlgHom.comp_apply,
            projection_eq_zero_of_isMacdonaldFunction (hB κ) hκ, map_zero]
        exact sum_eq_zero fun μ _ => by rw [h0, mul_zero]
    | zero => simp
    | add f g _ _ hf hg => simp only [map_add, mul_add, sum_add_distrib, hf, hg, add_zero]
    | smul a f _ hf =>
      simp only [map_smul, smul_eq_mul, mul_left_comm _ a, ← mul_sum, hf, mul_zero]
  have hind := (linearIndependent_monoidHom (MvPolynomial ℕ K) K).comp
    (fun μ : T => (spectralValue (r ^ 2) v n μ : MvPolynomial ℕ K →* K)) fun μ κ h =>
      Subtype.ext (eq_of_spectralValue_eq hgen (hlen μ μ.2) (hlen κ κ.2)
        (DFunLike.congr_fun h (powerSum K 1)))
  have hcoeff : ∀ μ ∈ T, c μ * spectralValue (r ^ 2) v n ⊥ (B μ) =
      ((v : K) ^ 2) ^ n * spectralValue (r ^ 2) v n ⊥ (B ν) * e μ := fun μ hμ =>
    sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hind (fun μ => c μ *
      spectralValue (r ^ 2) v n ⊥ (B μ) - ((v : K) ^ 2) ^ n * spectralValue (r ^ 2) v n ⊥ (B ν) *
        e μ) (funext fun f => (Finset.sum_apply _ _ _).trans ((sum_coe_sort T fun μ => (c μ *
          spectralValue (r ^ 2) v n ⊥ (B μ) - ((v : K) ^ 2) ^ n *
            spectralValue (r ^ 2) v n ⊥ (B ν) * e μ) * spectralValue (r ^ 2) v n μ f).trans
              (hform f))) ⟨μ, hμ⟩)
  refine ⟨n, hνn, fun μ hμ => ?_, fun μ j hrow => ?_⟩
  · by_contra h0
    have hμT : μ ∈ T := mem_union_left _ (Finsupp.mem_support_iff.2 h0)
    refine mul_ne_zero h0 (spectralValue_bot_ne_zero hgen (hB μ) (hlen μ hμT)) ?_
    rw [hcoeff μ hμT, he, sum_eq_zero fun j _ => ?_, mul_zero]
    by_cases hj : (j : ℕ) = 0 ∨ ν.rowLen j < ν.rowLen (j - 1)
    · obtain ⟨κ, hκ, hrow⟩ := exists_covBy_of_row hj
      refine if_neg fun h => hμ ?_
      rwa [show μ = κ from YoungDiagram.ext_rowLen fun a => by rw [h, hrow]]
    · rw [spectralWeight_eq_zero _ _ hj, ite_self]
  · have hμ : ν ⋖ μ := by
      have hj : (j : ℕ) = 0 ∨ ν.rowLen j < ν.rowLen (j - 1) := by
        by_contra! hj
        have h1 := μ.rowLen_anti (j - 1) j (Nat.sub_le _ _)
        rw [hrow, Function.update_self, Function.update_of_ne (by omega)] at h1
        omega
      obtain ⟨κ, hκ, hrow'⟩ := exists_covBy_of_row hj
      rwa [show μ = κ from YoungDiagram.ext_rowLen fun a => by rw [hrow, hrow']]
    rw [hcoeff μ (mem_union_right _ (YoungDiagram.mem_upperCovers.2 (YoungDiagram.covBy_iff.1 hμ))),
      he, sum_eq_single j (fun i _ hij => if_neg fun h => hij (Fin.ext ?_))
        (fun h => absurd (mem_univ j) h), if_pos hrow, mul_right_comm]
    by_contra hne
    have h1 := congrFun (hrow.symm.trans h) j
    rw [Function.update_self, Function.update_of_ne (Ne.symm hne)] at h1
    omega

end FurtherNotions.HilbertAction

end
