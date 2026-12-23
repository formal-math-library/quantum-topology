/-
The Drinfeld modes of nonnegative degree inside the Borel algebra.
-/
import Canon.Lemmas.GarsideBaxter.Borel.LoweringPart
import Canon.Lemmas.GarsideBaxter.Borel.NegativePart
import Canon.Lemmas.QuantumGroup.QuantumAffine.ExpCoeff
import Canon.QuantumGroup.QuantumAffineBorel

/-!
# Drinfeld modes in the Borel algebra

For a Cartan datum of finite type with indecomposable matrix and `q` no root of unity, the Borel
algebra is stable under the raising adjoint operators and contains the lowest vector `e_0 k_θ` of
the adjoint module of the `x⁻_{i,1}`; hence it contains the `x⁺_{i,r}` (`r ≥ 0`), the `x⁻_{i,r}`
(`r ≥ 1`), the `h_{i,r}` (`r ≥ 1`) and all `φ⁺_{i,n}`.

## Main statements

* `GarsideBaxter.Borel.lowerWord_mem_borel`, `loweringPart_le_borel`: the lowering part.
* `GarsideBaxter.Borel.xPlus_mem_borel`, `xMinus_mem_borel`, `h_mem_borel`, `phi_mem_borel`.
* `GarsideBaxter.Borel.toLoop_adF_highest`: `e_0 k_θ` is killed by every `ad f_i`.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine

namespace GarsideBaxter.Borel

variable {I : Type} {C : CartanDatum I} {q : ℂˣ}

/-- `q_i` is no root of unity when `q` is none. -/
theorem not_isOfFinOrder_qPow (hq : ¬ IsOfFinOrder q) (i : I) :
    ¬ IsOfFinOrder (qPow C q i) := fun h =>
  hq (IsOfFinOrder.of_pow h (C.d_pos i).ne')

/-- A coefficient of the exponential is the last entry of the series up to the earlier ones. -/
theorem expCoeff_sub_mem {A : Type*} [Ring A] [Algebra ℂ A] (S : Subalgebra ℂ A) {a : ℕ → A}
    {n : ℕ} (hn : n ≠ 0) (ha : ∀ m < n, a m ∈ S) : expCoeff a n - a n ∈ S := by
  have hsplit : expCoeff a n - a n = expCoeff a n - expCoeff (Function.update 0 n (a n)) n := by
    congr 1
    rw [expCoeff, Finset.sum_eq_single 1]
    · simp [hn]
    · intro l _ hl
      rcases l with _ | _ | l
      · simp [hn]
      · exact absurd rfl hl
      · rw [pow_succ, pow_succ, mul_assoc, PowerSeries.coeff_mul,
          Finset.sum_eq_zero fun p hp => ?_, smul_zero]
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        rw [PowerSeries.coeff_mul, Finset.sum_eq_zero fun r hr => ?_, mul_zero]
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hr
        simp only [PowerSeries.coeff_mk]
        rcases eq_or_ne r.1 0 with h1 | h1
        · simp [h1]
        rcases eq_or_ne r.2 0 with h2 | h2
        · simp [h2]
        rw [if_neg h1, Function.update_of_ne (by omega), Pi.zero_apply, zero_mul]
    · intro h
      exact absurd (Finset.mem_range.2 (by omega)) h
  rw [hsplit, expCoeff, expCoeff, ← Finset.sum_sub_distrib]
  refine sum_mem fun l _ => ?_
  rw [← smul_sub]
  refine S.smul_mem ?_ _
  rcases l with _ | _ | l
  · simp
  · simp [hn]
  · -- only earlier entries enter a product of two or more
    have key : ∀ (b : ℕ → A) (l p : ℕ), (∀ m, m + l ≤ p → b m ∈ S) →
        PowerSeries.coeff p ((PowerSeries.mk fun m => if m = 0 then 0 else b m) ^ (l + 1)) ∈ S := by
      intro b l
      induction l with
      | zero =>
        intro p hb
        rw [pow_one, PowerSeries.coeff_mk]
        split_ifs
        exacts [zero_mem S, hb p (by omega)]
      | succ l ih =>
        intro p hb
        rw [pow_succ, PowerSeries.coeff_mul]
        refine sum_mem fun r hr => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hr
        rw [PowerSeries.coeff_mk]
        rcases eq_or_ne r.2 0 with h2 | h2
        · simp [h2]
        rcases lt_or_ge r.1 (l + 1) with h1 | h1
        · have hz : PowerSeries.coeff r.1
              ((PowerSeries.mk fun m => if m = 0 then 0 else b m) ^ (l + 1)) = 0 := by
            refine PowerSeries.X_pow_dvd_iff.1 ?_ r.1 h1
            obtain ⟨ψ, hψ⟩ := PowerSeries.X_dvd_iff.2
              (show PowerSeries.constantCoeff (PowerSeries.mk fun m => if m = 0 then 0 else b m) = 0
                by simp)
            rw [hψ, (PowerSeries.commute_X ψ).symm.mul_pow]
            exact dvd_mul_right _ _
          rw [hz, zero_mul]
          exact zero_mem S
        rw [if_neg h2]
        exact mul_mem (ih _ fun m hm => hb m (by omega)) (hb _ (by omega))
    refine sub_mem (key a (l + 1) n fun m hm => ha m (by omega)) (key _ (l + 1) n fun m hm => ?_)
    rw [Function.update_of_ne (by omega)]
    exact zero_mem S

variable [Fintype I] [DecidableEq I]

/-- There is a path to the highest root. -/
theorem exists_isHighestRootPath (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) : ∃ l j, IsHighestRootPath C l j := by
  have hθ := hC.isGreatest_highestRoot hind
  have hnn : 0 ≤ C.highestRoot := fun i => by
    have hi : (Pi.single i 1 : I → ℤ) ∈ C.roots :=
      ⟨_, ⟨i, Pi.single_eq_same i 1, fun j hj => Pi.single_eq_of_ne hj 1⟩,
        Relation.ReflTransGen.refl⟩
    have := hθ.2 hi i
    simp only [Pi.single_eq_same, Pi.zero_apply] at this ⊢
    omega
  obtain ⟨l, j, -, -, hsum, hsuf, -⟩ :=
    exists_root_commutator.{0} (q := q) hC (not_isOfFinOrder_qPow hq) hθ.1 hnn
  exact ⟨l, j, hsuf, hsum⟩

/-- The Borel algebra is stable under the raising adjoint operators. -/
theorem adE_mem_borel (i : I) {y : QuantumLoop C q} (hy : y ∈ borel C q) :
    adE C q i y ∈ borel C q := by
  rw [show adE C q i y = Adjoint.adE (toLoop C q) i y from rfl, Adjoint.adE_apply]
  exact mul_mem (sub_mem (mul_mem (QuantumAffine.Borel.e C q i).2 hy)
    (mul_mem hy (QuantumAffine.Borel.e C q i).2)) (QuantumAffine.Borel.k C q (-1) i).2

/-- The image of the iterated bracket is `e_0 k_θ`. -/
theorem lowerWord_eq_eZero_mul (l : List I) (j : I) :
    lowerWord C q l j = toLoop C q (eZero C q l j) * toLoop C q (kTheta C q l j 1) := by
  rw [← toLoop_foldr_wOperator]
  rw [← map_mul, eZero, mul_assoc, kTheta, kTheta, ← Units.val_mul, ← kMonomial_add,
    show (Finsupp.equivFunOnFinite.symm fun a => ((-1 : ℤˣ) : ℤ) * pathSum l j a) +
      (Finsupp.equivFunOnFinite.symm fun a => ((1 : ℤˣ) : ℤ) * pathSum l j a) = 0 from
      Finsupp.ext fun a => by simp,
    kMonomial_zero, Units.val_one, mul_one]

/-- `e_0 k_θ` lies in the Borel algebra. -/
theorem lowerWord_path_mem_borel {l : List I} {j : I} (hpath : IsHighestRootPath C l j) :
    lowerWord C q l j ∈ borel C q := by
  rw [lowerWord_eq_eZero_mul]
  exact mul_mem (Algebra.subset_adjoin (Or.inr (Or.inr ⟨l, j, hpath, rfl⟩)))
    (toLoop_kMonomial_mem_borel C q _)

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
include hC hind hq

/-- **`e_0 k_θ` is killed by every lowering adjoint operator.** -/
theorem toLoop_adF_highest {l : List I} {j : I} (hpath : IsHighestRootPath C l j) (i : I) :
    adF C q i (toLoop C q (eZero C q l j) * toLoop C q (kTheta C q l j 1)) = 0 := by
  rw [← lowerWord_eq_eZero_mul]
  exact Adjoint.adF_foldr_highest toLoop_cHalf hC (not_isOfFinOrder_qPow hq) hind hpath i

/-- **The Borel algebra contains every iterated bracket of the `x⁻_{i,1}`.** -/
theorem lowerWord_mem_borel (l : List I) (j : I) : lowerWord C q l j ∈ borel C q := by
  obtain ⟨l', j', hpath⟩ := exists_isHighestRootPath hC hind hq
  exact Adjoint.foldr_x_mem_of_adE_stable toLoop_cHalf hC (not_isOfFinOrder_qPow hq) hind hpath
    (Subalgebra.toSubmodule (borel C q)) (fun a y hy => adE_mem_borel a hy)
    (lowerWord_path_mem_borel hpath) l j

/-- The Borel algebra contains `x⁻_{i,1}`. -/
theorem xMinus_one_mem_borel (i : I) : toLoop C q (x C q (-1) i 1) ∈ borel C q :=
  lowerWord_mem_borel hC hind hq [] i

/-- The Borel algebra contains `h_{i,1}`. -/
theorem h_one_mem_borel (i : I) : toLoop C q (h C q i ⟨1, one_ne_zero⟩) ∈ borel C q := by
  rw [← Adjoint.adE_x toLoop_cHalf (not_isOfFinOrder_qPow hq)]
  exact adE_mem_borel i (xMinus_one_mem_borel hC hind hq i)

/-- The bracket with `h_{i,1}` shifts the modes inside the Borel algebra. -/
theorem x_succ_mem_borel {s : ℤˣ} {i : I} {r : ℤ} (h : toLoop C q (x C q s i r) ∈ borel C q) :
    toLoop C q (x C q s i (r + 1)) ∈ borel C q := by
  have hne : ((s : ℤ) : ℂ) * qInt (qPow C q i) 2 ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.2 s.ne_zero)
      (qInt_ne_zero (not_isOfFinOrder_qPow hq i) two_ne_zero)
  have hh := h_one_mem_borel hC hind hq i
  have e := sub_mem (mul_mem hh h) (mul_mem h hh)
  rw [map_h_commutator_x toLoop_cHalf, C.cartan_diag, add_comm] at e
  simp only [Int.cast_one, inv_one, one_mul, mul_one] at e
  have := Subalgebra.smul_mem _ e (((s : ℤ) : ℂ) * qInt (qPow C q i) 2)⁻¹
  rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at this

/-- **The Borel algebra contains the `x⁺_{i,r}`, `r ≥ 0`.** -/
theorem xPlus_mem_borel (i : I) {r : ℤ} (hr : 0 ≤ r) :
    toLoop C q (x C q 1 i r) ∈ borel C q := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hr
  induction n with
  | zero => exact (QuantumAffine.Borel.e C q i).2
  | succ n ih =>
    push_cast
    exact x_succ_mem_borel hC hind hq (ih (Int.natCast_nonneg n))

/-- **The Borel algebra contains the `x⁻_{i,r}`, `r ≥ 1`.** -/
theorem xMinus_mem_borel (i : I) {r : ℤ} (hr : 1 ≤ r) :
    toLoop C q (x C q (-1) i r) ∈ borel C q := by
  obtain ⟨n, hn⟩ := Int.le.dest hr
  subst hn
  induction n with
  | zero => simpa using xMinus_one_mem_borel hC hind hq i
  | succ n ih =>
    push_cast
    rw [← add_assoc]
    exact x_succ_mem_borel hC hind hq (ih (by omega))

/-- **The Borel algebra contains every `φ⁺_{i,n}`.** -/
theorem phi_mem_borel (i : I) (n : ℤ) : toLoop C q (phi C q 1 i n) ∈ borel C q := by
  rcases lt_trichotomy n 0 with h | rfl | h
  · rw [phi_eq_zero i (by simpa using h), map_zero]; exact zero_mem _
  · rw [phi_zero]; exact (QuantumAffine.Borel.k C q 1 i).2
  · have hne : (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0 := by
      rw [Units.val_inv_eq_inv_val]
      exact sub_inv_ne_zero_of_not_isOfFinOrder (not_isOfFinOrder_qPow hq i)
    have h1 := xPlus_mem_borel hC hind hq i (r := n - 1) (by omega)
    have h2 := xMinus_one_mem_borel hC hind hq i
    have e := sub_mem (mul_mem h1 h2) (mul_mem h2 h1)
    rw [map_x_commutator toLoop_cHalf, sub_add_cancel,
      phi_eq_zero i (s := -1) (n := n) (by simpa using h), map_zero, sub_zero] at e
    have := Subalgebra.smul_mem _ e ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))
    rwa [smul_smul, mul_inv_cancel₀ hne, one_smul] at this

/-- **The Borel algebra contains the `h_{i,r}`, `r ≥ 1`.** -/
theorem h_mem_borel (i : I) (r : {r : ℤ // r ≠ 0}) (hr : 0 < (r : ℤ)) :
    toLoop C q (h C q i r) ∈ borel C q := by
  obtain ⟨r, hr0⟩ := r
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hr)
  clear hr
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hn : n ≠ 0 := by simpa using hr0
    set δ : ℂ := (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) with hδ
    have hne : δ ≠ 0 := by
      rw [hδ, Units.val_inv_eq_inv_val]
      exact sub_inv_ne_zero_of_not_isOfFinOrder (not_isOfFinOrder_qPow hq i)
    set a : ℕ → QuantumLoop C q := fun m =>
      if hm : m = 0 then 0 else δ • toLoop C q (h C q i ⟨m, by simpa using hm⟩) with hadef
    have ha : ∀ m < n, a m ∈ borel C q := fun m hm => by
      by_cases hm0 : m = 0
      · simp [a, hm0]
      · simp only [a, dif_neg hm0]
        exact Subalgebra.smul_mem _ (ih m hm (by simpa using hm0)) δ
    have hphi : toLoop C q (phi C q 1 i (n : ℤ)) =
        toLoop C q (QuantumAffine.k C q 1 i) * expCoeff a n := by
      rw [phi, freePhi, if_pos (by simp), map_mul, map_mul, map_expCoeff, map_expCoeff]
      refine congrArg₂ (· * ·) rfl ?_
      simp only [Units.val_one, one_mul, Int.toNat_natCast, Int.cast_one]
      refine congrArg (fun b => expCoeff b n) (funext fun m => ?_)
      by_cases hm : m = 0 <;> simp [a, hm, h, hδ]
    have e := mul_mem (QuantumAffine.Borel.k C q (-1) i).2
      (phi_mem_borel hC hind hq i (n : ℤ))
    rw [hphi, QuantumAffine.Borel.k, ← mul_assoc, ← map_mul,
      show QuantumAffine.k C q (-1) i * QuantumAffine.k C q 1 i = 1 by
        simpa using k_mul_k_neg (C := C) (q := q) (-1) i, map_one, one_mul] at e
    have e2 := sub_mem e (expCoeff_sub_mem (borel C q) hn ha)
    rw [sub_sub_cancel] at e2
    simp only [hadef, dif_neg hn] at e2
    have := Subalgebra.smul_mem _ e2 δ⁻¹
    rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at this

/-- **The lowering part lies in the Borel algebra.** -/
theorem loweringPart_le_borel : loweringPart C q ≤ borel C q :=
  loweringPart_le (fun j _ hr => xMinus_mem_borel hC hind hq j hr)
    (lowerWord_mem_borel hC hind hq)

/-- **The Cartan part lies in the Borel algebra.** -/
theorem cartanPart_le_borel : cartanPart C q ≤ borel C q :=
  Algebra.adjoin_le <| by
    rintro _ ⟨i, r, hr, rfl⟩
    exact h_mem_borel hC hind hq i r hr

end GarsideBaxter.Borel
