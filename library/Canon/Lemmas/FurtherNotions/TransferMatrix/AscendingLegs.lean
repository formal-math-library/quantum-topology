/-
The diagonal legs of the quasi-R-matrix on the positive prefundamental module of the category O*.
-/
import Canon.Lemmas.FurtherNotions.TransferMatrix.Ascending
import Canon.Lemmas.FurtherNotions.TransferMatrix.StringSum
import Canon.Lemmas.QuantumAffine.CategoryO.Series

/-!
# The diagonal legs on `R^+_{1,1}`

On the module `W_{N,q^{1-2N}}` of `sl(2)` the diagonal legs of the quasi-R-matrix are Baxter's
series times polynomials.

## Main statements

* `FurtherNotions.TransferMatrix.leg_bilateral_eq`: the scalar of the bilateral module.
* `FurtherNotions.TransferMatrix.leg_string`: the other legs, given the first one.
* `FurtherNotions.TransferMatrix.leg_ascending`: the diagonal legs on `R^+_{1,1}`.
-/

open Module TensorProduct QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine
open GarsideBaxter.Transfer
open QuantumGroup.CartanDatum (slTwo)
open scoped ModuleCat

namespace FurtherNotions.TransferMatrix

open GarsideBaxter.SlTwo RepModule

variable {q : ℂˣ} (hq : ¬ IsOfFinOrder q)

include hq in
/-- The module `L^+_{1,1}` has highest ℓ-weight `1 - z` and top `δ_0`. -/
theorem prefundamental_top :
    Borel.IsSimpleOfLWeight slTwo q (cat (prefundamentalRep hq 1))
        (Borel.prefundamentalLWeight 0 1 1) ∧
      toCat (prefundamentalRep hq 1) (Finsupp.single 0 1) ∈
        Borel.weightSpace slTwo q (cat (prefundamentalRep hq 1)) 1 := by
  refine ⟨CategoryO.isSimpleOfLWeight_of_linearEquiv (prefundamental_isSimpleOfLWeight hq 1)
    (catEquiv _), ?_⟩
  have h := (prefundamental_mem_weightSpace hq 1 1 (Finsupp.single 0 1)).2 fun j hj => by
    rw [(Finsupp.single_apply_ne_zero.1 hj).1]; simp
  simp only [Borel.weightSpace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff] at h ⊢
  intro i
  have := h i
  rw [← map_smul (RepModule.of _)] at this
  rw [← map_smul (toCat _)]
  exact this

variable {e₀ : borel slTwo q} {f₀ : QuantumLoop slTwo q}
  {Θ : (Option (Fin 1) → ℕ) → borel slTwo q ⊗[ℂ] QuantumLoop slTwo q}
  (hΘ : IsRaisingIntertwiner slTwo q e₀ f₀ Θ) {W : TypeOneModule slTwo q} {N : ℕ} {w : ℕ → W}
  {ψ : ℕ → W →ₗ[ℂ] ℂ} (hw : IsString e₀ N w ψ)
  {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (borel slTwo q) V]
  [IsScalarTower ℂ (borel slTwo q) V]

include hq hΘ hw

/-- The diagonal legs on `R^+_{1,1}`, given the first one. -/
theorem leg_string {v : ℕ → V} {f : PowerSeries ℂ}
    (hve : ∀ n, Borel.e slTwo q 0 • v n = (q : ℂ) ^ (2 * n) • v (n + 1))
    (hvf : ∀ n : ℕ, e₀ • v n =
      ((q : ℂ) ^ 2 * ((q : ℂ) ^ (2 * n))⁻¹ * stepValue q (n - 1)) • v (n - 1))
    (hf : ∀ m, leg (thetaMode V W Θ m) (ψ 0) (w 0) = PowerSeries.coeff m f • (1 : Module.End ℂ V))
    {j : ℕ} (hj : j ≤ N) (m n : ℕ) :
    leg (thetaMode V W Θ m) (ψ j) (w j) (v n) =
        PowerSeries.coeff m (f * stringSum q N PowerSeries.X j (heightWeight q · n)) • v n ∧
      leg (thetaMode V W Θ m) (ψ j) (W.loopEnd (Borel.e slTwo q 0) (w j)) (v n) =
        PowerSeries.coeff m (f * stringSumNext q N PowerSeries.X j (heightWeight q · n)) •
          Borel.e slTwo q 0 • v n := by
  have hQ := q.ne_zero
  set E := Algebra.lsmul ℂ ℂ V (Borel.e slTwo q 0) with hE
  set F := Algebra.lsmul ℂ ℂ V e₀ with hF
  have hEv (n) : E (v n) = (q : ℂ) ^ (2 * n) • v (n + 1) := hve n
  have hFv (n : ℕ) : F (v n) =
    ((q : ℂ) ^ 2 * ((q : ℂ) ^ (2 * n))⁻¹ * stepValue q (n - 1)) • v (n - 1) := hvf n
  have hFE (n : ℕ) : F (E (v n)) = stepValue q n • v n := by
    rw [hEv, map_smul, hFv, smul_smul]
    push_cast
    rw [add_sub_cancel_right, mul_add, pow_add]
    congr 1
    field_simp
  have hEF (n : ℕ) : E (F (v n)) = stepValue q (n - 1) • v n := by
    rw [hFv, map_smul, hEv, smul_smul]
    obtain _ | n := n
    · simp [stepValue]
    · rw [Nat.add_sub_cancel, mul_add, pow_add]
      congr 1
      field_simp
  induction j generalizing m n with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp [hf, stringSum, stringWeight_zero hq, heightWeight_zero, stringProd]
    · simp [hw.e_zero, stringSumNext]
  | succ j ih =>
    have hj' : j < N := hj
    replace ih := ih hj'.le
    have h1 (m n : ℕ) : stringCoeff q N j • leg (thetaMode V W Θ m) (ψ (j + 1)) (w j) (v n) =
        PowerSeries.coeff m (f * stringSumNext q N PowerSeries.X (j + 1) (heightWeight q · n)) •
          E (v n) := by
      have h := LinearMap.congr_fun (string_relation_some (V := V) hw hq hΘ hE.symm m j j) (v n)
      have h2 : leg (thetaMode V W Θ m) (ψ j) (w j) (E (v n)) = PowerSeries.coeff m
          (f * stringSum q N PowerSeries.X j (heightWeight q · (n + 1))) • E (v n) := by
        rw [hEv, map_smul, (ih m (n + 1)).1, smul_comm]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, (ih m n).1,
        (ih m n).2, map_smul, h2] at h
      rw [stringSumNext_succ hq PowerSeries.X hj' n, mul_sub, mul_add, map_sub, map_add,
        mul_smul_comm, mul_smul_comm, map_smul, map_smul, sub_smul, add_smul, smul_assoc,
        smul_assoc]
      exact eq_sub_of_add_eq h.symm
    have h3 (m n : ℕ) : leg (thetaMode V W Θ m) (ψ (j + 1))
        (W.loopEnd (Borel.e slTwo q 0) (w (j + 1))) (v n) = PowerSeries.coeff m
          (f * stringSumNext q N PowerSeries.X (j + 1) (heightWeight q · n)) • E (v n) := by
      rw [hw.e_succ, map_smul, LinearMap.smul_apply, h1]
    refine ⟨?_, h3 m n⟩
    have hc : stringCoeff q N j * (q : ℂ) ^ (2 - N : ℤ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (_root_.QuantumAffine.qInt_ne_zero hq (by omega))
        (_root_.QuantumAffine.qInt_ne_zero hq (by omega))) (zpow_ne_zero _ hQ)
    have hsum := stringSum_succ hq (PowerSeries.X (R := ℂ)) hj' n
    set Y := (q : ℂ) ^ (2 * (j + 1) - N : ℤ) • stepValue q n •
        stringSumNext q N (PowerSeries.X (R := ℂ)) (j + 1) (heightWeight q · n) -
      (q : ℂ) ^ (N - 2 * j : ℤ) • stepValue q (n - 1) •
        stringSumNext q N PowerSeries.X (j + 1) (heightWeight q · (n - 1)) with hY
    suffices h : (stringCoeff q N j * (q : ℂ) ^ (2 - N : ℤ)) •
        leg (thetaMode V W Θ m) (ψ (j + 1)) (w (j + 1)) (v n) =
          PowerSeries.coeff m (f * ((stringCoeff q N j * (q : ℂ) ^ (2 - N : ℤ)) •
            stringSum q N PowerSeries.X j (heightWeight q · n) + PowerSeries.X * Y)) • v n by
      refine smul_right_injective V hc (h.trans ?_)
      rw [stringCoeff, ← hsum, mul_smul_comm, map_smul, smul_assoc]
    obtain _ | m := m
    · have hC : slTwo.IsFiniteType := CartanDatum.isFiniteType_typeA 1
      have h := congrArg (stringCoeff q N j • · )
        (LinearMap.congr_fun (leg_relation_zero (V := V) hC hq hΘ (ψ (j + 1)) (w j)) (v n))
      have h4 := congrArg (fun φ => leg (thetaMode V W Θ 0) φ (w j) (v n)) (hw.coord_eZero j)
      simp only [map_smul, LinearMap.smul_apply, hw.eZero] at h4 h
      rw [h4, (ih 0 n).1, smul_smul] at h
      rw [h, mul_add, mul_left_comm, map_add, PowerSeries.coeff_zero_X_mul, add_zero, mul_smul_comm,
        map_smul, smul_assoc]
    · have h := LinearMap.congr_fun (string_relation_none (V := V) hw hq hΘ hF.symm m j j).2 (v n)
      have h4 : stringCoeff q N j • leg (thetaMode V W Θ m) (ψ (j + 1)) (w j) (F (v n)) =
          PowerSeries.coeff m (f * stringSumNext q N PowerSeries.X (j + 1)
            (heightWeight q · (n - 1))) • stepValue q (n - 1) • v n := by
        rw [← hEF, hFv, map_smul, smul_comm, h1, map_smul, smul_comm]
      have h5 : F (stringCoeff q N j • leg (thetaMode V W Θ m) (ψ (j + 1)) (w j) (v n)) =
          PowerSeries.coeff m (f * stringSumNext q N PowerSeries.X (j + 1)
            (heightWeight q · n)) • stepValue q n • v n := by
        rw [h1, map_smul, hFE]
      rw [map_smul] at h5
      simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, (ih (m + 1) n).1,
        smul_add] at h
      rw [mul_add, mul_left_comm, map_add, PowerSeries.coeff_succ_X_mul, mul_smul_comm, map_smul,
        hY, mul_sub, map_sub]
      simp only [mul_smul_comm, map_smul]
      linear_combination (norm := module) h - (q : ℂ) ^ (N - 2 * j : ℤ) • h4 +
        (q : ℂ) ^ (2 * (j + 1) - N : ℤ) • h5

variable (he₀ : (e₀ : QuantumLoop slTwo q) = toLoop _ q (k slTwo q (-1) 0 * x slTwo q (-1) 0 1))
  [IsSimpleModule (QuantumAffine slTwo q) W] {top : Fin 1 × ℂˣ →₀ ℤ}
  (hW : IsHighestMonomial slTwo q W (fun _ => N) top) (h1 : ψ 0 (w 0) = 1) {h : ℂ}
  (hh : Complex.exp h = q)

include he₀ hW h1 hh

/-- On the bilateral module the first diagonal leg is Baxter's series. -/
theorem leg_bilateral_eq (b : Basis ℤ ℂ V)
    (hbe : ∀ j, Borel.e slTwo q 0 • b j = (((q : ℂ) ^ 2)⁻¹ * stepValue q j) • b (j + 1))
    (hbf : ∀ j, e₀ • b j = ((q : ℂ) ^ 2) • b (j - 1)) (m : ℕ) :
    leg (thetaMode V W Θ m) (ψ 0) (w 0) =
      PowerSeries.coeff m (baxterSeries slTwo q top 0) • (1 : End ℂ V) := by
  have hC : slTwo.IsFiniteType := CartanDatum.isFiniteType_typeA 1
  have hw0 : w 0 ∈ QuantumAffine.weightSpace slTwo q W fun _ => N := fun i => by
    rw [Fin.eq_zero i, FurtherTheory.SlTwoNode.qPow_eq, ← GarsideBaxter.Baxter.loopEnd_toLoop_apply]
    exact (hw.k 1 0).trans (by simp)
  obtain ⟨hL, hv⟩ := prefundamental_top hq
  obtain ⟨f, hf0, hf⟩ := exists_prefundamental_map hq he₀ b hbe hbf
  refine leg_bilateral hq hΘ hw b hbe hbf
    (f := fun m => PowerSeries.coeff m (baxterSeries slTwo q top 0)) (fun m => ?_) m
  rw [← hf0, ← thetaMode_map hC hq hΘ f hf, leg_apply,
    thetaMode_prefundamental_top hC GarsideBaxter.SlTwo.slTwo_isIndecomposable (by rfl) hq hh hΘ hW
      (fun h0 => by simp [h0] at h1) hw0 hL hv m]
  simp [h1]

/-- **The diagonal legs on `R^+_{1,1}`**: Baxter's series times a polynomial. -/
theorem leg_ascending (v : Basis ℕ ℂ V)
    (hve : ∀ n, Borel.e slTwo q 0 • v n = (q : ℂ) ^ (2 * n) • v (n + 1))
    (hvf : ∀ n : ℕ, e₀ • v n =
      ((q : ℂ) ^ 2 * ((q : ℂ) ^ (2 * n))⁻¹ * stepValue q (n - 1)) • v (n - 1))
    {j : ℕ} (hj : j ≤ N) (m n : ℕ) :
    leg (thetaMode V W Θ m) (ψ j) (w j) (v n) = PowerSeries.coeff m (baxterSeries slTwo q top 0 *
      stringSum q N PowerSeries.X j (heightWeight q · n)) • v n := by
  have hC : slTwo.IsFiniteType := CartanDatum.isFiniteType_typeA 1
  obtain ⟨φ, hφ⟩ := exists_bilateralRep hq hΘ.1
  set b : Basis ℤ ℂ (cat φ) := Finsupp.basisSingleOne.map (toCat φ) with hb
  have hbj (j) : b j = toCat φ (Finsupp.single j 1) := by simp [hb]
  have hbe (j) : Borel.e slTwo q 0 • b j =
      (((q : ℂ) ^ 2)⁻¹ * stepValue q j) • b (j + 1) := by
    rw [hbj, hbj, smul_toCat, (hφ j).2.1, map_smul]
  have hbf (j) : e₀ • b j = ((q : ℂ) ^ 2) • b (j - 1) := by
    rw [hbj, hbj, smul_toCat, (hφ j).2.2, map_smul]
  obtain ⟨f, hf, hfe⟩ := exists_ascending_map hq b hbe hbf v hve hvf
  refine (leg_string hq hΘ hw hve hvf (fun m => ?_) hj m n).1
  ext x
  obtain ⟨x, rfl⟩ := hf x
  rw [← thetaMode_map hC hq hΘ f hfe, leg_bilateral_eq hq hΘ hw he₀ hW h1 hh b hbe hbf]
  simp

end FurtherNotions.TransferMatrix
