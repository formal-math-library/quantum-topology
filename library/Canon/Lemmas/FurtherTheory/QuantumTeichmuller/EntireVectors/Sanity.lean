import Canon.Lemmas.FurtherTheory.QuantumTeichmuller.EntireVectors
import Canon.Lemmas.FurtherTheory.QuantumTeichmuller.IncompleteSystem
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Tests of entire orbits

The phases `exp (i n t)` on the square summable sequences are the one-parameter group of the number
operator.  A sequence has an entire orbit if and only if it decreases faster than every geometric
sequence.  In the Schrödinger representation the vectors with an entire orbit are dense and not all
vectors.
-/

namespace FurtherTheory.WeylOrbit

open Complex MeasureTheory
open scoped ContDiff

/-- Example. The orbit of `1` under the phases `exp (i v)` extends to `exp (i u)`. -/
theorem isEntireOrbit_phase :
    IsEntireOrbit (fun v : Unit → ℝ => cexp (v () * I) • (1 : ℂ →L[ℂ] ℂ)) 1
      fun u => cexp (u () * I) :=
  ⟨by fun_prop, fun v => (mul_one _).symm⟩

/-- Property. On a complete space a vector has at most one entire orbit. -/
theorem isEntireOrbit_unique {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [CompleteSpace H] {W : (Unit → ℝ) → H →L[ℂ] H} {x : H} {F G : (Unit → ℂ) → H}
    (hF : IsEntireOrbit W x F) (hG : IsEntireOrbit W x G) : F = G :=
  (IsEntireOrbit.eq_extendedOrbit (x := ⟨x, F, hF⟩) hF).symm.trans
    (IsEntireOrbit.eq_extendedOrbit (x := ⟨x, F, hF⟩) hG)

/-- The group of the number operator exists. -/
theorem exists_numberPhase :
    ∃ W : (Unit → ℝ) → lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2,
      ∀ v x (n : ℕ), W v x n = cexp (n * v () * I) * x n := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  have hn : ∀ (v : Unit → ℝ) (n : ℕ) (z : ℂ), ‖cexp (n * v () * I) * z‖ = ‖z‖ := fun v n z => by
    rw [norm_mul, show (n * v () * I : ℂ) = ((n * v () : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I, one_mul]
  have hmem : ∀ (v : Unit → ℝ) (x : lp (fun _ : ℕ => ℂ) 2),
      Memℓp (fun n : ℕ => cexp (n * v () * I) * x n) 2 := fun v x => memℓp_gen (by
    simpa only [hn] using (lp.memℓp x).summable hp)
  refine ⟨fun v => LinearMap.mkContinuous
    { toFun := fun x => ⟨fun n => cexp (n * v () * I) * x n, hmem v x⟩
      map_add' := fun x y => lp.ext <| funext fun n => mul_add _ _ _
      map_smul' := fun c x => lp.ext <| funext fun n => mul_left_comm _ _ _ } 1 fun x => ?_,
    fun v x n => rfl⟩
  rw [one_mul]
  refine lp.norm_le_of_tsum_le hp (norm_nonneg x) (le_of_eq ?_)
  rw [lp.norm_rpow_eq_tsum hp]
  exact tsum_congr fun n => congrArg (· ^ _) (hn v n _)

section NumberOperator

variable {W : (Unit → ℝ) → lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2}

/-- Example. An eigenvector of the number operator has the orbit `exp (i n u)`. -/
theorem isEntireOrbit_single (hW : ∀ v x (n : ℕ), W v x n = cexp (n * v () * I) * x n) (n : ℕ) :
    IsEntireOrbit W (lp.single 2 n 1) fun u => cexp (n * u () * I) • lp.single 2 n 1 := by
  refine ⟨(by fun_prop : ContDiff ℂ ∞ fun u : Unit → ℂ => cexp (n * u () * I)).smul
    contDiff_const, fun v => lp.ext (funext fun m => ?_)⟩
  rw [hW]
  by_cases h : m = n
  · rw [h]
    rfl
  · rw [lp.coeFn_smul, Pi.smul_apply, lp.single_apply_ne _ _ _ h, smul_zero, mul_zero]

/-- A sequence has an entire orbit under the group of the number operator if and only if its
products with all geometric sequences are square summable. -/
theorem exists_isEntireOrbit_iff (hW : ∀ v x (n : ℕ), W v x n = cexp (n * v () * I) * x n)
    (x : lp (fun _ : ℕ => ℂ) 2) : (∃ F, IsEntireOrbit W x F) ↔
      ∀ r : ℝ, 0 < r → Memℓp (fun n => (r : ℂ) ^ n * x n) 2 := by
  refine ⟨fun ⟨F, hF⟩ r hr => ?_, fun h => ?_⟩
  · have key : (fun n => (r : ℂ) ^ n * x n) = F fun _ => -I * Real.log r := funext fun n => by
      have h1 : (fun z : ℂ => F (fun _ => z) n) = fun z => cexp (n * z * I) * x n :=
        eq_of_forall_ofReal
          ((lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 n).differentiable.comp
            ((hF.contDiff.differentiable (by simp)).comp (by fun_prop))) (by fun_prop) fun t => by
          have h2 := hF.apply_real fun _ => t
          simp only [h2, hW]
      refine Eq.trans ?_ (congrFun h1 _).symm
      show _ = cexp (n * (-I * Real.log r) * I) * x n
      rw [show (n * (-I * Real.log r) * I : ℂ) = n * ((Real.log r : ℝ) : ℂ) by
        linear_combination (-(n : ℂ) * Real.log r) * I_sq, exp_nat_mul, ← ofReal_exp,
        Real.exp_log hr]
    rw [key]
    exact lp.memℓp _
  · have hd : Differentiable ℂ fun w : ℂ => ∑' n : ℕ, cexp (n * w * I) • lp.single 2 n (x n) := by
      intro w
      set R := ‖w‖ + 1 with hR
      set y : lp (fun _ : ℕ => ℂ) 2 := ⟨_, h (Real.exp (R + 1)) (Real.exp_pos _)⟩ with hy
      refine (differentiableOn_tsum_of_summable_norm (u := fun n => ‖y‖ * Real.exp (-1) ^ n)
        ((summable_geometric_of_lt_one (Real.exp_pos _).le (by simp)).mul_left _)
        (fun n => (by fun_prop : Differentiable ℂ fun w : ℂ => cexp (n * w * I)).differentiableOn
          |>.smul_const _) Metric.isOpen_ball fun n z hz => ?_).differentiableAt
        (Metric.isOpen_ball.mem_nhds (show w ∈ Metric.ball 0 R by simp [hR]))
      have h1 : ‖cexp (n * z * I)‖ ≤ Real.exp R ^ n := by
        rw [norm_exp, ← Real.exp_nat_mul, Real.exp_le_exp, mul_assoc,
          ← ofReal_natCast, re_ofReal_mul]
        refine mul_le_mul_of_nonneg_left ((re_le_norm _).trans ?_) n.cast_nonneg
        simpa using (mem_ball_zero_iff.1 hz).le
      have h2 : Real.exp (R + 1) ^ n * ‖x n‖ ≤ ‖y‖ := by
        have := lp.norm_apply_le_norm two_ne_zero y n
        rwa [hy, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at this
      rw [norm_smul, lp.norm_single (by norm_num)]
      refine (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans ?_
      have h3 : Real.exp R ^ n = Real.exp (R + 1) ^ n * Real.exp (-1) ^ n := by
        rw [← mul_pow, ← Real.exp_add, add_neg_cancel_right]
      rw [h3, mul_right_comm]
      exact mul_le_mul_of_nonneg_right h2 (pow_nonneg (Real.exp_pos _).le _)
    refine ⟨_, (hd.contDiff (n := ∞)).comp (by fun_prop : ContDiff ℂ ∞ fun u : Unit → ℂ => u ()),
      fun v => ?_⟩
    refine (tsum_congr fun n => ?_).trans (lp.hasSum_single ENNReal.ofNat_ne_top (W v x)).tsum_eq
    rw [hW]
    exact (lp.single_smul (E := fun _ : ℕ => ℂ) 2 n (cexp (n * v () * I)) (x n)).symm

/-- Example. The coefficients `1 / n!` of a coherent state have an entire orbit. -/
theorem exists_isEntireOrbit_factorial (hW : ∀ v x (n : ℕ), W v x n = cexp (n * v () * I) * x n)
    {x : lp (fun _ : ℕ => ℂ) 2} (hx : ∀ n, x n = (n.factorial : ℂ)⁻¹) :
    ∃ F, IsEntireOrbit W x F := by
  refine (exists_isEntireOrbit_iff hW x).2 fun r hr => Memℓp.of_exponent_ge (q := 1)
    (memℓp_gen ?_) one_le_two
  simpa [hx, abs_of_pos hr, div_eq_mul_inv] using Real.summable_pow_div_factorial r

/-- Non-example. The orbit of the sequence `2⁻ⁿ` is analytic on the real line, and has no entire
extension. -/
theorem not_isEntireOrbit_geometric (hW : ∀ v x (n : ℕ), W v x n = cexp (n * v () * I) * x n)
    {x : lp (fun _ : ℕ => ℂ) 2} (hx : ∀ n, x n = 2⁻¹ ^ n) (F : (Unit → ℂ) → _) :
    ¬ IsEntireOrbit W x F := fun hF => by
  have h := (exists_isEntireOrbit_iff hW x).1 ⟨F, hF⟩ 2 two_pos
  have h1 := (h.summable (by norm_num)).tendsto_atTop_zero
  have h2 : (fun n : ℕ => ‖((2 : ℝ) : ℂ) ^ n * x n‖ ^ (2 : ENNReal).toReal) = fun _ => 1 :=
    funext fun n => by
      rw [hx, ← mul_pow, ofReal_ofNat, mul_inv_cancel₀ two_ne_zero, one_pow, norm_one,
        Real.one_rpow]
  rw [h2] at h1
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

end NumberOperator

/-- In the Schrödinger representation, by the translations and the characters of the line, the
vectors with an entire orbit are dense, and some vector has none. -/
theorem dense_and_exists_not_schrodinger {W : (Fin 2 → ℝ) → _}
    (h : W = fun v => WeylSystem.schrodinger (fun _ : Unit => v 0, fun _ => v 1)) :
    Dense {x | ∃ F, IsEntireOrbit W x F} ∧ ∃ x, ∀ F, ¬ IsEntireOrbit W x F := by
  subst h
  set W := fun v : Fin 2 → ℝ => WeylSystem.schrodinger (fun _ : Unit => v 0, fun _ => v 1)
  have hS := WeylSystem.weylSystem_schrodinger (ι := Unit)
  have hW : ∀ u v, W u * W v = cexp ((-∑ e, ∑ f, u e * v f *
      (!![0, 1 / 2; -1 / 2, 0] : Matrix (Fin 2) (Fin 2) ℝ) e f : ℝ) * I) • W (u + v) := fun u v => by
    refine (hS.map_mul _ _).trans ?_
    congr 3
    simp [WeylSystem.stdForm, Fin.sum_univ_two]
    ring
  have h0 : W 0 = 1 := hS.map_zero
  refine ⟨dense_entireVectors hW (fun u => by simp [Fin.sum_univ_two]; ring) h0
    (fun v x => hS.norm_map _ _) fun x => ?_, ?_⟩
  · exact (hS.continuous_apply x).comp (by fun_prop)
  · have : Nontrivial (Lp ℂ 2 (volume : Measure (Unit → ℝ))) := by
      refine ⟨indicatorConstLp 2 (measurableSet_Icc (a := 0) (b := 1))
        isCompact_Icc.measure_lt_top.ne 1, 0, fun h => ?_⟩
      have h1 := congrArg norm h
      rw [norm_indicatorConstLp (by simp) (by simp)] at h1
      simp [Measure.real, Real.volume_Icc_pi] at h1
    have h1 := entireVectors_ne_top hW h0 (fun v x => hS.norm_map _ _) (u := ![1, 0])
      (v := ![0, 1]) (by simp [Fin.sum_univ_two, neg_div]) (by simp [Fin.sum_univ_two])
    by_contra! h
    exact h1 (eq_top_iff.2 fun x _ => h x)

end FurtherTheory.WeylOrbit
