import Canon.KZ.Holonomy
import Canon.KZ.Monodromy
import Canon.Lemmas.KZ.IteratedIntegral
import Canon.Lemmas.RingTheory.GradedCompletionLogExp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Iterated integrals for the Kontsevich integral of a braid

* `Published3.BraidIntegral.iteratedIntegral_const`: the iterated integrals of a constant.
* `Published3.BraidIntegral.iteratedIntegral_two_add_swap`: the two iterated integrals of two
  functions add up to the product of the integrals.
* `Published3.BraidIntegral.pullbackCoeff_exp_zero_one` and the two lemmas after it: the
  coefficients of the Knizhnik–Zamolodchikov form along a path on which one of three points moves on
  a line.
* `Published3.BraidIntegral.exists_pos_iteratedIntegral_sub`: for this path the two iterated
  integrals of length two differ.
* `Published3.BraidIntegral.sum_pairings_one_halfTurn`: the integrals of length one of the half turn
  of the first two of three points.
-/

open MeasureTheory intervalIntegral

namespace Published3.BraidIntegral

open KZ

/-- The iterated integrals of a constant. -/
theorem iteratedIntegral_const (a : ℂ) (k : ℕ) (t : ℝ) :
    iteratedIntegral k (fun _ _ => a) 0 t = (a * t) ^ k / k.factorial := by
  induction k generalizing t with
  | zero => simp [iteratedIntegral]
  | succ k ih =>
    have e : Fin.init (fun (_ : Fin (k + 1)) (_ : ℝ) => a) = fun _ _ => a := rfl
    have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => (a * s) ^ (k + 1) / (k + 1).factorial)
        ((a * s) ^ k / k.factorial * a) s := fun s => by
      have h1 : HasDerivAt (fun s : ℝ => a * (s : ℂ)) a s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul a
      refine ((h1.pow (k + 1)).div_const _).congr_deriv ?_
      have hk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
      have hk' : ((k : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k
      rw [Nat.factorial_succ, Nat.add_sub_cancel]
      push_cast
      field_simp
    rw [iteratedIntegral, e]
    simp only [ih]
    rw [integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp

/-- The two iterated integrals of two continuous functions add up to the product of the
integrals. -/
theorem iteratedIntegral_two_add_swap {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (t : ℝ) : iteratedIntegral 2 ![f, g] 0 t + iteratedIntegral 2 ![g, f] 0 t =
      (∫ s in (0 : ℝ)..t, f s) * ∫ s in (0 : ℝ)..t, g s := by
  have hF : ∀ s, HasDerivAt (fun s => ∫ u in (0 : ℝ)..s, f u) (f s) s := fun s =>
    integral_hasDerivAt_right (hf.intervalIntegrable _ _) (hf.stronglyMeasurableAtFilter _ _)
      hf.continuousAt
  have hG : ∀ s, HasDerivAt (fun s => ∫ u in (0 : ℝ)..s, g u) (g s) s := fun s =>
    integral_hasDerivAt_right (hg.intervalIntegrable _ _) (hg.stronglyMeasurableAtFilter _ _)
      hg.continuousAt
  have hFc : Continuous fun s => ∫ u in (0 : ℝ)..s, f u :=
    continuous_iff_continuousAt.2 fun s => (hF s).continuousAt
  have hGc : Continuous fun s => ∫ u in (0 : ℝ)..s, g u :=
    continuous_iff_continuousAt.2 fun s => (hG s).continuousAt
  have h := integral_deriv_mul_eq_sub (a := 0) (b := t) (fun s _ => hF s) (fun s _ => hG s)
    (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
  have e : ∀ p q : ℝ → ℂ, iteratedIntegral 2 ![p, q] 0 t =
      ∫ s in (0 : ℝ)..t, (∫ u in (0 : ℝ)..s, p u) * q s := fun p q => by
    simp [iteratedIntegral, Fin.init]
  have i1 : IntervalIntegrable (fun s => (∫ u in (0 : ℝ)..s, f u) * g s) volume 0 t :=
    (hFc.mul hg).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun s => (∫ u in (0 : ℝ)..s, g u) * f s) volume 0 t :=
    (hGc.mul hf).intervalIntegrable _ _
  rw [e, e, ← integral_add i1 i2]
  rw [integral_same, zero_mul, sub_zero] at h
  rw [← h]
  refine integral_congr fun s _ => ?_
  ring

/-- The velocity of the path on which the first of three points moves from `1` to the right. -/
theorem hasDerivAt_exp_path (s : ℝ) :
    HasDerivAt (fun t : ℝ => ![Complex.exp t, 0, -1]) ![Complex.exp s, 0, 0] s := by
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · exact (Complex.hasDerivAt_exp s).comp_ofReal
  · exact hasDerivAt_const s (0 : ℂ)
  · exact hasDerivAt_const s (-1 : ℂ)

/-- Along the path on which the first of three points moves from `1` to the right, the coefficient
of the first two points is constant. -/
theorem pullbackCoeff_exp_zero_one (s : ℝ) :
    pullbackCoeff 3 (fun t : ℝ => ![Complex.exp t, 0, -1]) ⟨(0, 1), by decide⟩ s =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ := by
  rw [pullbackCoeff, (hasDerivAt_exp_path s).deriv]
  simp [Complex.exp_ne_zero]

/-- Along this path the coefficient of the first and the last point grows. -/
theorem pullbackCoeff_exp_zero_two (s : ℝ) :
    pullbackCoeff 3 (fun t : ℝ => ![Complex.exp t, 0, -1]) ⟨(0, 2), by decide⟩ s =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ((Real.exp s / (Real.exp s + 1) : ℝ) : ℂ) := by
  rw [pullbackCoeff, (hasDerivAt_exp_path s).deriv]
  simp

/-- Along this path the coefficient of the last two points is zero. -/
theorem pullbackCoeff_exp_one_two (s : ℝ) :
    pullbackCoeff 3 (fun t : ℝ => ![Complex.exp t, 0, -1]) ⟨(1, 2), by decide⟩ s = 0 := by
  rw [pullbackCoeff, (hasDerivAt_exp_path s).deriv]
  simp

/-- The function `exp / (exp + 1)` is strictly increasing. -/
theorem strictMono_exp_div : StrictMono fun s : ℝ => Real.exp s / (Real.exp s + 1) := by
  intro a b hab
  have ha := Real.exp_pos a
  have hb := Real.exp_pos b
  have h := Real.exp_lt_exp.2 hab
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- The mean of a strictly increasing continuous function up to a time is smaller than its value at
this time. -/
theorem integral_lt_mul {σ : ℝ → ℝ} (hσ : Continuous σ) (hm : StrictMono σ) {s : ℝ} (hs : 0 < s) :
    ∫ u in (0 : ℝ)..s, σ u < s * σ s := by
  have h := integral_lt_integral_of_continuousOn_of_le_of_exists_lt (f := σ) (g := fun _ => σ s) hs
    hσ.continuousOn continuousOn_const (fun x hx => hm.monotone hx.2)
    ⟨0, Set.left_mem_Icc.2 hs.le, hm hs⟩
  simpa using h

/-- Along this path the two iterated integrals of length two of the first coefficients differ: with
the constant coefficient at the earlier time the integral is smaller. -/
theorem exists_pos_iteratedIntegral_sub :
    ∃ r : ℝ, 0 < r ∧
      iteratedIntegral 2 ![pullbackCoeff 3 (fun t : ℝ => ![Complex.exp t, 0, -1])
        ⟨(0, 1), by decide⟩,
          pullbackCoeff 3 (fun t : ℝ => ![Complex.exp t, 0, -1]) ⟨(0, 2), by decide⟩] 0 1 -
        iteratedIntegral 2
          ![pullbackCoeff 3 (fun t : ℝ => ![Complex.exp t, 0, -1]) ⟨(0, 2), by decide⟩,
            pullbackCoeff 3 (fun t : ℝ => ![Complex.exp t, 0, -1]) ⟨(0, 1), by decide⟩] 0 1 =
      -(r : ℂ) := by
  set σ : ℝ → ℝ := fun s => Real.exp s / (Real.exp s + 1) with hσd
  have hσ : Continuous σ := Real.continuous_exp.div (Real.continuous_exp.add continuous_const)
    fun s => (by positivity)
  have hF : Continuous fun s => ∫ u in (0 : ℝ)..s, σ u :=
    continuous_iff_continuousAt.2 fun s => (integral_hasDerivAt_right (hσ.intervalIntegrable _ _)
      (hσ.stronglyMeasurableAtFilter _ _) hσ.continuousAt).continuousAt
  have hpos : 0 < ∫ s in (0 : ℝ)..1, (s * σ s - ∫ u in (0 : ℝ)..s, σ u) :=
    intervalIntegral_pos_of_pos_on (((continuous_id.mul hσ).sub hF).intervalIntegrable _ _)
      (fun s hs => sub_pos.2 (integral_lt_mul hσ strictMono_exp_div hs.1)) one_pos
  refine ⟨(4 * Real.pi ^ 2)⁻¹ * ∫ s in (0 : ℝ)..1, (s * σ s - ∫ u in (0 : ℝ)..s, σ u),
    by positivity, ?_⟩
  have e1 : pullbackCoeff 3 (fun t : ℝ => ![Complex.exp t, 0, -1]) ⟨(0, 1), by decide⟩ =
      fun _ => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ := funext pullbackCoeff_exp_zero_one
  have e2 : pullbackCoeff 3 (fun t : ℝ => ![Complex.exp t, 0, -1]) ⟨(0, 2), by decide⟩ =
      fun s => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (σ s : ℂ) := funext pullbackCoeff_exp_zero_two
  have e : ∀ p q : ℝ → ℂ, iteratedIntegral 2 ![p, q] 0 1 =
      ∫ s in (0 : ℝ)..1, (∫ u in (0 : ℝ)..s, p u) * q s := fun p q => by
    simp [iteratedIntegral, Fin.init]
  have hk : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (2 * (Real.pi : ℂ) * Complex.I)⁻¹ =
      -(((4 * Real.pi ^ 2)⁻¹ : ℝ) : ℂ) := by
    have h4 : 2 * (Real.pi : ℂ) * Complex.I * (2 * (Real.pi : ℂ) * Complex.I) =
        -((4 * Real.pi ^ 2 : ℝ) : ℂ) := by
      push_cast
      linear_combination (4 * (Real.pi : ℂ) ^ 2) * Complex.I_mul_I
    rw [← mul_inv, h4, inv_neg, Complex.ofReal_inv]
  generalize (2 * (Real.pi : ℂ) * Complex.I)⁻¹ = κ at e1 e2 hk
  have l1 : iteratedIntegral 2 ![fun _ => κ, fun s => κ * (σ s : ℂ)] 0 1 =
      κ * κ * ((∫ s in (0 : ℝ)..1, s * σ s : ℝ) : ℂ) := by
    rw [e, ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
    refine integral_congr fun s _ => ?_
    simp only [intervalIntegral.integral_const, sub_zero, Complex.real_smul, Complex.ofReal_mul]
    ring
  have l2 : iteratedIntegral 2 ![fun s => κ * (σ s : ℂ), fun _ => κ] 0 1 =
      κ * κ * ((∫ s in (0 : ℝ)..1, ∫ u in (0 : ℝ)..s, σ u : ℝ) : ℂ) := by
    rw [e, ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
    refine integral_congr fun s _ => ?_
    simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    ring
  have i1 : IntervalIntegrable (fun s => s * σ s) volume 0 1 :=
    (continuous_id.mul hσ).intervalIntegrable _ _
  rw [e1, e2, l1, l2, hk, integral_sub i1 (hF.intervalIntegrable _ _)]
  push_cast
  ring

/-- Along this path the sums over the pairings of one and of two levels: with `a` and `b` the
integrals of the two coefficients, the pairing with the first two points on the lower level has the
smaller weight of the two mixed ones. -/
theorem exists_sum_pairings :
    ∃ (r : ℝ) (a b : ℂ), 0 < r ∧ ∀ {M : Type} [AddCommGroup M] [Module ℂ M],
      (∀ X : {p : Fin 3 × Fin 3 // p.1 < p.2} → M,
        ∑ P : Fin 1 → {p : Fin 3 × Fin 3 // p.1 < p.2}, iteratedIntegral 1
            (fun j => pullbackCoeff 3 (fun t : ℝ => ![Complex.exp t, 0, -1]) (P j)) 0 1 • X (P 0) =
          a • X ⟨(0, 1), by decide⟩ + b • X ⟨(0, 2), by decide⟩) ∧
      ∀ X : {p : Fin 3 × Fin 3 // p.1 < p.2} → {p : Fin 3 × Fin 3 // p.1 < p.2} → M,
        ∑ P : Fin 2 → {p : Fin 3 × Fin 3 // p.1 < p.2}, iteratedIntegral 2
            (fun j => pullbackCoeff 3 (fun t : ℝ => ![Complex.exp t, 0, -1]) (P j)) 0 1 •
              X (P 0) (P 1) =
          (a * a / 2) • X ⟨(0, 1), by decide⟩ ⟨(0, 1), by decide⟩ +
            ((a * b - r) / 2) • X ⟨(0, 1), by decide⟩ ⟨(0, 2), by decide⟩ +
            ((a * b + r) / 2) • X ⟨(0, 2), by decide⟩ ⟨(0, 1), by decide⟩ +
            (b * b / 2) • X ⟨(0, 2), by decide⟩ ⟨(0, 2), by decide⟩ := by
  obtain ⟨r, hr, h⟩ := exists_pos_iteratedIntegral_sub
  set c : ℝ → Fin 3 → ℂ := fun t : ℝ => ![Complex.exp t, 0, -1]
  have hf : Continuous (pullbackCoeff 3 c ⟨(0, 1), by decide⟩) := by
    rw [show pullbackCoeff 3 c ⟨(0, 1), by decide⟩ = _ from funext pullbackCoeff_exp_zero_one]
    exact continuous_const
  have hg : Continuous (pullbackCoeff 3 c ⟨(0, 2), by decide⟩) := by
    rw [show pullbackCoeff 3 c ⟨(0, 2), by decide⟩ = _ from funext pullbackCoeff_exp_zero_two]
    exact continuous_const.mul (Complex.continuous_ofReal.comp
      (Real.continuous_exp.div (Real.continuous_exp.add continuous_const) fun s => (by positivity)))
  have h12 : pullbackCoeff 3 c ⟨(1, 2), by decide⟩ = fun _ => 0 := funext pullbackCoeff_exp_one_two
  have hfg := iteratedIntegral_two_add_swap hf hg 1
  have hff := iteratedIntegral_two_add_swap hf hf 1
  have hgg := iteratedIntegral_two_add_swap hg hg 1
  have hu : (Finset.univ : Finset {p : Fin 3 × Fin 3 // p.1 < p.2}) =
      {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩} := by decide
  refine ⟨r, ∫ s in (0 : ℝ)..1, pullbackCoeff 3 c ⟨(0, 1), by decide⟩ s,
    ∫ s in (0 : ℝ)..1, pullbackCoeff 3 c ⟨(0, 2), by decide⟩ s, hr, fun {M} _ _ => ⟨fun X => ?_,
    fun X => ?_⟩⟩
  · rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) {p : Fin 3 × Fin 3 // p.1 < p.2}).symm, hu]
    simp [iteratedIntegral, h12]
  · have e : ∀ p q : {p : Fin 3 × Fin 3 // p.1 < p.2},
        (fun j => pullbackCoeff 3 c (![p, q] j)) =
          ![pullbackCoeff 3 c p, pullbackCoeff 3 c q] := fun p q => by
      funext j
      fin_cases j <;> rfl
    have z1 : ∀ f : ℝ → ℂ, iteratedIntegral 2 ![f, fun _ => 0] 0 1 = 0 := fun f => by
      simp [iteratedIntegral]
    have z2 : ∀ f : ℝ → ℂ, iteratedIntegral 2 ![fun _ => 0, f] 0 1 = 0 := fun f => by
      simp [iteratedIntegral, Fin.init]
    rw [← Equiv.sum_comp (finTwoArrowEquiv _).symm, Fintype.sum_prod_type, hu]
    simp only [finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Finset.sum_insert (show (⟨(0, 1), by decide⟩ : {p : Fin 3 × Fin 3 // p.1 < p.2}) ∉
        ({⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩} : Finset _) by decide),
      Finset.sum_pair (show (⟨(0, 2), by decide⟩ : {p : Fin 3 × Fin 3 // p.1 < p.2}) ≠
        ⟨(1, 2), by decide⟩ by decide), e, h12, z1, z2, zero_smul, add_zero]
    generalize pullbackCoeff 3 c ⟨(0, 1), by decide⟩ = f at *
    generalize pullbackCoeff 3 c ⟨(0, 2), by decide⟩ = g at *
    have k1 : iteratedIntegral 2 ![f, f] 0 1 =
        (∫ s in (0 : ℝ)..1, f s) * (∫ s in (0 : ℝ)..1, f s) / 2 := by linear_combination hff / 2
    have k2 : iteratedIntegral 2 ![f, g] 0 1 =
        ((∫ s in (0 : ℝ)..1, f s) * (∫ s in (0 : ℝ)..1, g s) - r) / 2 := by
      linear_combination (hfg + h) / 2
    have k3 : iteratedIntegral 2 ![g, f] 0 1 =
        ((∫ s in (0 : ℝ)..1, f s) * (∫ s in (0 : ℝ)..1, g s) + r) / 2 := by
      linear_combination (hfg - h) / 2
    have k4 : iteratedIntegral 2 ![g, g] 0 1 =
        (∫ s in (0 : ℝ)..1, g s) * (∫ s in (0 : ℝ)..1, g s) / 2 := by linear_combination hgg / 2
    rw [k1, k2, k3, k4]
    abel

/-- When two points turn about each other by a half turn, their coefficient is one half. -/
theorem pullbackCoeff_halfTurn (p : {p : Fin 2 × Fin 2 // p.1 < p.2}) (s : ℝ) :
    pullbackCoeff 2 (halfTurn 0) p s = 2⁻¹ := by
  obtain ⟨⟨i, j⟩, h⟩ := p
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by revert h; fin_cases i <;> fin_cases j <;> simp
  have h0 := IteratedIntegral.hasDerivAt_circle 0 (-1) 2 s
  have h1 := IteratedIntegral.hasDerivAt_circle 0 1 2 s
  have hd : HasDerivAt (halfTurn (n := 2) 0)
      ![-1 * (Real.pi * Complex.I * Complex.exp (Real.pi * Complex.I * s)) / 2,
        1 * (Real.pi * Complex.I * Complex.exp (Real.pi * Complex.I * s)) / 2] s :=
    hasDerivAt_pi.2 fun i => by
      fin_cases i
      · simpa [halfTurn, sub_eq_add_neg] using h0
      · simpa [halfTurn] using h1
  have hE := Complex.exp_ne_zero (Real.pi * Complex.I * s)
  have h2 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := Complex.two_pi_I_ne_zero
  have hc : halfTurn (0 : Fin (2 - 1)) s 0 - halfTurn (0 : Fin (2 - 1)) s 1 =
      -Complex.exp (Real.pi * Complex.I * s) := by
    simp [halfTurn]
    ring
  rw [pullbackCoeff, hd.deriv, hc]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  generalize Complex.exp (Real.pi * Complex.I * s) = E at hE
  rw [show -1 * (Real.pi * Complex.I * E) / 2 - 1 * (Real.pi * Complex.I * E) / 2 =
    2 * (Real.pi : ℂ) * Complex.I * 2⁻¹ * -E by ring, mul_div_cancel_right₀ _ (neg_ne_zero.2 hE),
    inv_mul_cancel_left₀ h2]

/-- For two strands with a constant coefficient the sum over the pairings has one summand. -/
theorem sum_pairings_two_strands {M : Type*} [AddCommGroup M] [Module ℂ M]
    {f : {p : Fin 2 × Fin 2 // p.1 < p.2} → ℝ → ℂ} {a : ℂ} (hf : ∀ p s, f p s = a) (m : ℕ) (t : ℝ)
    (X : (Fin m → {p : Fin 2 × Fin 2 // p.1 < p.2}) → M) :
    ∑ P, iteratedIntegral m (fun j => f (P j)) 0 t • X P =
      ((a * t) ^ m / m.factorial) • X fun _ => ⟨(0, 1), by decide⟩ := by
  have hp : ∀ p q : {p : Fin 2 × Fin 2 // p.1 < p.2}, p = q := by decide
  have hu : (Finset.univ : Finset (Fin m → {p : Fin 2 × Fin 2 // p.1 < p.2})) =
      {fun _ => ⟨(0, 1), by decide⟩} := Finset.eq_singleton_iff_unique_mem.2
    ⟨Finset.mem_univ _, fun w _ => funext fun i => hp _ _⟩
  have hf' : f = fun _ _ => a := funext fun p => funext (hf p)
  rw [hu, Finset.sum_singleton, hf', iteratedIntegral_const]

/-- The half turn of the first two of the three points `0`, `1`, `2`: its velocity. -/
theorem deriv_halfTurn_three (s : ℝ) :
    deriv (halfTurn (0 : Fin (3 - 1))) s =
      ![-1 * (Real.pi * Complex.I * Complex.exp (Real.pi * Complex.I * s)) / 2,
        1 * (Real.pi * Complex.I * Complex.exp (Real.pi * Complex.I * s)) / 2, 0] := by
  refine HasDerivAt.deriv (hasDerivAt_pi.2 fun i => ?_)
  fin_cases i
  · simpa [halfTurn, sub_eq_add_neg] using IteratedIntegral.hasDerivAt_circle 0 (-1) 2 s
  · simpa [halfTurn] using IteratedIntegral.hasDerivAt_circle 0 1 2 s
  · simpa [halfTurn] using hasDerivAt_const s (2 : ℂ)

/-- The integral of the logarithmic derivative of a point that moves from `(3 + σ) / 2` to
`(3 - σ) / 2` on a half circle, for `σ = ±1`. -/
theorem integral_halfCircle {σ : ℝ} (h : σ = 1 ∨ σ = -1) :
    ∫ s in (0 : ℝ)..1, (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (σ * (Real.pi * Complex.I * Complex.exp (Real.pi * Complex.I * s)) / 2 /
          (1 + (1 + σ * Complex.exp (Real.pi * Complex.I * s)) / 2)) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * -(σ * Real.log 2) := by
  have hre (s : ℝ) : (1 + (1 + (σ : ℂ) * Complex.exp (Real.pi * Complex.I * s)) / 2) ∈
      Complex.slitPlane := by
    refine Or.inl ?_
    have e : (1 + (1 + (σ : ℂ) * Complex.exp (Real.pi * Complex.I * s)) / 2).re =
        1 + (1 + σ * Real.cos (Real.pi * s)) / 2 := by
      rw [show (Real.pi : ℂ) * Complex.I * s = ((Real.pi * s : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        show (1 : ℂ) + (1 + σ * Complex.exp (((Real.pi * s : ℝ) : ℂ) * Complex.I)) / 2 =
          ((1 + 2⁻¹ : ℝ) : ℂ) + ((2⁻¹ * σ : ℝ) : ℂ) *
            Complex.exp (((Real.pi * s : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.add_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re]
      ring
    rw [e]
    have h1 := Real.neg_one_le_cos (Real.pi * s)
    have h2 := Real.cos_le_one (Real.pi * s)
    rcases h with rfl | rfl <;> linarith
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => (IteratedIntegral.hasDerivAt_circle 1 σ 2 s).clog_real (hre s))
    (Continuous.intervalIntegrable (Continuous.div (by fun_prop) (by fun_prop) fun s =>
      Complex.slitPlane_ne_zero (hre s)) 0 1)]
  congr 1
  have e0 : (1 : ℂ) + (1 + σ * Complex.exp (Real.pi * Complex.I * (0 : ℝ))) / 2 =
      ((1 + (1 + σ) / 2 : ℝ) : ℂ) := by simp
  have e1 : (1 : ℂ) + (1 + σ * Complex.exp (Real.pi * Complex.I * (1 : ℝ))) / 2 =
      ((1 + (1 - σ) / 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_one, mul_one, Complex.exp_pi_mul_I]
    push_cast
    ring
  rw [e0, e1, ← Complex.ofReal_log (by rcases h with rfl | rfl <;> norm_num),
    ← Complex.ofReal_log (by rcases h with rfl | rfl <;> norm_num)]
  rcases h with rfl | rfl <;> norm_num

/-- For the half turn of the first two of the three points `0`, `1`, `2` the sum over the pairings
of one level: the resting point takes part. -/
theorem sum_pairings_one_halfTurn {M : Type*} [AddCommGroup M] [Module ℂ M]
    (X : (Fin 1 → {p : Fin 3 × Fin 3 // p.1 < p.2}) → M) :
    ∑ P, iteratedIntegral 1 (fun j => pullbackCoeff 3 (halfTurn 0) (P j)) 0 1 • X P =
      (2⁻¹ : ℂ) • X (fun _ => ⟨(0, 1), by decide⟩) -
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * Real.log 2) •
          (X (fun _ => ⟨(0, 2), by decide⟩) - X fun _ => ⟨(1, 2), by decide⟩) := by
  have h01 (s : ℝ) : pullbackCoeff 3 (halfTurn 0) ⟨(0, 1), by decide⟩ s = 2⁻¹ := by
    have hE := Complex.exp_ne_zero (Real.pi * Complex.I * s)
    have h2 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := Complex.two_pi_I_ne_zero
    rw [pullbackCoeff, deriv_halfTurn_three]
    have e : halfTurn (0 : Fin (3 - 1)) s 0 - halfTurn (0 : Fin (3 - 1)) s 1 =
        -Complex.exp (Real.pi * Complex.I * s) := by
      simp [halfTurn]
      ring
    rw [e]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    generalize Complex.exp (Real.pi * Complex.I * s) = E at hE
    rw [show -1 * (Real.pi * Complex.I * E) / 2 - 1 * (Real.pi * Complex.I * E) / 2 =
      2 * (Real.pi : ℂ) * Complex.I * 2⁻¹ * -E by ring, mul_div_cancel_right₀ _ (neg_ne_zero.2 hE),
      inv_mul_cancel_left₀ h2]
  have h02 (s : ℝ) : pullbackCoeff 3 (halfTurn 0) ⟨(0, 2), by decide⟩ s =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ((1 : ℝ) * (Real.pi * Complex.I * Complex.exp (Real.pi * Complex.I * s)) / 2 /
          (1 + (1 + (1 : ℝ) * Complex.exp (Real.pi * Complex.I * s)) / 2)) := by
    rw [pullbackCoeff, deriv_halfTurn_three, ← neg_div_neg_eq]
    congr 2
    · simp
      try ring
    · simp [halfTurn]
      try ring
  have h12 (s : ℝ) : pullbackCoeff 3 (halfTurn 0) ⟨(1, 2), by decide⟩ s =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ((-1 : ℝ) * (Real.pi * Complex.I * Complex.exp (Real.pi * Complex.I * s)) / 2 /
          (1 + (1 + (-1 : ℝ) * Complex.exp (Real.pi * Complex.I * s)) / 2)) := by
    rw [pullbackCoeff, deriv_halfTurn_three, ← neg_div_neg_eq]
    congr 2
    · simp
      try ring
    · simp [halfTurn]
      try ring
  have hu : (Finset.univ : Finset {p : Fin 3 × Fin 3 // p.1 < p.2}) =
      {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩} := by decide
  have hi (p : {p : Fin 3 × Fin 3 // p.1 < p.2}) :
      iteratedIntegral 1 (fun _ => pullbackCoeff 3 (halfTurn 0) p) 0 1 =
        ∫ s in (0 : ℝ)..1, pullbackCoeff 3 (halfTurn 0) p s := by
    simp [iteratedIntegral]
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) {p : Fin 3 × Fin 3 // p.1 < p.2}).symm, hu,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have he (p : {p : Fin 3 × Fin 3 // p.1 < p.2}) :
      (Equiv.funUnique (Fin 1) {p : Fin 3 × Fin 3 // p.1 < p.2}).symm p = fun _ => p := rfl
  simp only [he, hi, h01, h02, h12, integral_halfCircle (Or.inl rfl),
    integral_halfCircle (Or.inr rfl), intervalIntegral.integral_const, sub_zero, one_smul]
  push_cast
  module

/-- The term of degree two of a logarithm. -/
theorem component_two_log {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A}
    [SetLike.GradedMonoid 𝒜] {g : GradedCompletion 𝒜} (h : GradedCompletion.component 𝒜 0 g = 1) :
    GradedCompletion.component 𝒜 2 (GradedCompletion.log g) =
      GradedCompletion.component 𝒜 2 g -
        (2⁻¹ : ℂ) • (GradedCompletion.component 𝒜 1 g * GradedCompletion.component 𝒜 1 g) := by
  have h0 : GradedCompletion.component 𝒜 0 (g - 1) = 0 := by
    rw [map_sub, h, GradedCompletion.component_zero_one, sub_self]
  have h1 : GradedCompletion.component 𝒜 1 (g - 1) = GradedCompletion.component 𝒜 1 g := by
    rw [map_sub, GradedCompletion.component_one, if_neg one_ne_zero, sub_zero]
  have h2 : GradedCompletion.component 𝒜 2 (g - 1) = GradedCompletion.component 𝒜 2 g := by
    rw [map_sub, GradedCompletion.component_one, if_neg two_ne_zero, sub_zero]
  rw [GradedCompletion.component_log, Finset.sum_range_succ, Finset.sum_range_one, pow_one, pow_two,
    GradedCompletion.component_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [h0, h1, h2, Nat.sub_zero, Nat.sub_self, zero_mul, mul_zero, zero_add, add_zero,
    pow_zero, pow_one, Nat.cast_zero, Nat.cast_one, div_one, map_one, one_smul]
  rw [show algebraMap ℚ ℂ (-1 / (1 + 1)) = -2⁻¹ by norm_num, neg_smul, ← sub_eq_add_neg]

end Published3.BraidIntegral
