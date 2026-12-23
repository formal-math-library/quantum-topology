import Canon.GukovManolescu.QSeries
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Values of a series in rational powers of `q`

The value `GukovManolescu.evalExp f h` at `q = e^h` for `h` real and for `h` complex, in terms of
the real and the complex exponential.  A series that converges for `0 < |q| < 1` has a holomorphic
value in the half-plane `Re h < 0`.
-/

open Filter Topology

namespace GukovManolescu

variable {f : HahnSeries ℚ ℚ}

/-- At a real `h` the value is a sum of real exponentials. -/
theorem evalExp_eq_tsum_exp (f : HahnSeries ℚ ℚ) (h : ℝ) :
    evalExp f h = ∑' e : ℚ, (f.coeff e : ℝ) * Real.exp ((e : ℝ) * h) := by
  simp [evalExp, Real.exp_eq_exp_ℝ]

/-- At a complex `h` the value is a sum of complex exponentials. -/
theorem evalExp_eq_tsum_cexp (f : HahnSeries ℚ ℚ) (h : ℂ) :
    evalExp f h = ∑' e : ℚ, (f.coeff e : ℂ) * Complex.exp ((e : ℂ) * h) := by
  simp [evalExp, Complex.exp_eq_exp_ℂ]

/-- The complex value at a real `h` is the real one. -/
@[simp, norm_cast]
theorem ofReal_evalExp (f : HahnSeries ℚ ℚ) (h : ℝ) :
    ((evalExp f h : ℝ) : ℂ) = evalExp f (h : ℂ) := by
  rw [evalExp_eq_tsum_exp, evalExp_eq_tsum_cexp, Complex.ofReal_tsum]
  exact tsum_congr fun e => by push_cast; rfl

/-- Where the sum converges, its value is `evalExp f h`. -/
theorem hasSum_evalExp {h : ℝ}
    (hf : Summable fun e : ℚ => (f.coeff e : ℝ) * Real.exp ((e : ℝ) * h)) :
    HasSum (fun e : ℚ => (f.coeff e : ℝ) * Real.exp ((e : ℝ) * h)) (evalExp f h) :=
  evalExp_eq_tsum_exp f h ▸ hf.hasSum

/-- An asymptotic expansion begins with the limit `q → 1`. -/
theorem HasExpExpansion.tendsto {a : ℕ → ℝ} (hf : HasExpExpansion f a) :
    Tendsto (fun h : ℝ => evalExp f h) (𝓝[<] 0) (𝓝 (a 0)) := by
  have h1 := hf.2 1
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, pow_one] at h1
  exact tendsto_sub_nhds_zero_iff.1 (h1.trans_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds))

/-- A series that converges for `0 < |q| < 1` converges absolutely at `q = e^x`, `x < 0`. -/
theorem ConvergesInUnitDisc.summable_abs_mul_exp (hf : ConvergesInUnitDisc f) {x : ℝ}
    (hx : x < 0) : Summable fun e : ℚ => |(f.coeff e : ℝ)| * Real.exp ((e : ℝ) * x) := by
  have h := (hf (Real.exp x) ⟨Real.exp_pos x, by simpa using hx⟩).abs
  refine h.congr fun e => ?_
  rw [abs_mul, ← Real.exp_mul, Real.abs_exp, mul_comm x]

theorem norm_ratCast_mul_cexp (a e : ℚ) (h : ℂ) :
    ‖(a : ℂ) * Complex.exp ((e : ℂ) * h)‖ = |(a : ℝ)| * Real.exp ((e : ℝ) * h.re) := by
  rw [norm_mul, Complex.norm_exp, ← Complex.ofReal_ratCast, ← Complex.ofReal_ratCast,
    Complex.norm_real, Real.norm_eq_abs, Complex.re_ofReal_mul]

/-- The value is holomorphic in the half-plane `Re h < 0`. -/
theorem ConvergesInUnitDisc.differentiableOn_evalExp (hf : ConvergesInUnitDisc f) :
    DifferentiableOn ℂ (evalExp f) {h : ℂ | h.re < 0} := by
  rw [show (evalExp f : ℂ → ℂ) = _ from funext fun h => evalExp_eq_tsum_cexp f h]
  intro z hz
  have hz' : z.re < 0 := hz
  set V : Set ℂ := {w | 2 * z.re < w.re} ∩ {w | w.re < z.re / 2} with hV
  have hVo : IsOpen V := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)
  have hzV : z ∈ V := ⟨by show 2 * z.re < z.re; linarith, by show z.re < z.re / 2; linarith⟩
  have h := Complex.differentiableOn_tsum_of_summable_norm
    (u := fun e : ℚ => |(f.coeff e : ℝ)| * Real.exp ((e : ℝ) * (2 * z.re)) +
      |(f.coeff e : ℝ)| * Real.exp ((e : ℝ) * (z.re / 2)))
    (F := fun (e : ℚ) w => (f.coeff e : ℂ) * Complex.exp ((e : ℂ) * w)) (U := V)
    ((hf.summable_abs_mul_exp (by linarith)).add (hf.summable_abs_mul_exp (by linarith)))
    (fun e => by fun_prop) hVo fun e w hw => ?_
  · exact (h.differentiableAt (hVo.mem_nhds hzV)).differentiableWithinAt
  · rw [norm_ratCast_mul_cexp, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h1 : 2 * z.re < w.re := hw.1
    have h2 : w.re < z.re / 2 := hw.2
    rcases le_total 0 (e : ℝ) with he | he
    · refine le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.2 ?_)
      nlinarith
    · refine le_add_of_le_of_nonneg (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      nlinarith

end GukovManolescu
