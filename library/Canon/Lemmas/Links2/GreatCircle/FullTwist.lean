/-
Continuity of the full twists about a great circle of the 3-sphere.
-/
import Canon.Kirby.FullTwist

/-!
# Continuity of full twists

A full twist about the great circle `w = 0` of the 3-sphere turns the first complex coordinate by a
power of `w / |w|`, so that it is continuous off the circle.
-/

namespace Published2.GreatCircle

/-- The `k`-th power of `w / |w|` is the unit complex number whose angle is `k` times that of
`w`. -/
theorem div_norm_zpow (k : ℤ) {w : ℂ} (hw : w ≠ 0) :
    (w / ‖w‖) ^ k = ⟨Real.cos (k * w.arg), Real.sin (k * w.arg)⟩ := by
  have hn : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)
  have h : w / ‖w‖ = Complex.exp (w.arg * Complex.I) := by
    rw [div_eq_iff hn, mul_comm, Complex.norm_mul_exp_arg_mul_I]
  rw [h, ← Complex.exp_int_mul, ← mul_assoc, ← Complex.ofReal_intCast, ← Complex.ofReal_mul]
  exact Complex.ext (Complex.exp_ofReal_mul_I_re _) (Complex.exp_ofReal_mul_I_im _)

/-- Off the plane `w = 0` a full twist is the map `(z, w) ↦ (z (w / |w|) ^ k, w)`. -/
theorem fullTwist_eq (k : ℤ) {y : EuclideanSpace ℝ (Fin 4)} (hy : (⟨y 2, y 3⟩ : ℂ) ≠ 0) :
    Kirby.fullTwist k y =
      !₂[(⟨y 0, y 1⟩ * (⟨y 2, y 3⟩ / ‖(⟨y 2, y 3⟩ : ℂ)‖) ^ k : ℂ).re,
        (⟨y 0, y 1⟩ * (⟨y 2, y 3⟩ / ‖(⟨y 2, y 3⟩ : ℂ)‖) ^ k : ℂ).im, y 2, y 3] := by
  rw [div_norm_zpow k hy, Kirby.fullTwist]
  simp only [Complex.mul_re, Complex.mul_im]
  ring_nf

/-- A full twist is continuous off the plane `w = 0`. -/
theorem continuousOn_fullTwist (k : ℤ) :
    ContinuousOn (Kirby.fullTwist k) {y | (⟨y 2, y 3⟩ : ℂ) ≠ 0} := by
  have hz (i j : Fin 4) : Continuous fun y : EuclideanSpace ℝ (Fin 4) => (⟨y i, y j⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop : Continuous fun y :
      EuclideanSpace ℝ (Fin 4) => (y i, y j))
  have h : ContinuousOn (fun y : EuclideanSpace ℝ (Fin 4) =>
      (⟨y 0, y 1⟩ * (⟨y 2, y 3⟩ / ‖(⟨y 2, y 3⟩ : ℂ)‖) ^ k : ℂ)) {y | (⟨y 2, y 3⟩ : ℂ) ≠ 0} := by
    intro y hy
    have hn : (‖(⟨y 2, y 3⟩ : ℂ)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hy)
    exact ((hz 0 1).continuousAt.mul (((hz 2 3).continuousAt.div
      (Complex.continuous_ofReal.comp (hz 2 3).norm).continuousAt hn).zpow₀ k
        (Or.inl (div_ne_zero hy hn)))).continuousWithinAt
  refine ContinuousOn.congr ?_ fun y hy => fullTwist_eq k hy
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
  fin_cases i
  · exact Complex.continuous_re.comp_continuousOn h
  · exact Complex.continuous_im.comp_continuousOn h
  · exact (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin 4) => y 2).continuousOn
  · exact (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin 4) => y 3).continuousOn

end Published2.GreatCircle
