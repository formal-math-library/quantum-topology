/-
A circle of the torus of two angles and a small translate of it.
-/
import Canon.Lemmas.FurtherTheory.TwoHandle.FramedUnknotCurves

/-!
# A circle of the torus and a small translate

On the torus of two angles `x`, `y` the wave `y = sin x` is a small translate of the circle
`y = 0`: the two meet at `x = 0` and `x = π` only.

## Main definitions

* `FloerAnalysis.TorusTranslate.dual`, `FloerAnalysis.TorusTranslate.wave`: the circle `x = π / 2`
  and the wave.

## Main results

* `FloerAnalysis.TorusTranslate.inter_eq`: the common points.
* `FloerAnalysis.TorusTranslate.ncard_inter`: there are two.
-/

open scoped Real
open Set HeegaardFloer

noncomputable section

namespace FloerAnalysis.TorusTranslate

open TorusCircles FramedUnknot

/-- The circle `x = π / 2`. -/
def dual : Fin 1 → Circle → AngleTorus := longitudeCurve (Circle.exp (π / 2))

/-- The wave `y = sin x`. -/
def wave : Fin 1 → Circle → AngleTorus := graphCurve fun u => Circle.exp (u : ℂ).im

/-- The height of the wave. -/
theorem wave_exp (θ : ℝ) :
    Circle.exp ((Circle.exp θ : Circle) : ℂ).im = Circle.exp (Real.sin θ) := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-- The velocity of the wave. -/
theorem velocity_wave (i : Fin 1) (x : ℝ) :
    velocity (wave i) (Circle.exp x) = 1 + (Real.cos x : ℂ) * Complex.I :=
  velocity_graphCurve wave_exp i (Real.hasDerivAt_sin x)

/-- An angle of size less than `π` is a whole number of turns only if it is zero. -/
theorem eq_zero_of_exp_eq_one {x : ℝ} (hx : |x| < π) (h : Circle.exp x = 1) : x = 0 := by
  obtain ⟨n, rfl⟩ := Circle.exp_eq_one.1 h
  have hn : |(n : ℝ)| < 1 := by
    rw [abs_mul, abs_of_pos Real.two_pi_pos] at hx
    nlinarith [Real.pi_pos, abs_nonneg (n : ℝ)]
  have hn' : |n| < 1 := by exact_mod_cast hn
  rw [Int.abs_lt_one_iff.1 hn', Int.cast_zero, zero_mul]

/-- The circle and the wave meet at equal angles with sine zero. -/
theorem curveA_eq_wave_iff {s t : Circle} :
    curveA 0 s = wave 0 t ↔ s = t ∧ (t = 1 ∨ t = Circle.exp π) := by
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ Ioc (-π) π, Circle.exp x = t :=
    ⟨_, Complex.arg_mem_Ioc _, Circle.exp_arg t⟩
  have key : Circle.exp (Real.sin x) = 1 ↔ Circle.exp x = 1 ∨ Circle.exp x = Circle.exp π := by
    constructor
    · intro h
      have h3 := eq_zero_of_exp_eq_one
        ((Real.abs_sin_le_one x).trans_lt (by linarith [Real.pi_gt_three])) h
      rcases eq_or_lt_of_le hx.2 with h | h
      · exact Or.inr (h ▸ rfl)
      · exact Or.inl ((Real.sin_eq_zero_iff_of_lt_of_lt hx.1 h).1 h3 ▸ Circle.exp_zero)
    · intro h
      rw [← wave_exp]
      rcases h with h | h <;> simp [h]
  rw [← key, ← wave_exp]
  exact ⟨fun h => ⟨congrArg Prod.fst h, (congrArg Prod.snd h).symm⟩,
    fun ⟨h1, h2⟩ => Prod.ext h1 h2.symm⟩

/-- **The common points** of the circle and the wave. -/
theorem inter_eq : range (curveA 0) ∩ range (wave 0) = {curveA 0 1, curveA 0 (Circle.exp π)} := by
  ext p
  constructor
  · rintro ⟨⟨s, rfl⟩, t, ht⟩
    obtain ⟨rfl, h⟩ := curveA_eq_wave_iff.1 ht.symm
    rcases h with rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl]
  · rintro (rfl | rfl)
    exacts [⟨⟨_, rfl⟩, 1, (curveA_eq_wave_iff.2 ⟨rfl, Or.inl rfl⟩).symm⟩,
      ⟨⟨_, rfl⟩, Circle.exp π, (curveA_eq_wave_iff.2 ⟨rfl, Or.inr rfl⟩).symm⟩]

/-- The circle and the wave have two common points. -/
theorem ncard_inter : (range (curveA 0) ∩ range (wave 0)).ncard = 2 := by
  have h : curveA 0 1 ≠ curveA 0 (Circle.exp π) := fun h => exp_pi_ne_one (congrArg Prod.fst h).symm
  rw [inter_eq, ncard_pair h]

end FloerAnalysis.TorusTranslate

end
