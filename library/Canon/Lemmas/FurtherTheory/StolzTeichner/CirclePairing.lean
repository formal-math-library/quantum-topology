import Canon.FurtherTheory.StolzTeichner.FermionicTwist.Pairing
import Canon.Lemmas.FurtherTheory.StolzTeichner.CirclePoints
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The pairing of spinors on the circle

The pairing of two spinors `f θ` and `g θ` on the circle of length one is the integral of `f g`.
The spinors `exp (2πikx) θ` are dual to each other.

## Main results

* `FurtherTheory.SuperCylinder.isPairing_circle`: the pairing of two spinors.
* `FurtherTheory.SuperCylinder.isPairing_mode`: the pairing of the spinors `exp (2πikx) θ`.
-/

open TopologicalSpace Set
open scoped Topology

noncomputable section

namespace FurtherTheory

open CSManifold

theorem CSManifold.isPoint_superDomain : (superDomain 0 0 ⊤).IsPoint :=
  ⟨rfl, rfl, ⟨⟨⟨0, trivial⟩, fun _ => Subtype.ext (Subsingleton.elim _ _)⟩⟩⟩

namespace SuperCylinder

/-- The pairing of two spinors on the circle is the integral of the product of their
coefficients. -/
theorem isPairing_circle
    {a b : (circle (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) 0).core.oddFunctions ⊤} {f g : ℝ → ℂ}
    (ha : ∀ t, HasCoefficient a.1 circleTheta (circlePoint t) (f t))
    (hb : ∀ t, HasCoefficient b.1 circleTheta (circlePoint t) (g t)) :
    (circle ⊤ 0).IsPairing a b (∫ t in 0..1, f t * g t) := by
  refine ⟨isPoint_superDomain, 1, fun _ => 1, fun _ => circlePoint, fun _ t => f t * g t,
    fun _ => ⟨one_pos, periodic_circlePoint⟩, ⟨fun _ _ => trivial, ?_, ?_⟩, ?_, ?_⟩
  · exact fun p hp p' hp' h =>
      Prod.ext (Subsingleton.elim _ _) (bijOn_circlePoint.injOn hp hp' h)
  · exact fun x hx => let ⟨t, ht, h⟩ := bijOn_circlePoint.surjOn hx; ⟨(0, t), ht, h⟩
  · intro i t c hc ht
    obtain ⟨v, h₁, h₂, h₃⟩ := exists_circlePoint hc ht
    refine ⟨1, v, .inl rfl, ?_, ?_, _, _, h₃ _ _ (ha t), h₃ _ _ (hb t), ?_⟩
    · simpa only [one_mul] using h₁
    · simpa only [one_mul] using h₂
    · rw [Complex.ofReal_one, mul_one]
  · rw [Fin.sum_univ_one]

theorem integral_wind_int_mul (n : ℤ) :
    ∫ t in (0 : ℝ)..1, wind (n * t) = if n = 0 then 1 else 0 := by
  have e (t : ℝ) : wind (n * t) = Complex.exp (2 * Real.pi * Complex.I * n * t) :=
    congrArg Complex.exp (mul_assoc _ _ _).symm
  simp_rw [e]
  split_ifs with hn
  · simp [hn]
  · rw [integral_exp_mul_complex (mul_ne_zero Complex.two_pi_I_ne_zero (Int.cast_ne_zero.2 hn)),
      ← e, ← e, (wind_eq_iff (z' := n * (0 : ℝ))).2 ⟨n, by simp⟩, sub_self, zero_div]

/-- The integral of `exp (2πikx) exp (2πimx)` over the circle is one if `k + m = 0`, and zero
otherwise. -/
theorem isPairing_mode (k m : ℤ) :
    (circle (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) 0).IsPairing (mode ⊤ 0 k) (mode ⊤ 0 m)
      (if k + m = 0 then 1 else 0) := by
  rw [← integral_wind_int_mul]
  convert isPairing_circle (hasCoefficient_mode k) (hasCoefficient_mode m) using 3 with t
  rw [← wind_add, ← add_mul, ← Int.cast_add]

end SuperCylinder

end FurtherTheory

end
