/-
The Fibonacci braiding and the passage of two string ends.
-/
import Canon.Lemmas.FusionTheory.Braiding
import Canon.Lemmas.FusionTheory.Examples
import Canon.Lemmas.FusionTheory.Spin
import Canon.Lemmas.Anyon.UnitaryExchange
import Canon.Lemmas.Anyon.GoldenRatio

/-!
# The Fibonacci braiding and the passage of two string ends

* `LatticeConjectures.FibExample.braiding`: the Fibonacci braiding with the exchanges `Anyon.fibR`.
* `LatticeConjectures.FibExample.channels`: the amplitude with which two ends of a string `τ`
  change places, summed over the two channels of `τ × τ`; it is `φ⁻¹ θ`, or its conjugate.
* `LatticeConjectures.FibExample.twist_sq_ne_one`: the twist of `τ` is not real.
-/

namespace LatticeConjectures.FibExample

open FusionTheory Complex

/-- The braiding of the Fibonacci anyons with the exchanges `Anyon.fibR`. -/
noncomputable def braiding : fibonacci.Braiding :=
  Braiding.ofLabels Anyon.pentagon_fibF Anyon.unitary_fibF Anyon.fibF_triangle
    Anyon.fibF_duality Anyon.fibR_unitary Anyon.hexagon_fibF

/-- The exchanges of the braiding. -/
theorem braiding_R (a b c : Bool) (i j) : braiding.R a b c i j = Anyon.fibR a b c := rfl

/-- A sum over a splitting space of the Fibonacci theory. -/
theorem sum_V {A : Type*} [AddCommMonoid A] (a b c : Bool) (f : fibonacci.V a b c → A) :
    ∑ i, f i = if h : Anyon.fibN a b c then f ⟨h⟩ else 0 := by
  split_ifs with h
  · exact Fintype.sum_eq_single _ fun i hi => absurd (Subsingleton.elim i _) hi
  · exact Finset.sum_eq_zero fun i _ => absurd i.down h

/-- A splitting space of the Fibonacci theory has one basis vector or none. -/
theorem card_V (a b c : Bool) :
    Fintype.card (fibonacci.V a b c) = if Anyon.fibN a b c then 1 else 0 := by
  rw [← Finset.card_univ, Finset.card_eq_sum_ones, sum_V]
  rfl

/-- The junction `τ × τ → 1`. -/
def cap : Σ a b c, fibonacci.V a b c := ⟨true, true, false, ⟨Anyon.fibN_ττ _⟩⟩

/-- The junction `τ × 1 → τ`. -/
def side : Σ a b c, fibonacci.V a b c := ⟨true, false, true, ⟨by decide⟩⟩

/-- The junction `1 × 1 → 1`. -/
def unit : Σ a b c, fibonacci.V a b c := ⟨false, false, false, ⟨by decide⟩⟩

/-- A junction is fixed by its three labels. -/
theorem junction_ext (χ χ' : Σ a b c, fibonacci.V a b c) :
    χ = χ' ↔ χ.1 = χ'.1 ∧ χ.2.1 = χ'.2.1 ∧ χ.2.2.1 = χ'.2.2.1 := by
  obtain ⟨x, y, z, i⟩ := χ
  obtain ⟨x', y', z', i'⟩ := χ'
  refine ⟨fun e => by rw [e]; exact ⟨rfl, rfl, rfl⟩, ?_⟩
  rintro ⟨rfl, rfl, rfl⟩
  exact congrArg _ (congrArg _ (congrArg _ (Subsingleton.elim _ _)))

/-- The amplitude of the exchange of two ends, summed over the channels. -/
noncomputable def channels (above : Bool) : ℂ :=
  ∑ e : Bool, star (Anyon.fibF true true true true e false) *
    (if above then Anyon.fibR true true e else star (Anyon.fibR true true e)) *
      Anyon.fibF true true true true e false

/-- The twist of `τ`. -/
noncomputable def twist : ℂ := fibonacci.topologicalSpin braiding true

/-- Over, the two channels add up to `φ⁻¹ θ`. -/
theorem channels_true : channels true = (Real.goldenRatio : ℂ)⁻¹ * twist := by
  have hg : (Real.goldenRatio : ℂ) ≠ 0 := Anyon.fib_goldenRatio_ne_zero
  have hs : ((√Real.goldenRatio : ℝ) : ℂ)⁻¹ * ((√Real.goldenRatio : ℝ) : ℂ)⁻¹ =
      (Real.goldenRatio : ℂ)⁻¹ := by
    rw [← sq, Anyon.fib_inv_sqrt_sq]
  rw [channels, Fintype.sum_bool, Anyon.fibF_ττττ.1, Anyon.fibF_ττττ.2.2.1]
  simp only [twist, topologicalSpin, Fintype.sum_bool, qdim_fibonacci, if_true,
    if_neg Bool.false_ne_true, Complex.ofReal_one, one_mul, star_inv₀, Complex.star_def,
    Complex.conj_ofReal, Matrix.trace, Matrix.diag_apply, sum_V,
    dif_pos (Anyon.fibN_ττ _), braiding_R]
  linear_combination (Anyon.fibR true true true) * hs -
    ((Real.goldenRatio : ℂ)⁻¹ * Anyon.fibR true true true) * (mul_inv_cancel₀ hg)

/-- Under, they add up to its conjugate. -/
theorem channels_false : channels false = (Real.goldenRatio : ℂ)⁻¹ * star twist := by
  have h : channels false = star (channels true) := by
    simp [channels, mul_comm, mul_left_comm]
  rw [h, channels_true, star_mul']
  simp

/-- The twist has modulus one. -/
theorem star_twist_mul : star twist * twist = 1 :=
  braiding.star_topologicalSpin_mul true

/-- The twist is not real. -/
theorem twist_sq_ne_one : twist * twist ≠ 1 := by
  intro h
  have h0 := Anyon.fib_goldenRatio_ne_zero
  have hφ := Anyon.fib_goldenRatio_sq
  have hω := Anyon.fib_cexp_sq
  have r1 : Anyon.fibR true true true = cexp (Real.pi * I / 5) ^ 3 := by
    rw [Anyon.fibR, if_pos (by decide), if_pos (by decide), if_neg (by decide),
      Anyon.fib_cexp_three]
  have r0 : Anyon.fibR true true false = -cexp (Real.pi * I / 5) := by
    rw [Anyon.fibR, if_pos (by decide), if_pos (by decide), if_pos rfl, Anyon.fib_cexp_neg_four]
  simp only [twist, topologicalSpin, Fintype.sum_bool, qdim_fibonacci, if_true,
    if_neg Bool.false_ne_true, Complex.ofReal_one, one_mul, Matrix.trace, Matrix.diag_apply,
    sum_V, dif_pos (Anyon.fibN_ττ _), braiding_R, r0, r1] at h
  generalize cexp (Real.pi * I / 5) = ω at hω h
  generalize ((Real.goldenRatio : ℝ) : ℂ) = g at hφ h0 hω h
  grind

end LatticeConjectures.FibExample
