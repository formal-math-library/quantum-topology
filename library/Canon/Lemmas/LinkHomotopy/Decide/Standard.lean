/-
Rational points on a circle.
-/
import Canon.Lemmas.LinkHomotopy.Decide.CircleGenerators

/-!
# Rational points on the circle of radius one half

The rational parametrisation of the circle gives, at the natural numbers, rational points that
are a certified distance apart.  Links are closed up over these points.

## Main definitions and results

* `LinkHomotopy.ratPoint`, `LinkHomotopy.stdPoints`.
* `LinkHomotopy.onCircle_stdPoints`, `LinkHomotopy.le_norm_ratPoint_sub`.
-/

open Function
open DiscStringLink (openDisc centres)

noncomputable section

namespace LinkHomotopy

/-- The rational parametrisation of the circle of radius one half. -/
def ratPoint (t : ℝ) : ℂ := ⟨(1 - t ^ 2) / (2 * (1 + t ^ 2)), t / (1 + t ^ 2)⟩

/-- The parametrised points lie on the circle. -/
theorem norm_ratPoint (t : ℝ) : ‖ratPoint t‖ = 1 / 2 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm, Complex.normSq_apply,
    ratPoint]
  field_simp
  ring

/-- The square of a chord. -/
theorem normSq_ratPoint_sub (s t : ℝ) :
    Complex.normSq (ratPoint s - ratPoint t) =
      (s - t) ^ 2 / ((1 + s ^ 2) * (1 + t ^ 2)) := by
  rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  simp only [ratPoint]
  field_simp
  ring

/-- The parametrisation is injective. -/
theorem ratPoint_injective : Injective ratPoint := fun s t e => by
  have h := normSq_ratPoint_sub s t
  rw [e, sub_self, map_zero, eq_comm, div_eq_zero_iff] at h
  rcases h with h | h
  · exact sub_eq_zero.1 (sq_eq_zero_iff.1 h)
  · exact absurd h (by positivity)

/-- The parametrisation is continuous. -/
theorem continuous_ratPoint : Continuous ratPoint :=
  Complex.equivRealProdCLM.symm.continuous.comp
    ((Continuous.div (by fun_prop) (by fun_prop) fun t => by positivity).prodMk
      (Continuous.div (by fun_prop) (by fun_prop) fun t => by positivity))

/-- The parametrised points lie in the open disc. -/
theorem ratPoint_mem (t : ℝ) : ratPoint t ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_ratPoint]
  norm_num

/-- The first `n` rational points. -/
def stdPoints (n : ℕ) : Fin n ↪ openDisc where
  toFun k := ⟨ratPoint (k : ℕ), ratPoint_mem _⟩
  inj' _ _ e := Fin.ext (Nat.cast_injective (ratPoint_injective (congrArg Subtype.val e)))

/-- The centres of the rational points. -/
theorem centres_stdPoints (n : ℕ) (k : Fin n) :
    centres (stdPoints n) k = ratPoint (k : ℕ) :=
  rfl

/-- The rational points lie on the circle. -/
theorem onCircle_stdPoints (n : ℕ) : OnCircle (stdPoints n) := fun _ => norm_ratPoint _

/-- Different rational points among the first `n` are far apart. -/
theorem le_norm_ratPoint_sub {n j k : ℕ} (hjk : j ≠ k) (hj : j < n) (hk : k < n) :
    ((n : ℝ) ^ 2 + 1)⁻¹ ≤ ‖ratPoint j - ratPoint k‖ := by
  have h1 : (1 : ℝ) ≤ ((j : ℝ) - k) ^ 2 := by
    have h : (1 : ℤ) ≤ ((j : ℤ) - k) ^ 2 := by
      have : (j : ℤ) - k ≠ 0 := by omega
      have := Int.one_le_abs this
      nlinarith [sq_abs ((j : ℤ) - k)]
    exact_mod_cast h
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj.le
  have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk.le
  rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), Complex.sq_norm, normSq_ratPoint_sub,
    inv_pow, inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div,
    le_div_iff₀ (by positivity), one_mul]
  nlinarith [mul_le_mul (add_le_add_right (pow_le_pow_left₀ (Nat.cast_nonneg j) hj' 2) 1)
    (add_le_add_right (pow_le_pow_left₀ (Nat.cast_nonneg k) hk' 2) 1) (by positivity) (by positivity),
    sq_nonneg ((n : ℝ) ^ 2 + 1)]

end LinkHomotopy

end
