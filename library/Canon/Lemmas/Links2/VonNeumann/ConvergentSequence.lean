/-
A faithful tracial state of the C*-algebra of convergent sequences.
-/
import Canon.Published2.GNS
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousMap

/-!
# The trace of a convergent sequence

The convergent sequences of complex numbers are the continuous functions on the one-point
compactification of the natural numbers.  Their C*-algebra has a faithful tracial state, which sends
a sequence `f` to the sum of the numbers `f n / 2 ^ (n + 1)`.

## Main definition

* `Published2.ConvergentSequence.tracialState`
-/

open Filter
open scoped ComplexOrder Topology

noncomputable section

namespace Published2.ConvergentSequence

/-- Convergent sequences with the same terms and the same limit are equal. -/
theorem ext_coe {f g : C(OnePoint ℕ, ℂ)} (h : ∀ n : ℕ, f n = g n)
    (h' : f OnePoint.infty = g OnePoint.infty) : f = g :=
  ContinuousMap.ext fun x => OnePoint.rec h' h x

/-- The terms of a convergent sequence tend to its limit. -/
theorem tendsto_apply (a : C(OnePoint ℕ, ℂ)) :
    Tendsto (fun n : ℕ => a n) atTop (𝓝 (a OnePoint.infty)) := by
  rw [← Nat.cofinite_eq_atTop, ← cocompact_eq_cofinite, ← coclosedCompact_eq_cocompact]
  exact (a.continuous.tendsto _).comp OnePoint.tendsto_coe_infty

/-- The series that defines the trace of a convergent sequence converges. -/
theorem summable_weight (f : C(OnePoint ℕ, ℂ)) :
    Summable fun n : ℕ => (2⁻¹ : ℂ) ^ (n + 1) * f n := by
  have h : Summable fun n : ℕ => (2⁻¹ : ℝ) ^ (n + 1) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  refine Summable.of_norm_bounded (h.mul_right ‖f‖) fun n => ?_
  rw [norm_mul, norm_pow, norm_inv, Complex.norm_ofNat]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (by positivity)

/-- The functional that sends a convergent sequence `f` to the sum of the numbers
`f n / 2 ^ (n + 1)`. -/
def weightedSum : C(OnePoint ℕ, ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∑' n : ℕ, (2⁻¹ : ℂ) ^ (n + 1) * f n
  map_add' f g := by
    rw [← (summable_weight f).tsum_add (summable_weight g)]
    exact tsum_congr fun n => mul_add _ _ _
  map_smul' c f := by
    rw [RingHom.id_apply, smul_eq_mul, ← tsum_mul_left]
    exact tsum_congr fun n => mul_left_comm _ _ _

/-- The value of the functional on a positive element. -/
theorem weightedSum_star_mul_self (f : C(OnePoint ℕ, ℂ)) :
    weightedSum (star f * f) = ((∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + 1) * ‖f n‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  push_cast
  rw [← Complex.conj_mul']
  rfl

/-- The series of the positive element converges. -/
theorem summable_weight_norm (f : C(OnePoint ℕ, ℂ)) :
    Summable fun n : ℕ => (2⁻¹ : ℝ) ^ (n + 1) * ‖f n‖ ^ 2 := by
  refine Complex.summable_ofReal.1 ((summable_weight (star f * f)).congr fun n => ?_)
  push_cast
  rw [← Complex.conj_mul']
  rfl

/-- The functional is a tracial state. -/
def tracialState : TracialState C(OnePoint ℕ, ℂ) where
  toLinearMap := weightedSum
  nonneg f := by
    rw [weightedSum_star_mul_self]
    exact Complex.zero_le_real.2 (tsum_nonneg fun n => by positivity)
  bounded f := ⟨‖f‖ ^ 2, fun g => by
    rw [weightedSum_star_mul_self, weightedSum_star_mul_self, ← Complex.ofReal_mul,
      Complex.real_le_real, ← tsum_mul_left]
    refine (summable_weight_norm _).tsum_le_tsum (fun n => ?_) ((summable_weight_norm g).mul_left _)
    rw [ContinuousMap.mul_apply, norm_mul, mul_pow, mul_left_comm]
    gcongr
    exact f.norm_coe_le_norm _⟩
  map_one := by
    have h : ∑' n : ℕ, (2⁻¹ : ℂ) * 2⁻¹ ^ n = 1 := by
      rw [tsum_mul_left, tsum_geometric_of_norm_lt_one (by norm_num)]
      norm_num
    exact (tsum_congr fun n => (mul_one _).trans (pow_succ' _ _)).trans h
  map_mul_comm f g := by rw [mul_comm]

/-- The tracial state is faithful. -/
theorem tracialState_pos {f : C(OnePoint ℕ, ℂ)} (hf : f ≠ 0) :
    0 < tracialState (star f * f) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, f n ≠ 0 := by
    by_contra! h
    exact hf (ext_coe h (tendsto_nhds_unique (tendsto_apply f)
      (tendsto_const_nhds.congr fun n => (h n).symm)))
  refine (Complex.zero_lt_real.2 ?_).trans_eq (weightedSum_star_mul_self f).symm
  exact (summable_weight_norm f).tsum_pos (fun n => by positivity) n (by positivity)

end Published2.ConvergentSequence

end
