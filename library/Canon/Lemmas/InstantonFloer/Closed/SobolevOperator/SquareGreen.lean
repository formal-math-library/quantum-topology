/-
Square integrals of the bounded solutions of an equation with constant coefficients.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.AdjointPairing
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Square integrals of solutions

Let `A` be a diagonal operator on a Hilbert space whose eigenvalues have at least the distance `μ`
from zero.  A decaying solution of `v' + A v = f` is bounded by the square integral of `f`, in every
point and in square mean.

## Main results

* `FarTopology.InstantonClosed.Cylinder.IsSolution.mul_norm_sq_le`: the bound in each point.
* `FarTopology.InstantonClosed.Cylinder.IsSolution.mul_integral_norm_sq_le`: the bound in mean.
-/

open Set Filter Topology MeasureTheory Real
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

/-- The scalar equation `u' + a u = f`. -/
private theorem scalar_bounds {a : ℝ} {u f : ℝ → ℝ} (hu : ∀ t, HasDerivAt u (f t - a * u t) t)
    (hf : Continuous f) (hui : Integrable fun t => u t ^ 2) (hfi : Integrable fun t => f t ^ 2)
    (h0 : Tendsto u atBot (𝓝 0)) (h1 : Tendsto u atTop (𝓝 0)) :
    (∀ t, |a| * u t ^ 2 ≤ ∫ s, f s ^ 2) ∧ a ^ 2 * ∫ t, u t ^ 2 ≤ ∫ t, f t ^ 2 := by
  have hc : Continuous u := continuous_iff_continuousAt.2 fun t => (hu t).continuousAt
  set g : ℝ → ℝ := fun t => 2 * u t * (f t - a * u t)
  have hg (t : ℝ) : HasDerivAt (fun s => u s ^ 2) (g t) t := by
    simpa [g] using (hu t).fun_pow 2
  have hgi : Integrable g := by
    refine (((hui.add hfi).add (hui.const_mul (2 * |a|)))).mono'
      (by fun_prop) (.of_forall fun t => ?_)
    have h2 : |2 * u t * f t| ≤ u t ^ 2 + f t ^ 2 := abs_le.2
      ⟨by nlinarith [sq_nonneg (u t + f t)], by nlinarith [sq_nonneg (u t - f t)]⟩
    have h3 : g t = 2 * u t * f t - 2 * a * u t ^ 2 := by ring
    rw [h3, Real.norm_eq_abs]
    refine (abs_sub _ _).trans (add_le_add h2 ?_)
    rw [abs_mul, abs_mul, abs_two, abs_of_nonneg (sq_nonneg (u t))]
  have hle (t : ℝ) : a * g t ≤ f t ^ 2 := by
    nlinarith [sq_nonneg (f t - a * u t), sq_nonneg (a * u t)]
  have h2 : Tendsto (fun t => u t ^ 2) atBot (𝓝 0) := by simpa using h0.pow 2
  have h3 : Tendsto (fun t => u t ^ 2) atTop (𝓝 0) := by simpa using h1.pow 2
  have hset (s : Set ℝ) : a * ∫ t in s, g t ≤ ∫ t, f t ^ 2 := by
    rw [← integral_const_mul]
    exact (integral_mono (hgi.restrict.const_mul a) hfi.restrict hle).trans
      (setIntegral_le_integral hfi (.of_forall fun t => sq_nonneg _))
  refine ⟨fun t => ?_, ?_⟩
  · rcases le_total 0 a with ha | ha
    · have h4 := integral_Iic_of_hasDerivAt_of_tendsto' (a := t) (fun s _ => hg s)
        hgi.integrableOn h2
      rw [abs_of_nonneg ha, ← sub_zero (u t ^ 2), ← h4]
      exact hset _
    · have h4 := integral_Ioi_of_hasDerivAt_of_tendsto' (a := t) (fun s _ => hg s)
        hgi.integrableOn h3
      rw [abs_of_nonpos ha, neg_mul_comm, ← zero_sub, ← h4]
      exact hset _
  · have h4 : ∫ t, g t = 0 := by
      simpa using integral_of_hasDerivAt_of_tendsto hg hgi h2 h3
    have h5 : ∫ t, a * g t ≤ ∫ t, (f t ^ 2 - a ^ 2 * u t ^ 2) :=
      integral_mono (hgi.const_mul a) (hfi.sub (hui.const_mul _)) fun t => by
        show a * (2 * u t * (f t - a * u t)) ≤ f t ^ 2 - a ^ 2 * u t ^ 2
        nlinarith [sq_nonneg (f t - a * u t)]
    rw [integral_const_mul, h4, mul_zero, integral_sub hfi (hui.const_mul _),
      integral_const_mul] at h5
    linarith

/-- Decaying paths tend to zero. -/
theorem IsDecayingPath.tendsto_zero {E : Type*} [NormedAddCommGroup E] {κ : ℝ} {g : ℝ → E}
    (hκ : 0 < κ) (hg : IsDecayingPath κ g) {l : Filter ℝ} (hl : Tendsto (fun t => |t|) l atTop) :
    Tendsto g l (𝓝 0) := by
  obtain ⟨C, hC⟩ := hg
  refine squeeze_zero_norm hC ?_
  have h := tendsto_exp_atBot.comp (hl.const_mul_atTop_of_neg (neg_neg_iff_pos.2 hκ))
  simpa using h.const_mul C

/-- Bounded decaying paths are square integrable. -/
theorem IsDecayingPath.integrable_norm_sq {E : Type*} [NormedAddCommGroup E] {κ : ℝ} {f : ℝ →ᵇ E}
    (hκ : 0 < κ) (hf : IsDecayingPath κ f) : Integrable fun t => ‖f t‖ ^ 2 :=
  ((hf.integrable_norm hκ f.continuous).const_mul ‖f‖).mono' (by fun_prop)
    (.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
      exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm t) (norm_nonneg _))

namespace IsSolution

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : HilbertBasis ι ℝ H}
  {lam : ι → ℝ} {κ μ : ℝ} {f v : ℝ →ᵇ H}

/-- The length of a vector and its coefficients. -/
private theorem hasSum_sq (x : H) : HasSum (fun k => ⟪b k, x⟫ ^ 2) (‖x‖ ^ 2) := by
  have h := b.hasSum_inner_mul_inner x x
  simp only [fun k => real_inner_comm (b k) x, ← sq, real_inner_self_eq_norm_sq] at h
  exact h

/-- The coefficients of a decaying path are square integrable. -/
private theorem integrable_coefficient (hκ : 0 < κ) (hf : IsDecayingPath κ f) (k : ι) :
    Integrable fun t => ⟪b k, f t⟫ ^ 2 :=
  (hf.integrable_norm_sq hκ).mono'
    ((continuous_const.inner f.continuous).pow 2).aestronglyMeasurable (.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_inner_le k _) 2)

/-- Finitely many coefficients of a decaying path. -/
private theorem sum_integral_le (hκ : 0 < κ) (hf : IsDecayingPath κ f) (F : Finset ι) :
    ∑ k ∈ F, ∫ t, ⟪b k, f t⟫ ^ 2 ≤ ∫ t, ‖f t‖ ^ 2 := by
  rw [← integral_finsetSum _ fun k _ => integrable_coefficient hκ hf k]
  exact integral_mono (integrable_finsetSum _ fun k _ => integrable_coefficient hκ hf k)
    (hf.integrable_norm_sq hκ) fun t => sum_inner_sq_le F (f t)

variable (hv : IsSolution b lam f v) (hκ : 0 < κ) (hf : IsDecayingPath κ f)
  (hvd : IsDecayingPath κ v)
include hv hκ hf hvd

/-- The bounds of one coefficient. -/
private theorem coefficient_bounds (k : ι) :
    (∀ t, |lam k| * ⟪b k, v t⟫ ^ 2 ≤ ∫ s, ⟪b k, f s⟫ ^ 2) ∧
      lam k ^ 2 * ∫ t, ⟪b k, v t⟫ ^ 2 ≤ ∫ t, ⟪b k, f t⟫ ^ 2 := by
  have h {l : Filter ℝ} (hl : Tendsto (fun t => |t|) l atTop) :
      Tendsto (fun t => ⟪b k, v t⟫) l (𝓝 0) :=
    squeeze_zero_norm (fun t => abs_inner_le k (v t)) (by simpa using (hvd.tendsto_zero hκ hl).norm)
  exact scalar_bounds (hv k) (continuous_const.inner f.continuous) (integrable_coefficient hκ hvd k)
    (integrable_coefficient hκ hf k) (h tendsto_abs_atBot_atTop) (h tendsto_abs_atTop_atTop)

/-- **A solution is bounded in each point** by the square integral of the right side. -/
theorem mul_norm_sq_le (hlam : ∀ k, μ ≤ |lam k|) (t : ℝ) : μ * ‖v t‖ ^ 2 ≤ ∫ s, ‖f s‖ ^ 2 := by
  refine le_of_tendsto' ((hasSum_sq (b := b) (v t)).mul_left μ) fun F =>
    (Finset.sum_le_sum fun k _ => ?_).trans (sum_integral_le (b := b) hκ hf F)
  exact (mul_le_mul_of_nonneg_right (hlam k) (sq_nonneg _)).trans
    ((hv.coefficient_bounds hκ hf hvd k).1 t)

/-- **A solution is bounded in square mean** by the right side. -/
theorem mul_integral_norm_sq_le [Countable ι] (hμ : 0 ≤ μ) (hlam : ∀ k, μ ≤ |lam k|) :
    μ ^ 2 * ∫ t, ‖v t‖ ^ 2 ≤ ∫ t, ‖f t‖ ^ 2 := by
  have h : Tendsto (fun F : Finset ι => ∫ t, ∑ k ∈ F, ⟪b k, v t⟫ ^ 2) atTop
      (𝓝 (∫ t, ‖v t‖ ^ 2)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖v t‖ ^ 2)
      (.of_forall fun F => (continuous_finsetSum _ fun k _ =>
        (continuous_const.inner v.continuous).pow 2).aestronglyMeasurable)
      (.of_forall fun F => .of_forall fun t => ?_) (hvd.integrable_norm_sq hκ)
      (.of_forall fun t => hasSum_sq (v t))
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _)]
    exact sum_inner_sq_le F (v t)
  refine le_of_tendsto' (h.const_mul (μ ^ 2)) fun F => ?_
  rw [integral_finsetSum _ fun k _ => integrable_coefficient hκ hvd k, Finset.mul_sum]
  refine (Finset.sum_le_sum fun k _ => ?_).trans (sum_integral_le (b := b) hκ hf F)
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun t => sq_nonneg _))
    (hv.coefficient_bounds hκ hf hvd k).2
  rw [← sq_abs (lam k)]
  exact pow_le_pow_left₀ hμ (hlam k) 2

end IsSolution

end FarTopology.InstantonClosed.Cylinder
