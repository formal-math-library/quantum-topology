/-
The Sobolev estimates of the gradient of a perturbation.
-/
import Canon.InstantonFloer.Closed.Perturbation
import Canon.Lemmas.InstantonFloer.ConstantCylinder
import Canon.Lemmas.InstantonFloer.PerturbationBounds
import Canon.Lemmas.InstantonFloer.PerturbationSeries
import Canon.Lemmas.Manifold.FrameVolumeFinite
import Mathlib.Analysis.MeanInequalities

/-!
# Sobolev estimates of the gradient of a perturbation

The bounds that a family asks of the terms pass to the series.

* `InstantonFloer.Closed.PerturbationFamily.exists_lipschitz_gradient`: the gradient of a
  perturbation is Lipschitz in every `L^p`, `p ≥ 1`, with constant a multiple of the norm.
* `InstantonFloer.Closed.PerturbationFamily.exists_sobolevNorm_smul_grad_le`: a multiple of the
  gradient of one cylinder function grows like the `m`-th power of the connection in `L^p_m`.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set MeasureTheory Filter

noncomputable section

namespace InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]
  {e : OrientedFrame o}

/-- The `L^p` norm of a 1-form is that of the pointwise norms of its components. -/
theorem sobolevNorm_zero_order (p : ℝ) (b : Form M) : sobolevNorm e 0 p b =
    (∫ x, ∑ a, ‖b a x‖ ^ p ∂Manifold.frameVolume e.toFun) ^ (1 / p) := by
  simp [sobolevNorm, OrientedFrame.iteratedDeriv]

/-- The `L^p_m` norm of a smooth 1-form is absolutely homogeneous. -/
theorem sobolevNorm_const_smul (m : ℕ) {p : ℝ} (hp : 0 < p) (c : ℝ) {b : Form M}
    (hb : IsConnection b) : sobolevNorm e m p (c • b) = |c| * sobolevNorm e m p b := by
  simp only [sobolevNorm, Pi.smul_apply, e.iteratedDeriv_const_smul _ c (hb _).1, norm_smul,
    Real.norm_eq_abs, Real.mul_rpow (abs_nonneg c) (norm_nonneg _), ← Finset.mul_sum,
    integral_const_mul]
  rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) p)
    (integral_nonneg fun _ => by positivity), one_div, Real.rpow_rpow_inv (abs_nonneg c) hp.ne']

namespace PerturbationFamily

variable (P : PerturbationFamily e)

/-- A multiple of the gradient of one cylinder function is bounded in `L^p_m` by the weighted
absolute value of the factor and the `m`-th power of the `L^p_m` norm of the connection. -/
theorem exists_sobolevNorm_smul_grad_le (m p : ℕ) (hp : 2 ≤ p) (hmp : 2 < m * p) :
    ∃ K, ∀ i (c : ℝ) A, IsConnection A → sobolevNorm e m p (c • P.grad i A) ≤
      K * (P.weight i * |c|) * (1 + sobolevNorm e m p A) ^ m := by
  obtain ⟨K, hK⟩ := P.bound_grad_sobolev 0 m p hp hmp
  refine ⟨K, fun i c A hA => ?_⟩
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have h := hK i A 0 hA (fun _ => ⟨contMDiff_const, fun _ => by simp⟩)
    (by rw [sobolevNorm_zero e m hp0.ne']; exact zero_le_one)
  rw [show derivAlong (P.grad i) 0 A 0 = P.grad i A by funext a x; simp [derivAlong]] at h
  rw [sobolevNorm_const_smul m hp0 c (P.isGradient i A hA).1]
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg c)).trans_eq (by ring)

/-- **The gradient of a perturbation is Lipschitz in every `L^p`, `p ≥ 1`**, with a constant
proportional to the norm of the perturbation. -/
theorem exists_lipschitz_gradient : ∃ K, ∀ (π : P.Element) (p : ℝ) (A A' : Form M), 1 ≤ p →
    IsConnection A → IsConnection A' →
      sobolevNorm e 0 p (P.gradient π A - P.gradient π A') ≤
        K * P.norm π * sobolevNorm e 0 p (A - A') := by
  obtain ⟨K₀, hK₀⟩ := P.lipschitz_grad
  obtain ⟨K₁, hK₁0, hK₁⟩ := P.exists_norm_grad_le
  refine ⟨|K₀|, fun π p A A' hp hA hA' => ?_⟩
  have := P.compactSpace
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set D := sobolevNorm e 0 p (A - A')
  have hD : 0 ≤ D := Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _
  set g : ℕ → Form M := fun i => P.grad i A - P.grad i A'
  set u : ℕ → ℝ := fun i => P.weight i * |π.1 i| with hu
  have hu0 : ∀ i, 0 ≤ u i := fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  have hN : 0 ≤ P.norm π := tsum_nonneg hu0
  have hsum : ∀ n, ∑ i ∈ Finset.range n, u i ≤ P.norm π := fun n =>
    π.2.sum_le_tsum _ fun i _ => hu0 i
  have hgc : ∀ i a, Continuous (g i a) := fun i a =>
    ((P.isGradient i A hA).1 a).1.continuous.sub ((P.isGradient i A' hA').1 a).1.continuous
  have hgi : ∀ i, Integrable (fun x => ∑ a, ‖g i a x‖ ^ p) (Manifold.frameVolume e.toFun) :=
    fun i => (continuous_finsetSum _ fun a _ => (hgc i a).norm.rpow_const fun _ =>
      Or.inr hp0.le).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hgp : ∀ i, (∫ x, ∑ a, ‖g i a x‖ ^ p ∂Manifold.frameVolume e.toFun) ≤
      (|K₀| * P.weight i * D) ^ p := by
    intro i
    have h := (hK₀ i p A A' hp hA hA').trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self K₀) (P.weight_pos i).le) hD)
    rw [sobolevNorm_zero_order] at h
    have h' := Real.rpow_le_rpow (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _) h
      hp0.le
    rwa [one_div, Real.rpow_inv_rpow (integral_nonneg fun _ => by positivity) hp0.ne'] at h'
  set G : ℕ → Form M := fun n a x => ∑ i ∈ Finset.range n, π.1 i • g i a x
  have hpoint : ∀ n a x, ‖G n a x‖ ^ p ≤ P.norm π ^ (p - 1) *
      ∑ i ∈ Finset.range n, u i * (‖g i a x‖ / P.weight i) ^ p := by
    intro n a x
    have hv : ∀ i, 0 ≤ ‖g i a x‖ / P.weight i := fun i =>
      div_nonneg (norm_nonneg _) (P.weight_pos i).le
    have h1 : ‖G n a x‖ ≤ ∑ i ∈ Finset.range n, u i * (‖g i a x‖ / P.weight i) := by
      refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
      rw [norm_smul, Real.norm_eq_abs, hu]
      have := (P.weight_pos i).ne'
      field_simp
    have h2 := h1.trans
      (Real.inner_le_weight_mul_Lp_of_nonneg (Finset.range n) hp u _ hu0 hv)
    have hs0 : 0 ≤ ∑ i ∈ Finset.range n, u i := Finset.sum_nonneg fun i _ => hu0 i
    have hs1 : 0 ≤ ∑ i ∈ Finset.range n, u i * (‖g i a x‖ / P.weight i) ^ p :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hu0 i) (Real.rpow_nonneg (hv i) _)
    refine (Real.rpow_le_rpow (norm_nonneg _) h2 hp0.le).trans ?_
    rw [Real.mul_rpow (Real.rpow_nonneg hs0 _) (Real.rpow_nonneg hs1 _), ← Real.rpow_mul hs0,
      Real.rpow_inv_rpow hs1 hp0.ne', show (1 - p⁻¹) * p = p - 1 by field_simp]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hs0 (hsum n) (by linarith)) hs1
  have hGc : ∀ n, Continuous fun x => ∑ a, ‖G n a x‖ ^ p := fun n =>
    continuous_finsetSum _ fun a _ => (continuous_finsetSum _ fun i _ =>
      (hgc i a).const_smul (π.1 i)).norm.rpow_const fun _ => Or.inr hp0.le
  have hint : ∀ n, (∫ x, ∑ a, ‖G n a x‖ ^ p ∂Manifold.frameVolume e.toFun) ≤
      (|K₀| * P.norm π * D) ^ p := by
    intro n
    have hle : ∀ x, ∑ a, ‖G n a x‖ ^ p ≤ P.norm π ^ (p - 1) *
        ∑ i ∈ Finset.range n, u i / P.weight i ^ p * ∑ a, ‖g i a x‖ ^ p := by
      intro x
      refine (Finset.sum_le_sum fun a _ => hpoint n a x).trans_eq ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Real.div_rpow (norm_nonneg _) (P.weight_pos i).le]
      ring
    refine (integral_mono ((hGc n).integrable_of_hasCompactSupport (.of_compactSpace _))
      ((integrable_finsetSum _ fun i _ => (hgi i).const_mul _).const_mul _) hle).trans ?_
    rw [integral_const_mul, integral_finsetSum _ fun i _ => (hgi i).const_mul _]
    simp only [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun i => u i * (|K₀| * D) ^ p)
      fun i _ => ?_) (Real.rpow_nonneg hN _)).trans ?_
    · refine (mul_le_mul_of_nonneg_left (hgp i) (div_nonneg (hu0 i)
        (Real.rpow_nonneg (P.weight_pos i).le _))).trans_eq ?_
      rw [show |K₀| * P.weight i * D = P.weight i * (|K₀| * D) by ring,
        Real.mul_rpow (P.weight_pos i).le (mul_nonneg (abs_nonneg _) hD)]
      have := (Real.rpow_pos_of_pos (P.weight_pos i) p).ne'
      field_simp
    · rw [← Finset.sum_mul, show |K₀| * P.norm π * D = P.norm π * (|K₀| * D) by ring,
        Real.mul_rpow hN (mul_nonneg (abs_nonneg _) hD), ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine (mul_le_mul_of_nonneg_left (hsum n) (Real.rpow_nonneg hN _)).trans_eq ?_
      rw [← Real.rpow_add_one' hN (by linarith), sub_add_cancel]
  have hlim : ∀ a x, Tendsto (fun n => G n a x) atTop
      (𝓝 ((P.gradient π A - P.gradient π A') a x)) := by
    intro a x
    have h := ((P.summable_gradient π hA a x).hasSum.sub
      (P.summable_gradient π hA' a x).hasSum).tendsto_sum_nat
    simp only [← smul_sub] at h
    exact h
  have hbd : ∀ n a x, ‖G n a x‖ ≤ 2 * K₁ * P.norm π := by
    intro n a x
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (g := fun i => 2 * K₁ * u i) fun i _ => ?_).trans ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        (add_le_add (hK₁ i A hA a x) (hK₁ i A' hA' a x))) (abs_nonneg _)).trans_eq
          (by rw [hu]; ring)
    · rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hsum n) (by positivity)
  have hT : Tendsto (fun n => ∫ x, ∑ a, ‖G n a x‖ ^ p ∂Manifold.frameVolume e.toFun) atTop
      (𝓝 (∫ x, ∑ a, ‖(P.gradient π A - P.gradient π A') a x‖ ^ p
        ∂Manifold.frameVolume e.toFun)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun _ => ∑ _a : Fin 3, (2 * K₁ * P.norm π) ^ p) (fun n => (hGc n).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact Finset.sum_le_sum fun a _ => Real.rpow_le_rpow (norm_nonneg _) (hbd n a x) hp0.le
    · exact tendsto_finsetSum _ fun a _ => (hlim a x).norm.rpow_const (Or.inr hp0.le)
  have hI := le_of_tendsto' hT hint
  rw [sobolevNorm_zero_order]
  refine (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hI (by positivity)).trans_eq ?_
  rw [one_div, Real.rpow_rpow_inv (by positivity) hp0.ne']

end PerturbationFamily

end InstantonFloer.Closed
