/-
Bounds for the coefficients of tangent vectors.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Piece

/-!
# Coefficients of tangent vectors

Near a point at which the differential of a map to a vector space is injective, the coefficients of
tangent vectors in the frames are bounded by the lengths of the images.

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.exists_abs_le`: the bound.
-/

open scoped Manifold ContDiff Topology
open Function Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Linearly independent vectors which depend continuously on a point stay so, with a uniform bound
for the coefficients of combinations. -/
private theorem exists_norm_le {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {n : ℕ} {b : X → Fin n → V} {x : X} (hb : ContinuousAt b x)
    (hi : LinearIndependent ℝ (b x)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, ∀ c : Fin n → ℝ, ‖c‖ ≤ C * ‖∑ i, c i • b y i‖ := by
  obtain ⟨K, hK, h⟩ := (Fintype.linearCombination ℝ (b x)).exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 hi.fintypeLinearCombination_injective)
  have h1 (c : Fin n → ℝ) : ‖c‖ ≤ K * ‖∑ i, c i • b x i‖ := by
    simpa [Fintype.linearCombination_apply] using h.le_mul_dist c 0
  have h2 : ∀ᶠ y in 𝓝 x, ∑ i, ‖b x i - b y i‖ < (2 * K : ℝ)⁻¹ := by
    refine ContinuousAt.eventually_lt (f := fun y => ∑ i, ‖b x i - b y i‖) ?_ continuousAt_const
      (by simpa using hK)
    exact tendsto_finsetSum _ fun i _ =>
      (continuousAt_const.sub ((continuous_apply i).continuousAt.comp hb)).norm
  refine ⟨2 * K, by positivity, h2.mono fun y hy c => ?_⟩
  have h3 : ‖∑ i, c i • b x i‖ ≤ ‖∑ i, c i • b y i‖ + ‖c‖ * (2 * K : ℝ)⁻¹ := by
    have h4 : ∑ i, c i • b x i = ∑ i, c i • b y i + ∑ i, c i • (b x i - b y i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_sub, add_sub_cancel]
    rw [h4]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans ?_))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hy.le (norm_nonneg c))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (norm_le_pi_norm c i) (norm_nonneg _)
  have hK' : (0 : ℝ) < K := hK
  have h5 := (h1 c).trans (mul_le_mul_of_nonneg_left h3 hK'.le)
  have h6 : (K : ℝ) * (‖c‖ * (2 * K : ℝ)⁻¹) = ‖c‖ / 2 := by field_simp
  rw [mul_add, h6] at h5
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

/-- **The coefficients of tangent vectors** are bounded by their images under an immersion. -/
theorem MetricFrame.exists_abs_le (T : MetricFrame I M n) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : M → V} {x : M} (hf : ContMDiffAt I 𝓘(ℝ, V) ∞ f x)
    (hi : Injective (mfderiv I 𝓘(ℝ, V) f x)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, ∀ (c : Fin n → ℝ) (i : Fin n),
      |c i| ≤ C * ‖∑ j, c j • frameDeriv T.frame j f y‖ := by
  obtain ⟨k, hk⟩ := T.exists_mem_source x
  have h1 : LinearIndependent ℝ fun i => frameDeriv (T.gauge k) i f x :=
    ((T.isLocalFrameOn_gauge k).linearIndependent hk).map' (mfderiv I 𝓘(ℝ, V) f x).toLinearMap
      (LinearMap.ker_eq_bot.2 hi)
  have h2 : ContinuousAt (fun y i => frameDeriv (T.gauge k) i f y) x :=
    continuousAt_pi.2 fun i => (contMDiffAt_frameDeriv
      ((T.isLocalFrameOn_gauge k).contMDiffAt (T.isOpen_source _) hk i) hf).continuousAt
  obtain ⟨C, hC, h⟩ := exists_norm_le h2 h1
  refine ⟨n * C, by positivity, h.mono fun y hy c i => ?_⟩
  set d : Fin n → ℝ := fun a => ∑ j, T.turn k y a j * c j with hd
  have h3 : ∑ j, c j • frameDeriv T.frame j f y = ∑ a, d a • frameDeriv (T.gauge k) a f y := by
    have h4 (j : Fin n) : frameDeriv T.frame j f y =
        ∑ a, T.turn k y a j • frameDeriv (T.gauge k) a f y := by
      unfold frameDeriv
      conv_lhs => rw [T.frame_eq_sum_gauge k j y]
      rw [map_sum]
      exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
    simp only [h4, Finset.smul_sum, hd, Finset.sum_smul, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  have h5 : c i = ∑ a, T.turn k y a i * d a := by
    simpa using (T.sum_turn_smul_sum k y c i).symm
  rw [h3, h5, mul_assoc]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ ‖d‖ fun a _ => ?_).trans ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (T.abs_turn_le_one k y a i)).trans
      (norm_le_pi_norm d a)
  · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hy d) (Nat.cast_nonneg _)

end FurtherProofs.InstantonKnot
