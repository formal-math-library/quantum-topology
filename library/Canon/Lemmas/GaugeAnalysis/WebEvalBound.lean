/-
Cylinder functions are bounded on all connections.
-/
import Canon.Lemmas.GaugeAnalysis.WebValue

/-!
# Bounds of cylinder functions

Holonomies are rotations and unit quaternions, which form bounded sets, and the density of a
cylinder datum has integral one; so its cylinder function is bounded by one constant on the
connections of all bundles.

## Main results

* `GaugeAnalysis.FrameSystem.IsEndpoint.star_mul_self`: holonomy is unitary.
* `GaugeAnalysis.exists_abs_eval_le`: the bound.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonWeb MeasureTheory

noncomputable section

namespace GaugeAnalysis

attribute [local instance] starModule_quaternion_real

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

/-- **Holonomy around a closed curve is unitary.** -/
theorem FrameSystem.IsEndpoint.star_mul_self {ι : Type*} {𝔸 : Type} [NormedRing 𝔸]
    [NormedAlgebra ℝ 𝔸] [StarRing 𝔸] [ContinuousStar 𝔸] [StarModule ℝ 𝔸]
    {F : FrameSystem n I M ι 𝔸} {α : ι → Coord n → Coord n →L[ℝ] 𝔸} {c : ℝ → M} {a b : ℝ} {i : ι}
    {x : Coord n} {v : 𝔸} (h : F.IsEndpoint α c a b i x v) (hα : F.IsPotential α)
    (hc : ContMDiff 𝓘(ℝ) I ∞ c) (hab : a ≤ b) (hper : c b = c a)
    (hcov : ∀ t ∈ Icc a b, ∃ i, ∃ x ∈ F.dom i, F.chart i x = c t) (hx : x ∈ F.dom i)
    (hcx : F.chart i x = c a) : star v * v = 1 := by
  obtain ⟨u, hu, hu1, rfl⟩ := h
  rw [hu.star_mul_eq hu hα hc hcov ⟨hab, le_rfl⟩ ⟨le_rfl, hab⟩ hx hx (hcx.trans hper.symm) hcx, hu1,
    star_one, one_mul]

variable [IsManifold I ∞ M] {S U w : Set M} {A : BifoldAtlas n I M S}

/-- **Cylinder functions are bounded**, with one bound for all bundles and connections. -/
theorem exists_abs_eval_le (D : CylinderDatum A U w) :
    ∃ C, ∀ (P : BifoldBundle A) (L : SpinLift P (U \ (S ∪ w))) (B : FrameOneForm A),
      P.IsConnection B → |D.eval L B| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : (Fin D.l → ℍ[ℝ]) × (Fin D.l → End3))
    1).exists_bound_of_continuousOn D.contDiff_h.continuous.continuousOn
  refine ⟨C, fun P L B hB => ?_⟩
  have hv : ∀ y : EuclideanSpace ℝ (Fin 2), ‖y‖ ≤ 1 → |D.value L B y| ≤ C := fun y hy => by
    unfold CylinderDatum.value
    split_ifs with h
    · obtain ⟨p, x, g, R, hx, hp, hk, hgR⟩ := h.choose_spec.1
      rw [hgR]
      refine hC (g, R) (mem_closedBall_zero_iff.2 (max_le ((pi_norm_le_iff_of_nonneg zero_le_one).2
        fun k => ?_) ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_)))
      · cases hm : D.marked k
        · simp [(hk k).2.2.2 hm]
        · have h1 := FrameSystem.IsEndpoint.star_mul_self (F := spinFrames L)
            (i := ⟨p, (hp ⟨k, hm⟩).1⟩) ((isSpinHolonomy_iff (hp ⟨k, hm⟩).1).1 ((hk k).2.2.1 hm))
            (isPotential_spinPotential L hB) (contMDiff_loop D k y) Real.two_pi_pos.le
            (loop_closed D k y) (fun t _ => by
              obtain ⟨q, hq, z, hz, hqz⟩ := L.exists_piece _ (marked_mem D hm hy t)
              exact ⟨⟨q, hq⟩, z, hz, hqz⟩) (hp ⟨k, hm⟩).2 (hk k).1
          have h2 := CStarRing.norm_star_mul_self (x := g k)
          rw [h1, norm_one] at h2
          nlinarith [norm_nonneg (g k)]
      · have h1 := FrameSystem.IsEndpoint.star_mul_self (F := rotationFrames P)
          (isHolonomy_iff.1 (hk k).2.1) (isPotential_formPotential hB) (contMDiff_loop D k y)
          Real.two_pi_pos.le (loop_closed D k y)
          (fun t _ => exists_isRegularPoint A (D.regular_q k t y hy)) hx (hk k).1
        have h2 := CStarRing.norm_star_mul_self (x := R k)
        rw [h1, norm_one] at h2
        nlinarith [norm_nonneg (R k)]
    · simpa using (norm_nonneg _).trans (hC 0 (by simp))
  have hi : Integrable D.μ := by
    by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans D.integral_μ)
  obtain ⟨r, hr, hμ⟩ := D.support_μ
  change ‖∫ y, D.value L B y * D.μ y‖ ≤ C
  refine (norm_integral_le_of_norm_le (hi.const_mul C) (ae_of_all _ fun y => ?_)).trans_eq
    (by rw [integral_const_mul, D.integral_μ, mul_one])
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (D.nonneg_μ y)]
  rcases le_or_gt ‖y‖ 1 with hy | hy
  · exact mul_le_mul_of_nonneg_right (hv y hy) (D.nonneg_μ y)
  · simp [hμ y (hr.trans hy).le]

end GaugeAnalysis

end
