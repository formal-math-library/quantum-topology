/-
The covariant derivative bounds test sections if it does so far out.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Poincare
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Test
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Kato
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.CoulombPart

/-!
# A gap far out is a gap

Let the covariant derivative of a connection bound test sections far out in `L²`.  Then it bounds
them everywhere, if all components of the manifold have points far out.  The constant does not
depend on the connection or on the bundle, because only the lengths of the sections matter.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.abs_inner_deriv_le`: the length of a section.
* `FurtherProofs.InstantonKnot.MetricFrame.exists_hasGap`: the bound.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (IsExhaustion)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}

/-- The length of a section changes at most as fast as the covariant derivative allows. -/
theorem QuaternionBundle.abs_inner_deriv_le {F : QuaternionBundle T}
    {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (φ : M → ℍ[ℝ]) {x : M} {i : Fin n}
    (hA : (A x i).re = 0) : |⟪φ x, F.deriv i φ x⟫| ≤ ‖φ x‖ * |‖F.covForm A φ x i‖| := by
  have h1 : ⟪φ x, ⁅A x i, φ x⁆⟫ = 0 := by
    have h2 := PropertyP.inner_lie_left hA (φ x) (φ x)
    rw [real_inner_comm] at h2
    linarith
  have h2 : ⟪φ x, F.deriv i φ x⟫ = ⟪φ x, F.covForm A φ x i⟫ := by
    rw [covForm_apply, inner_add_right, h1, add_zero]
  rw [h2, abs_norm]
  exact abs_real_inner_le_norm _ _

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/-- **A gap far out is a gap.** -/
theorem MetricFrame.exists_hasGap (T : MetricFrame I M n) {τ : M → ℝ}
    (hτ : IsExhaustion T.frame τ) {t : ℝ}
    (ht : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ x ∈ U, t + 1 < τ x) :
    ∃ D : ℝ≥0, ∀ (F : QuaternionBundle T) (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (C : ℝ≥0),
      (∀ x i, (A x i).re = 0) →
      (∀ φ, F.IsTest φ → eLpNorm φ 2 (T.volume.restrict {x | t < τ x}) ≤
        C * eLpNorm (F.covForm A φ) 2 T.volume) → F.HasGap A (D * (1 + C)) := by
  obtain ⟨D, hD⟩ := (MetricBundle.trivial T ℝ).exists_eLpNorm_le_add hτ ht
  refine ⟨D, fun F A C hA hC φ hφ => ?_⟩
  obtain ⟨f, hf, hfφ, hfd, hlim⟩ := hφ.isSmooth.exists_seq_tendsto_norm
    fun i x => F.abs_inner_deriv_le φ (hA x i)
  have h2 (m : ℕ) : eLpNorm (f m) 2 T.volume ≤
      (D * (1 + C) : ℝ≥0) * eLpNorm (F.covForm A φ) 2 T.volume := by
    refine (hD (f m) (MetricBundle.isSmooth_trivial.2 (hf m)) (hφ.hasCompactSupport.mono
      fun x hx hx0 => hx (abs_nonpos_iff.1 ((hfφ m x).trans_eq (by rw [hx0, norm_zero]))))).trans ?_
    rw [ENNReal.coe_mul, mul_assoc, ENNReal.coe_add, ENNReal.coe_one, add_mul, one_mul]
    refine mul_le_mul' le_rfl (add_le_add (eLpNorm_mono fun x => ?_)
      ((eLpNorm_mono fun x => hfφ m x).trans (hC φ hφ)))
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have h3 := hfd m i x
    rw [abs_norm] at h3
    rw [MetricBundle.gradient_apply, MetricBundle.deriv_trivial]
    exact h3
  rw [← eLpNorm_norm]
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun m => (hf m).continuous.aestronglyMeasurable) _
    (ae_of_all _ hlim)).trans ?_
  exact liminf_le_of_le (by isBoundedDefault) fun b hb => hb.exists.elim fun m hm => hm.trans (h2 m)

end FurtherProofs.InstantonKnot
