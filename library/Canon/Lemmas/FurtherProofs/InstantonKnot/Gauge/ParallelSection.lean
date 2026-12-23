/-
The extension of parallel imaginary sections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Recentre
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Stabilizer

/-!
# Parallel sections and the gauge transformations which keep a connection

A parallel section of imaginary quaternions has constant norm, so it is a multiple of a gauge
transformation which keeps the connection.  If such gauge transformations over an open set extend to
the whole manifold, then so do the parallel sections.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_parallel_eq`: the extension.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Parallel imaginary sections over a connected open set extend** to the manifold if the gauge
transformations which keep the connection do. -/
theorem QuaternionBundle.exists_parallel_eq {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
    {B : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hB : F.IsConnection B) {O : Set M} (hO : IsOpen O)
    (hOc : IsPreconnected O) (h : ∀ w : M → ℍ[ℝ], (∀ x ∈ O, F.IsSmoothAt w x ∧ ‖w x‖ = 1 ∧
      F.gaugeTransform w B x = B x) → ∃ g ∈ F.gaugeGroup, F.gaugeTransform g B = B ∧ EqOn g w O)
    {ζ : M → ℍ[ℝ]} (hζ : ∀ x ∈ O, F.IsSmoothAt ζ x ∧ (ζ x).re = 0 ∧ F.covForm B ζ x = 0) :
    ∃ f, F.IsSmooth f ∧ (∀ x, (f x).re = 0) ∧ F.covForm B f = 0 ∧ EqOn f ζ O := by
  set G := (F.recentre hB.1).toMetricBundle
  have h0 (f : M → ℍ[ℝ]) (x : M) (i : Fin n) : G.deriv i f x = F.covForm B f x i :=
    deriv_recentre hB.1 i f x
  have h1 (f : M → ℍ[ℝ]) (x : M) : F.defect B B f x = F.covForm B f x := PiLp.ext fun i => by
    rw [defect_apply, covForm_apply, Ring.lie_def, add_sub_assoc]
  by_cases h2 : ∃ y ∈ O, ζ y ≠ 0
  swap
  · push Not at h2
    refine ⟨0, MetricBundle.isSmooth_zero, fun _ => rfl, ?_, fun x hx => (h2 x hx).symm⟩
    simpa using covForm_smul B (MetricBundle.isSmooth_zero (F := F.toMetricBundle)) 0
  obtain ⟨y, hy, hy0⟩ := h2
  have hc : ‖ζ y‖ ≠ 0 := norm_ne_zero_iff.2 hy0
  have h2 (x : M) (hx : x ∈ O) : ‖ζ x‖ = ‖ζ y‖ :=
    G.norm_eq_of_deriv_eq_zero hO hOc (fun z hz => (hζ z hz).1.isDiffAt)
      (fun z hz i => by rw [h0, (hζ z hz).2.2]; rfl) hx hy
  obtain ⟨g, hg, hgB, hgζ⟩ := h (fun x => ‖ζ y‖⁻¹ • ζ x) fun x hx => by
    have h3 : ‖‖ζ y‖⁻¹ • ζ x‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, h2 x hx, inv_mul_cancel₀ hc]
    refine ⟨(hζ x hx).1.smul contMDiffAt_const, h3, sub_eq_zero.1 (norm_eq_zero.1 ?_)⟩
    rw [norm_gaugeTransform_sub (f := fun x => ‖ζ y‖⁻¹ • ζ x) h3, h1, norm_eq_zero]
    refine PiLp.ext fun i => ?_
    rw [← h0, G.deriv_const_smul (hζ x hx).1.isDiffAt, h0, (hζ x hx).2.2]
    exact smul_zero _
  refine ⟨fun x => ‖ζ y‖ • (g x).im, (F.isParallel_im.isSmooth hg.1).const_smul _, fun x => by simp,
    funext fun x => PiLp.ext fun i => ?_, fun x hx => ?_⟩
  · have h3 : F.covForm B g x = 0 := by
      rw [← h1, ← norm_eq_zero, ← norm_gaugeTransform_sub (hg.2 x), hgB, sub_self, norm_zero]
    have h4 := (F.recentre hB.1).isParallel_im.deriv (hg.1.isDiffAt x) i
    rw [show (F.recentre hB.1).deriv i g x = 0 by rw [h0, h3]; rfl] at h4
    have h5 := G.deriv_const_smul (i := i) (F.isParallel_im.isDiffAt (hg.1.isDiffAt x)) ‖ζ y‖
    exact (h0 _ x i).symm.trans (h5.trans ((congrArg (‖ζ y‖ • ·)
      (h4.trans (map_zero _))).trans (smul_zero _)))
  · have h3 : (ζ x).im = ζ x := by
      rw [← sub_eq_zero, ← neg_sub, Quaternion.sub_im_self, (hζ x hx).2.1]
      simp
    simp only [hgζ hx, Quaternion.im_smul, h3, smul_smul, mul_inv_cancel₀ hc, one_smul]

end FurtherProofs.InstantonKnot
