/-
Parallel frames of flat connections along maps from a vector space.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.ConstantFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Holonomy

/-!
# Parallel frames

A connection which is flat along a map from a vector space has a parallel frame there.  In such a
frame parallel sections are constant, and the changes under the periods of the map are constant.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsFrameAlong.exists_isFormAt_zero`: the frame.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsFrameAlong.exists_conj_const`: periods.
* `FurtherProofs.InstantonKnot.QuaternionBundle.symm_apply_eq_of_covForm_eq_zero`: parallel
  sections along a path.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {φ : P → M} {V : P → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **Flat connections** have a parallel frame along a map. -/
theorem IsFrameAlong.exists_isFormAt_zero [FiniteDimensional ℝ E] [BoundarylessManifold I M]
    [FiniteDimensional ℝ P] (hV : F.IsFrameAlong φ V) (hA : F.IsConnection A)
    (hφ : ContMDiff 𝓘(ℝ, P) I ∞ φ) (hflat : ∀ z i j, F.curvature A i j (φ z) = 0) :
    ∃ V', F.IsFrameAlong φ V' ∧ ∀ z, F.IsFormAt A φ V' z 0 := by
  obtain ⟨a, ha, haV, hac⟩ := hV.exists_form hA hφ
  obtain ⟨g, hg, -⟩ := PropertyP.exists_isFrameAlong (j := .id ℝ P) (σ := id) (h := fun _ => 1)
    ⟨ha.contDiffOn, fun z v _ => (haV z).re_eq_zero v⟩ isOpen_univ (fun z _ v w => by
      have h1 : F.curvatureForm A (φ z) = 0 := PiLp.ext fun i => PiLp.ext fun j => hflat z i j
      simp [hac, curvatureAlong, h1, MetricFrame.value]) (fun _ _ => rfl) contDiff_id
    (fun _ _ _ _ => mem_univ _) contDiffOn_const fun _ _ => norm_one
  have hgs : ContDiff ℝ ∞ g := contDiffOn_univ.1 hg.contDiffOn
  have hg1 (z : P) : ‖g z‖ = 1 := hg.norm_eq_one z (mem_univ z)
  obtain ⟨V', hV', h1⟩ := hV.exists_isFrameAlong_conj hgs hg1
  refine ⟨V', hV', fun z => ?_⟩
  have h2 := (haV z).conj (hgs.differentiable (by simp) z) (.of_forall fun y => ⟨hg1 y, h1 y⟩)
  convert h2 using 1
  exact (ContinuousLinearMap.ext fun v => hg.gaugeForm_eq_zero (mem_univ z) v).symm

/-- **The changes of a parallel frame** under the periods of the map are constant. -/
theorem IsFrameAlong.exists_conj_const [FiniteDimensional ℝ P] (hV : F.IsFrameAlong φ V)
    (h0 : ∀ z, F.IsFormAt A φ V z 0) (hφ : MDifferentiable 𝓘(ℝ, P) I φ) {e : P}
    (he : ∀ z, φ (z + e) = φ z) :
    ∃ r : ℍ[ℝ], ‖r‖ = 1 ∧ ∀ z u, V (z + e) u = V z (r * u * r⁻¹) := by
  obtain ⟨r, hr, hr1⟩ := hV.exists_conj_eq (hV.comp_add he)
  have hd : Differentiable ℝ r := hr.differentiable (by simp)
  have h1 (z : P) : fderiv ℝ r z = 0 := ContinuousLinearMap.ext fun v => by
    have h2 := ((h0 (z + e)).comp_add he hφ).unique ((h0 z).conj (hd z) (.of_forall hr1))
    have h3 := DFunLike.congr_fun h2 v
    rw [PropertyP.Local.gaugeForm_apply] at h3
    have h4 : r z ≠ 0 := norm_ne_zero_iff.1 (by simp [hr1])
    simpa [h4] using h3
  have h2 (z : P) : r z = r 0 := is_const_of_fderiv_eq_zero hd h1 z 0
  exact ⟨r 0, (hr1 0).1, fun z u => h2 z ▸ (hr1 z).2 u⟩

/-- **Parallel sections** are constant in a parallel frame along a path. -/
theorem symm_apply_eq_of_covForm_eq_zero (h0 : ∀ z, F.IsFormAt A φ V z 0) (hφ : Continuous φ)
    {s : Set M} (hs : IsOpen s) {f : M → ℍ[ℝ]}
    (hf : ∀ x ∈ s, F.IsDiffAt f x ∧ F.covForm A f x = 0) {l : ℝ → P} (hl : Continuous l)
    (hls : ∀ t, φ (l t) ∈ s) (t t' : ℝ) :
    (V (l t)).symm (f (φ (l t))) = (V (l t')).symm (f (φ (l t'))) := by
  have h1 {z : P} (hz : φ z ∈ s) :
      HasFDerivAt (fun y => (V y).symm (f (φ y))) (0 : P →L[ℝ] ℍ[ℝ]) z := by
    obtain ⟨D, hD, hDw⟩ := (h0 z).exists_hasFDerivAt (hf _ hz).1
    have h2 : D = 0 := ContinuousLinearMap.ext fun w => by
      simpa [covAlong, (hf _ hz).2, MetricFrame.value, Ring.lie_def] using hDw w
    exact h2 ▸ hD
  have h2 : IsLocallyConstant fun t => (V (l t)).symm (f (φ (l t))) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
    obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.1 (hs.preimage hφ) (l t) (hls t)
    filter_upwards [hl.continuousAt (Metric.ball_mem_nhds (l t) hε)] with t' ht'
    exact Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball (l t) ε).isPreconnected
      (fun z hz => (h1 (hB hz)).differentiableAt.differentiableWithinAt)
      (fun z hz => (h1 (hB hz)).fderiv) ht' (Metric.mem_ball_self hε)
  exact h2.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ t) (mem_univ t')

end FurtherProofs.InstantonKnot.QuaternionBundle
