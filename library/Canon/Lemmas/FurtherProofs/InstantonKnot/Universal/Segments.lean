/-
Short segments in a chart, and the values of connections along them.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.LoopGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Test
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Short segments

A point of a manifold has a neighbourhood whose points are joined to it by the segments in a chart.
The segments are cut off, so that they are curves for all parameters.  One-forms with values in a
bundle are evaluated on their velocities in a gauge.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.readAlong`: the value of a one-form on the
  velocity of a family of curves.
* `FurtherProofs.InstantonKnot.QuaternionBundle.referenceForm`: the reference connection in a
  gauge.

## Main results

* `FurtherProofs.InstantonKnot.exists_segments`: the segments.
* `FurtherProofs.InstantonKnot.QuaternionBundle.contDiffOn_readAlong`: the values are smooth.
* `FurtherProofs.InstantonKnot.QuaternionBundle.hasDerivAt_read`: the derivative of a section
  along the curves.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold Metric

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Short segments.**  Near a point there are curves from all points near it to the point, which
depend smoothly on the start in the chart and stay in a small compact set. -/
theorem exists_segments [I.Boundaryless] (x₀ : M) {O : Set M} (hO : O ∈ 𝓝 x₀) :
    ∃ (q : ℝ × E → M) (K S : Set M), ContMDiff 𝓘(ℝ, ℝ × E) I ∞ q ∧ IsCompact K ∧ K ⊆ O ∧
      (∀ p, q p ∈ K) ∧ IsOpen S ∧ x₀ ∈ S ∧ S ⊆ (chartAt H x₀).source ∧
        (∀ x ∈ S, q (0, extChartAt I x₀ x) = x) ∧ ∀ y, q (1, y) = x₀ := by
  set φ := extChartAt I x₀
  set y₀ := φ x₀
  have hW : φ.target ∩ φ.symm ⁻¹' O ∈ 𝓝 y₀ := Filter.inter_mem (extChartAt_target_mem_nhds x₀)
    ((continuousAt_extChartAt_symm x₀).preimage_mem_nhds (by rwa [extChartAt_to_inv]))
  obtain ⟨ε, hε, hεW⟩ := nhds_basis_closedBall.mem_iff.1 hW
  let β : ContDiffBump (0 : E) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  let g : ℝ × E → E := fun p => (1 - p.1) • (p.2 - y₀)
  have hR (v : E) : y₀ + β v • v ∈ closedBall y₀ ε := by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg β.nonneg]
    by_cases hv : ‖v‖ ≤ ε
    · exact (mul_le_of_le_one_left (norm_nonneg v) β.le_one).trans hv
    · rw [β.zero_of_le_dist (by rw [dist_zero_right]; exact (not_le.1 hv).le), zero_mul]
      exact hε.le
  have hg : ContDiff ℝ ∞ g :=
    (contDiff_const.sub contDiff_fst).smul (contDiff_snd.sub contDiff_const)
  refine ⟨fun p => φ.symm (y₀ + β (g p) • g p), φ.symm '' closedBall y₀ ε,
    φ.source ∩ φ ⁻¹' ball y₀ (ε / 2), ?_, ?_, ?_, fun p => mem_image_of_mem _ (hR _),
    (continuousOn_extChartAt x₀).isOpen_inter_preimage (isOpen_extChartAt_source x₀) isOpen_ball,
    ⟨mem_extChartAt_source x₀, mem_ball_self (half_pos hε)⟩, ?_, ?_, ?_⟩
  · exact (contMDiffOn_extChartAt_symm x₀).comp_contMDiff
      (contDiff_const.add ((β.contDiff.comp hg).smul hg)).contMDiff fun p => (hεW (hR _)).1
  · exact (isCompact_closedBall y₀ ε).image_of_continuousOn
      ((continuousOn_extChartAt_symm x₀).mono fun y hy => (hεW hy).1)
  · exact image_subset_iff.2 fun y hy => (hεW hy).2
  · exact inter_subset_left.trans (extChartAt_source I x₀).subset
  · rintro x ⟨hx, hx'⟩
    have h : β (g (0, φ x)) = 1 := β.one_of_mem_closedBall (by
      simpa [g, dist_eq_norm] using (mem_ball_iff_norm.1 hx').le)
    simp only [h, one_smul]
    simp only [g, sub_zero, one_smul, add_sub_cancel]
    exact φ.left_inv hx
  · intro y
    simp [g, y₀, φ]

namespace QuaternionBundle

variable {n : ℕ} {T : MetricFrame I M n} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The value of a one-form on the velocity of the curves `q`, in the gauge `k`. -/
def readAlong (F : QuaternionBundle T) (k : T.Index) (q : ℝ × Y → M) (p : ℝ × Y) :
    (PiLp 2 fun _ : Fin n => ℍ[ℝ]) →L[ℝ] ℍ[ℝ] :=
  ∑ i, T.coeff i (q p) (velocity I q p) •
    ((F.turn k (q p)).toContinuousLinearEquiv.toContinuousLinearMap ∘L PiLp.proj 2 _ i)

/-- The reference connection in the gauge `k`, as a one-form. -/
def referenceForm (F : QuaternionBundle T) (k : T.Index) (x : M) : PiLp 2 fun _ : Fin n => ℍ[ℝ] :=
  WithLp.toLp 2 fun i => (F.turn k x).symm (F.potential k i x)

variable {F : QuaternionBundle T} {k : T.Index} {q : ℝ × Y → M}

omit [FiniteDimensional ℝ E] in
theorem readAlong_apply (p : ℝ × Y) (a : PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    F.readAlong k q p a = ∑ i, T.coeff i (q p) (velocity I q p) • F.turn k (q p) (a i) := by
  simp [readAlong]

/-- The value in terms of the smooth frame of the gauge. -/
theorem readAlong_eq {p : ℝ × Y} (hk : q p ∈ T.source k) (a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    F.readAlong k q p (a (q p)) = ∑ i, (T.isLocalFrameOn k).coeff i (q p) (velocity I q p) •
      F.forms.read k a (q p) i := by
  rw [← F.toMetricBundle.turn_value hk, T.value_apply, readAlong_apply]
  simp only [map_sum, map_smul]

/-- **The values along curves of a family of one-forms** that is smooth in the gauge. -/
theorem contDiffOn_readAlong {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {U : Set Z}
    (hq : ContMDiff 𝓘(ℝ, ℝ × Y) I ∞ q) (hk : ∀ p, q p ∈ T.source k)
    {a : Z → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (ha : ContMDiffOn (𝓘(ℝ, Z).prod I)
      𝓘(ℝ, PiLp 2 fun _ : Fin n => ℍ[ℝ]) ∞ (fun z : Z × M => F.forms.read k (a z.1) z.2)
        (U ×ˢ T.source k)) :
    ContDiffOn ℝ ∞ (fun z : Z × (ℝ × Y) => F.readAlong k q z.2 (a z.1 (q z.2))) (U ×ˢ univ) := by
  have h1 : ContMDiff 𝓘(ℝ, Z × (ℝ × Y)) (𝓘(ℝ, Z).prod I) ∞ fun z : Z × (ℝ × Y) => (z.1, q z.2) :=
    contDiff_fst.contMDiff.prodMk (hq.comp contDiff_snd.contMDiff)
  have h2 := (ha.comp h1.contMDiffOn fun z (hz : z ∈ U ×ˢ univ) => ⟨hz.1, hk z.2⟩).contDiffOn
  refine (ContDiffOn.sum fun i (_ : i ∈ Finset.univ) => ContDiffOn.smul (fun z _ =>
    ((contDiffAt_coeff_velocity hq (hk z.2) i).comp z contDiffAt_snd).contDiffWithinAt)
      ((PiLp.proj 2 (fun _ : Fin n => ℍ[ℝ]) i : _ →L[ℝ] ℍ[ℝ]).contDiff.comp_contDiffOn h2)).congr
        fun z _ => ?_
  exact readAlong_eq (hk z.2) (a z.1)

/-- The reference connection is smooth in the gauge. -/
theorem contMDiffOn_read_referenceForm : ContMDiffOn I 𝓘(ℝ, PiLp 2 fun _ : Fin n => ℍ[ℝ]) ∞
    (F.forms.read k (F.referenceForm k)) (T.source k) := by
  refine ((PiLp.contDiff_toLp (n := ∞)).contMDiff.comp_contMDiffOn
    (contMDiffOn_pi_space.2 fun i => F.contMDiffOn_potential k i)).congr fun x _ => ?_
  ext i : 1
  refine (F.forms_turn_apply k x _ i).trans ?_
  simp [referenceForm]

omit [FiniteDimensional ℝ E] in
/-- The derivative along the curves of a section in the gauge. -/
theorem hasDerivAt_read (hq : ContMDiff 𝓘(ℝ, ℝ × Y) I ∞ q) (hk : ∀ p, q p ∈ T.source k)
    {f : M → ℍ[ℝ]} (hf : F.IsSmooth f) (y : Y) (s : ℝ) :
    HasDerivAt (fun s => F.read k f (q (s, y))) (F.readAlong k q (s, y) (F.gradient f (q (s, y))) -
      ⁅F.readAlong k q (s, y) (F.referenceForm k (q (s, y))), F.read k f (q (s, y))⁆) s := by
  have hx : q (s, y) ∈ T.source k := hk (s, y)
  have hg : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (F.read k f) (q (s, y)) :=
    ((hf k).contMDiffAt ((T.isOpen_source k).mem_nhds hx)).mdifferentiableAt (by simp)
  have h1 : HasFDerivAt (fun p => F.read k f (q p)) _ (s, y) :=
    (hg.hasMFDerivAt.comp (s, y) (hq.mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt
  refine (h1.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s y))).congr_deriv ?_
  have h2 : mvfderiv I (F.read k f) (q (s, y)) (velocity I q (s, y)) = ∑ i,
      T.coeff i (q (s, y)) (velocity I q (s, y)) •
        frameDeriv T.frame i (F.read k f) (q (s, y)) := by
    conv_lhs => rw [← T.sum_coeff_smul (q (s, y)) (velocity I q (s, y))]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  refine Eq.trans (b := mvfderiv I (F.read k f) (q (s, y)) (velocity I q (s, y))) rfl ?_
  rw [h2, readAlong_apply, readAlong_apply, eq_sub_iff_add_eq]
  simp only [referenceForm, LinearIsometryEquiv.apply_symm_apply, F.gradient_apply,
    F.turn_deriv hx (hf.isDiffAt _), F.form_apply, Ring.lie_def, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]

end QuaternionBundle

end FurtherProofs.InstantonKnot

end
