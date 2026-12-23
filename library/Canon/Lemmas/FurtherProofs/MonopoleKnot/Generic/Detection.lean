/-
Negative spinors are detected by forms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.TestSections
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Spinc

/-!
# Forms detect spinors

At a point where the positive spinor of a monopole is not zero, every negative spinor is the product
of a form and the positive spinor.  So a negative spinor that is orthogonal to the derivatives of
the Dirac equation in the direction of all forms vanishes there.

## Main results

* `FurtherProofs.MonopoleKnot.inner_clifford`: the transpose of the Clifford multiplication with a
  spinor.
* `FurtherProofs.MonopoleKnot.SpincBundle.ae_eq_zero_of_integral_clifford`: detection by forms.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Filter Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The transpose of the Clifford multiplication with a spinor. -/
theorem inner_clifford (v : PiLp 2 fun _ : Fin 4 => ℝ) (p q : ℍ[ℝ]) :
    ⟪q, clifford v p⟫ = ⟪Quaternion.linearIsometryEquivTuple (p * star q), v⟫ := by
  rw [← Quaternion.linearIsometryEquivTuple.symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply,
    clifford_apply, toQuaternion, Quaternion.inner_def, Quaternion.inner_def]
  simp only [star_mul, star_star, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star]
  ring

theorem norm_phase (z : ℂ) (p : ℍ[ℝ]) : ‖phase z p‖ = ‖p‖ * ‖z‖ := by
  have h : ‖(z : ℍ[ℝ])‖ = ‖z‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sq, ← Quaternion.normSq_eq_norm_mul_self,
      Quaternion.normSq_def', ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  rw [phase_apply, norm_mul, h]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [SigmaCompactSpace M] [T2Space M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {φ ψ : M → ℍ[ℝ]} {U : Set M}

/-- **Forms detect spinors** where the positive spinor is not zero. -/
theorem SpincBundle.ae_eq_zero_of_integral_clifford (hφ : S.plus.IsSmooth φ) (hU : IsOpen U)
    (hψ : LocallyIntegrableOn ψ U T.volume)
    (h : ∀ b, (MetricBundle.trivial T ℝ).forms.IsSmooth b → HasCompactSupport b → tsupport b ⊆ U →
      ∫ x, ⟪ψ x, clifford (b x) (phase Complex.I (φ x))⟫ ∂T.volume = 0) :
    ∀ᵐ x ∂T.volume, x ∈ U → φ x ≠ 0 → ψ x = 0 := by
  have h1 := MetricBundle.ae_eq_zero_of_integral_inner (F := (MetricBundle.trivial T ℝ).forms)
    (f := fun x => Quaternion.linearIsometryEquivTuple (phase Complex.I (φ x) * star (ψ x))) hU
    (fun x hx => ?_) fun b hb hc hbU => ?_
  · filter_upwards [h1] with x hx hxU h0
    have h2 := (map_eq_zero_iff _ Quaternion.linearIsometryEquivTuple.injective).1 (hx hxU)
    refine star_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left fun h3 => h0 ?_)
    rw [← norm_eq_zero, ← mul_one ‖φ x‖, ← Complex.norm_I, ← norm_phase, h3, norm_zero]
  · obtain ⟨s, hs, hψs⟩ := hψ x hx
    obtain ⟨t, ht, hto, hxt⟩ := eventually_nhds_iff.1
      (hφ.continuous_norm.continuousAt.eventually_lt_const (lt_add_one ‖φ x‖))
    refine ⟨s ∩ t, inter_mem hs (mem_nhdsWithin_of_mem_nhds (hto.mem_nhds hxt)), ?_⟩
    have hψt := hψs.mono_set (inter_subset_left (t := t))
    refine (hψt.norm.const_mul (‖φ x‖ + 1)).mono' ?_ ?_
    · exact Quaternion.linearIsometryEquivTuple.continuous.comp_aestronglyMeasurable
        (((phase Complex.I).continuous_of_finiteDimensional.comp_stronglyMeasurable
          hφ.stronglyMeasurable).aestronglyMeasurable.mul
            (continuous_star.comp_aestronglyMeasurable hψt.aestronglyMeasurable))
    · have hts : ∀ᵐ y ∂T.volume.restrict (s ∩ t), y ∈ t :=
        ae_restrict_of_ae_restrict_of_subset inter_subset_right (ae_restrict_mem hto.measurableSet)
      filter_upwards [hts] with y hy
      rw [LinearIsometryEquiv.norm_map, norm_mul, norm_phase, Complex.norm_I, mul_one, norm_star]
      exact mul_le_mul_of_nonneg_right (ht y hy).le (norm_nonneg _)
  · simpa only [inner_clifford] using h b hb hc hbU

end FurtherProofs.MonopoleKnot
