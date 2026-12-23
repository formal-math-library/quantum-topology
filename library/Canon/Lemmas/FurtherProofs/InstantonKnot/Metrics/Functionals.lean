/-
Square integrable sections as functionals for another metric.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Spaces

/-!
# Functionals for another metric

The inner product with a square integrable section is a functional on the sections.  If a Riemannian
metric is changed on a compact set, then the same functional is the inner product with another
section for the new volume.  So cokernels of operators can be carried to another metric.

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.Stretch.exists_integral_inner_eq`: the theorem.
-/

open scoped Manifold ContDiff ENNReal RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame.Stretch

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Functionals for another metric.**  The inner product with `p` is the inner product with some
`q` for the new volume, and `q` is zero only where `p` is zero. -/
theorem exists_integral_inner_eq (G : T.Stretch) {K : Set M} (hK : IsCompact K)
    (h : ∀ x ∉ K, G.toFun x = 1) (p : Lp V 2 T.volume) : ∃ q : Lp V 2 (T.stretch G).volume,
      (∀ᵐ x ∂T.volume, q x = 0 → p x = 0) ∧
      ∀ f : M → V, ∫ x, ⟪q x, f x⟫ ∂(T.stretch G).volume = ∫ x, ⟪p x, f x⟫ ∂T.volume := by
  obtain ⟨C, -, h2, h3⟩ := G.exists_volume_le hK h
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn G.continuous_det.continuousOn
  have hm : MemLp (fun x => (G.toFun x).det • p x) 2 (T.stretch G).volume := by
    refine ((Lp.memLp p).of_le_mul (c := max B 1) (G.continuous_det.aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable p)) (ae_of_all _ fun x => ?_)).of_measure_le_smul
        ENNReal.coe_ne_top h2
    refine (norm_smul _ _).trans_le (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    by_cases hx : x ∈ K
    · exact (hB x hx).trans (le_max_left _ _)
    · refine le_trans (le_of_eq ?_) (le_max_right _ _)
      show ‖(G.toFun x).det‖ = 1
      rw [h x hx, Matrix.det_one, norm_one]
  refine ⟨hm.toLp _, ?_, fun f => ?_⟩
  · filter_upwards [(Measure.absolutelyContinuous_of_le_smul h3).ae_le hm.coeFn_toLp] with x h5 h6
    exact (smul_eq_zero.1 (h5.symm.trans h6)).resolve_left (G.det_pos x).ne'
  · have h5 : (fun x => ⟪hm.toLp _ x, f x⟫) =ᵐ[(T.stretch G).volume]
        fun x => (G.toFun x).det * ⟪p x, f x⟫ := by
      filter_upwards [hm.coeFn_toLp] with x h5
      rw [h5, real_inner_smul_left]
    have hd : Measurable fun x => ENNReal.ofReal (G.toFun x).det⁻¹ :=
      (G.continuous_det.measurable.inv).ennreal_ofReal
    rw [integral_congr_ae h5, volume_stretch,
      integral_withDensity_eq_integral_toReal_smul hd (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have h6 := G.det_pos x
    show (ENNReal.ofReal (G.toFun x).det⁻¹).toReal • ((G.toFun x).det * ⟪p x, f x⟫) = _
    rw [ENNReal.toReal_ofReal (inv_nonneg.2 h6.le), smul_eq_mul, inv_mul_cancel_left₀ h6.ne']

end FurtherProofs.InstantonKnot.MetricFrame.Stretch
