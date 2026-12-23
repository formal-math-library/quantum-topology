/-
Inner products of sections of class `L²_1`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Integral
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.ParallelMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Unique

/-!
# Inner products of sections with one derivative

Parallel isometries keep the inner products of sections of class `L²_1`.  On a closed manifold the
product with a smooth section is continuous in `L²`.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.inner_mapJets`: parallel isometries.
* `FurtherProofs.InstantonKnot.MetricBundle.IsJet.exists_abs_inner_le`: products with smooth
  sections.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {F : MetricBundle T V} {F' : MetricBundle T V'}

/-- The inner product of sections of class `L²_1`. -/
private theorem inner_jets (J J' : F.jets) : ⟪J, J'⟫ =
    ∫ x, ⟪F.jetValue J x, F.jetValue J' x⟫ ∂T.volume +
      ∫ x, ⟪F.jetGradient J x, F.jetGradient J' x⟫ ∂T.volume :=
  (WithLp.prod_inner_apply J.1 J'.1).trans (congrArg₂ (· + ·) (L2.inner_def _ _) (L2.inner_def _ _))

/-- **Parallel isometries** keep the inner products of sections of class `L²_1`. -/
theorem inner_mapJets {L : V →ₗ[ℝ] V'} (hL : IsParallel F F' L) (h : ∀ p q, ⟪L p, L q⟫ = ⟪p, q⟫)
    (J J' : F.jets) : ⟪mapJets hL J, mapJets hL J'⟫ = ⟪J, J'⟫ := by
  rw [inner_jets, inner_jets]
  refine congrArg₂ (· + ·) (integral_congr_ae ?_) (integral_congr_ae ?_)
  · filter_upwards [coeFn_jetValue_mapJets hL J, coeFn_jetValue_mapJets hL J'] with x h1 h2
    rw [h1, h2, h]
  · filter_upwards [coeFn_jetGradient_mapJets hL J, coeFn_jetGradient_mapJets hL J'] with x h1 h2
    rw [h1, h2, PiLp.inner_apply, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => h _ _

/-- Parallel isometries keep the norms of sections of class `L²_1`. -/
theorem norm_mapJets_eq {L : V →ₗ[ℝ] V'} (hL : IsParallel F F' L) (h : ∀ p q, ⟪L p, L q⟫ = ⟪p, q⟫)
    (J : F.jets) : ‖mapJets hL J‖ = ‖J‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    inner_mapJets hL h, real_inner_self_eq_norm_sq]

/-- **The inner product with a smooth section** is bounded by the norm in `L²`. -/
theorem IsJet.exists_abs_inner_le [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
    {X : F.jets} {f : M → V} (hX : F.IsJet X.1 f) : ∃ C : ℝ, ∀ (J : F.jets) (w : M → V),
      F.IsJet J.1 w → |⟪J, X⟫| ≤ C * (eLpNorm w 2 T.volume).toReal := by
  have hf := hX.isSmooth
  let d : M → V := F.divergence (F.gradient f)
  have hd : F.IsSmooth d :=
    F.isParallel_traceForm.isSmooth (isSmooth_gradient (isSmooth_gradient hf))
  have hfd : MemLp (fun x => f x - d x) 2 T.volume :=
    (hf.memLp 2 (.of_compactSpace _)).sub (hd.memLp 2 (.of_compactSpace _))
  refine ⟨(eLpNorm (fun x => f x - d x) 2 T.volume).toReal, fun J w hJ => ?_⟩
  have hw := hJ.isSmooth.memLp 2 (.of_compactSpace _)
  have h1 : ⟪J, X⟫ = ∫ x, ⟪w x, f x - d x⟫ ∂T.volume := by
    have i1 := PropertyP.integrable_inner_of_memLp hw (hf.memLp 2 (.of_compactSpace _))
    have i2 := PropertyP.integrable_inner_of_memLp hw (hd.memLp 2 (.of_compactSpace _))
    have h2 := F.integral_inner_divergence hJ.isSmooth (isSmooth_gradient hf)
      (.inl (.of_compactSpace _))
    simp_rw [inner_sub_right]
    rw [integral_sub i1 i2, h2, sub_neg_eq_add, inner_jets]
    refine congrArg₂ (· + ·) (integral_congr_ae ?_) (integral_congr_ae ?_)
    · filter_upwards [hJ.fst_ae_eq, hX.fst_ae_eq] with x h3 h4
      exact congrArg₂ _ h3 h4
    · filter_upwards [hJ.snd_ae_eq, hX.snd_ae_eq] with x h3 h4
      exact congrArg₂ _ h3 h4
  have h2 := PropertyP.integral_mul_le_eLpNorm_mul hw.norm hfd.norm
  rw [eLpNorm_norm, eLpNorm_norm] at h2
  rw [h1, mul_comm]
  exact (norm_integral_le_of_norm_le (f := fun x => ⟪w x, f x - d x⟫)
    (hw.norm.integrable_mul hfd.norm) (.of_forall fun x => abs_real_inner_le_norm _ _)).trans h2

end FurtherProofs.InstantonKnot.MetricBundle
