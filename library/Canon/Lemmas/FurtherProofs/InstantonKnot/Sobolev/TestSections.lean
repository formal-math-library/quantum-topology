/-
Sections are determined by their inner products with smooth sections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Jets
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Smooth sections as test functions

A locally integrable section which is orthogonal to all smooth sections with compact support in an
open set vanishes almost everywhere there.  So the sections of class `L²_1` are dense in the square
integrable ones.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.ae_eq_zero_of_integral_inner`: the criterion.
* `FurtherProofs.InstantonKnot.MetricBundle.denseRange_jetValue`: density.
-/

open scoped Manifold ContDiff ENNReal RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {f : M → V} {θ : M → ℝ} {U : Set M}

/-- The section which is constant in a gauge, cut off in its domain. -/
theorem isSmooth_smul_turn_symm (hθ : ContMDiff I 𝓘(ℝ) ∞ θ) {k : T.Index}
    (hk : tsupport θ ⊆ T.source k) (p : V) : F.IsSmooth fun x => θ x • (F.turn k x).symm p :=
  isSmooth_of_forall fun x => by
    by_cases hx : x ∈ T.source k
    · refine ⟨k, hx, (hθ.smul contMDiff_const).contMDiffAt.congr_of_eventuallyEq
        (f := fun y => θ y • p) (Eventually.of_forall fun y => ?_)⟩
      rw [read, map_smul, LinearIsometryEquiv.apply_symm_apply]
    · refine ⟨_, T.mem_source_index x, (contMDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_⟩
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hk h)] with y hy
      rw [read, hy, Pi.zero_apply, zero_smul, map_zero]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [SigmaCompactSpace M] [T2Space M]

/-- **Smooth sections suffice as test functions.** -/
theorem ae_eq_zero_of_integral_inner (hU : IsOpen U) (hf : LocallyIntegrableOn f U T.volume)
    (h : ∀ b : M → V, F.IsSmooth b → HasCompactSupport b → tsupport b ⊆ U →
      ∫ x, ⟪f x, b x⟫ ∂T.volume = 0) : ∀ᵐ x ∂T.volume, x ∈ U → f x = 0 := by
  have := T.countable_index
  have key (k : T.Index) (p : V) :
      ∀ᵐ x ∂T.volume, x ∈ U ∩ T.source k → ⟪F.turn k x (f x), p⟫ = 0 := by
    refine (hU.inter (T.isOpen_source k)).ae_eq_zero_of_integral_contMDiff_smul_eq_zero I
      (fun x hx => ?_) fun θ hθ hc hθU => ?_
    · obtain ⟨s, hs, hfs⟩ := hf x hx.1
      refine ⟨s, nhdsWithin_mono _ inter_subset_left hs, (hfs.norm.mul_const ‖p‖).mono' ?_
        (ae_of_all _ fun y => ?_)⟩
      · obtain ⟨g, hg, hfg⟩ := hfs.aestronglyMeasurable
        exact ⟨fun y => ⟪F.turn k y (g y), p⟫,
          (F.stronglyMeasurable_turn k hg).inner stronglyMeasurable_const,
          hfg.mono fun y hy => congrArg (fun q => ⟪F.turn k y q, p⟫) hy⟩
      · exact (norm_inner_le_norm _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map])
    · refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans
        (h _ (isSmooth_smul_turn_symm hθ (hθU.trans inter_subset_right) p) hc.smul_right
          ((tsupport_smul_subset_left θ _).trans (hθU.trans inter_subset_left)))
      rw [smul_eq_mul, real_inner_smul_right, ← (F.turn k x).inner_map_map (f x),
        LinearIsometryEquiv.apply_symm_apply]
  filter_upwards [ae_all_iff.2 fun k => ae_all_iff.2 fun j => key k (stdOrthonormalBasis ℝ V j)]
    with x hx hxU
  have hk := T.mem_source_index x
  rw [← (F.turn (T.index x) x).map_eq_zero_iff, ← (stdOrthonormalBasis ℝ V).sum_repr' (F.turn _ x _)]
  exact Finset.sum_eq_zero fun j _ => by rw [real_inner_comm, hx _ j ⟨hxU, hk⟩, zero_smul]

/-- **The sections of class `L²_1` are dense** in the square integrable sections. -/
theorem denseRange_jetValue [BoundarylessManifold I M] (F : MetricBundle T V) :
    DenseRange F.jetValue := by
  have h1 : F.jetValue.rangeᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun f hf => Lp.ext ?_
    have h2 := ae_eq_zero_of_integral_inner (F := F) isOpen_univ
      (((Lp.memLp f).locallyIntegrable one_le_two).locallyIntegrableOn _) fun b hb hc _ => ?_
    · filter_upwards [h2, Lp.coeFn_zero V 2 T.volume] with x h3 h4
      exact (h3 (mem_univ x)).trans h4.symm
    · obtain ⟨J, hJ⟩ := hb.exists_isJet hc
      rw [← (Submodule.mem_orthogonal' _ f).1 hf _ ⟨J, rfl⟩, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hJ.fst_ae_eq] with x hx
      exact congrArg _ hx.symm
  exact (Submodule.dense_iff_topologicalClosure_eq_top (s := F.jetValue.toLinearMap.range)).2
    (Submodule.topologicalClosure_eq_top_iff.2 h1)

end FurtherProofs.InstantonKnot.MetricBundle
