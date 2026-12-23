/-
Smooth fields of linear maps on closed manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Field

/-!
# Smooth fields of linear maps on closed manifolds

A field of linear maps between the fibres of two metric bundles which carries smooth sections to
smooth sections is bounded on a closed manifold.  So it acts on the square integrable sections.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.exists_norm_field_le`: smooth fields are bounded.
* `FurtherProofs.InstantonKnot.MetricBundle.memLp_top_field`: the essential bound.
-/

open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T W} {Y : M → V →L[ℝ] W}

/-- **Smooth fields of linear maps are bounded** on closed manifolds. -/
theorem exists_norm_field_le (hY : ∀ u, F.IsSmooth u → F'.IsSmooth fun x => Y x (u x)) :
    ∃ C, ∀ x, ‖Y x‖ ≤ C := by
  have h : ∃ C, ∀ x ∈ (univ : Set M), ‖Y x‖ ≤ C := by
    refine isCompact_univ.induction_on (p := fun s => ∃ C, ∀ x ∈ s, ‖Y x‖ ≤ C)
      ⟨0, by simp⟩ (fun s s' hs ⟨C, hC⟩ => ⟨C, fun x hx => hC x (hs hx)⟩)
      (fun s s' ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨max C C', fun x hx => hx.elim
        (fun hx => (hC x hx).trans (le_max_left _ _))
        fun hx => (hC' x hx).trans (le_max_right _ _)⟩) fun x₀ _ => ?_
    set k := T.index x₀
    set b := stdOrthonormalBasis ℝ V
    choose u hu hb using fun l => F.exists_read_eventuallyEq (T.mem_source_index x₀) (b l)
    have h1 : ∀ᶠ x in 𝓝 x₀, ∀ l, ‖Y x (u l x)‖ < ‖Y x₀ (u l x₀)‖ + 1 := Filter.eventually_all.2
      fun l => (hY _ (hu l)).continuous_norm.continuousAt.eventually_lt continuousAt_const
        (lt_add_one _)
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (h1.and (Filter.eventually_all.2 hb)),
      ∑ l, (‖Y x₀ (u l x₀)‖ + 1), fun x ⟨hx, hxb⟩ => ContinuousLinearMap.opNorm_le_bound _
        (Finset.sum_nonneg fun l _ => by positivity) fun p => ?_⟩
    have h3 : p = ∑ l, ⟪b l, F.turn k x p⟫ • u l x := by
      apply (F.turn k x).injective
      have h4 (l) : F.turn k x (u l x) = b l := hxb l
      simp only [map_sum, map_smul, h4]
      simpa only [b.repr_apply_apply] using (b.sum_repr (F.turn k x p)).symm
    conv_lhs => rw [h3]
    simp only [map_sum, map_smul]
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [norm_smul, mul_comm]
    refine mul_le_mul (hx l).le ((norm_inner_le_norm _ _).trans_eq ?_) (norm_nonneg _)
      (by positivity)
    rw [b.norm_eq_one, one_mul, LinearIsometryEquiv.norm_map]
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun x => hC x (mem_univ x)⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [FiniteDimensional ℝ W]

/-- The essential bound of a smooth field of linear maps. -/
theorem memLp_top_field (hY : ∀ u, F.IsSmooth u → F'.IsSmooth fun x => Y x (u x)) :
    MemLp Y ∞ T.volume := by
  obtain ⟨C, hC⟩ := exists_norm_field_le hY
  exact memLp_top_of_bound (stronglyMeasurable_field hY).aestronglyMeasurable C (ae_of_all _ hC)

end FurtherProofs.InstantonKnot.MetricBundle
