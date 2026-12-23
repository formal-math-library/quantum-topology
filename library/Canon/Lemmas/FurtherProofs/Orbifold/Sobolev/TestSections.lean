/-
Sections over orbifolds are determined by their inner products with smooth sections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.TestSections
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Sections
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Volume
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.Jets

/-!
# Smooth sections over orbifolds as test functions

A locally integrable section which is orthogonal to all smooth sections with compact support in an
open set vanishes almost everywhere there.  So the sections of class `L²_1` are dense in the square
integrable ones.  Since the points which are not regular form a null set, this is the result for
the regular part.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.ae_eq_zero_of_integral_inner`: the criterion.
* `FurtherProofs.Orbifold.MetricBundle.denseRange_jetValue`: density.
-/

open scoped Manifold ENNReal RealInnerProductSpace
open Set Function MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open RegularPart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [T2Space X] [OrbifoldSpace I X]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Smooth sections suffice as test functions.** -/
theorem ae_eq_zero_of_integral_inner {F : MetricBundle T V} {f : X → V} {U : Set X} (hU : IsOpen U)
    (hf : LocallyIntegrableOn f U T.volume)
    (h : ∀ b : X → V, F.IsSmooth b → HasCompactSupport b → tsupport b ⊆ U →
      ∫ x, ⟪f x, b x⟫ ∂T.volume = 0) : ∀ᵐ x ∂T.volume, x ∈ U → f x = 0 := by
  have : LocallyCompactSpace (RegularPart I X) := Manifold.locallyCompact_of_finiteDimensional I
  have hv := isOpenEmbedding_val (I := I) (X := X)
  have h0 := T.measurePreserving_val
  have h1 : ∀ᵐ x ∂T.onRegular.volume, val x ∈ U → f (val x) = 0 := by
    refine InstantonKnot.MetricBundle.ae_eq_zero_of_integral_inner (F := F.onRegular)
      (f := f ∘ val) (U := val ⁻¹' U) (hU.preimage hv.continuous) (fun x hx => ?_)
      fun b hb hc hbU => ?_
    · obtain ⟨s, hs, hfs⟩ := hf (val x) hx
      exact ⟨val ⁻¹' s,
        hv.continuous.continuousWithinAt.tendsto_nhdsWithin (mapsTo_preimage _ _) hs,
        (h0.integrableOn_comp_preimage hv.measurableEmbedding).2 hfs⟩
    · have h2 : tsupport (extend val b 0) ⊆ val '' tsupport b := by
        refine closure_minimal (fun x hx => ?_) (hc.isCompact.image hv.continuous).isClosed
        by_cases h : ∃ y : RegularPart I X, y.val = x
        · obtain ⟨y, rfl⟩ := h
          rw [mem_support, hv.injective.extend_apply] at hx
          exact mem_image_of_mem _ (subset_tsupport b hx)
        · exact (hx (extend_apply' _ _ _ h)).elim
      rw [← h _ (isSmooth_extend hb hc) ((hc.isCompact.image hv.continuous).of_isClosed_subset
        (isClosed_tsupport _) h2) (h2.trans (image_subset_iff.2 hbU)),
        ← h0.integral_comp hv.measurableEmbedding]
      exact integral_congr_ae (ae_of_all _ fun x => by
        simp only [hv.injective.extend_apply, comp_apply])
  rw [← h0.map_eq]
  exact hv.measurableEmbedding.ae_map_iff.2 h1

/-- **The sections of class `L²_1` are dense** in the square integrable sections. -/
theorem denseRange_jetValue (F : MetricBundle T V) : DenseRange F.jetValue := by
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

end FurtherProofs.Orbifold.MetricBundle
