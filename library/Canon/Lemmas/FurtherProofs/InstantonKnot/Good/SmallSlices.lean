/-
The slices of instantons of small index are compact up to gauge transformations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Official.CompactSlices
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Unchanged

/-!
# The slices of instantons of small index

Let all instantons of index at most `0` be regular.  Then the slices of the instantons of index at
most `k ≤ 7` are compact up to gauge transformations.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.isCompactUpToGauge_range`: families of connections
  in which all sequences have limits.
* `FurtherProofs.InstantonKnot.SliceTerm.IsRegular.isCompactUpToGauge`: the slices.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal ENNReal
open Set Manifold MeasureTheory Filter Module

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

/-- **Families of connections in which all sequences have limits** up to gauge transformations are
compact. -/
theorem QuaternionBundle.isCompactUpToGauge_range {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] {n : ℕ} {T : MetricFrame I N n} (F : QuaternionBundle T) {ι : Type*}
    {f : ι → N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (h : ∀ z : ℕ → ι, ∃ y, ∀ r > 0, ∃ᶠ m in atTop, ∃ u ∈ F.gaugeGroup,
      ∀ x, ‖F.gaugeTransform u (f (z m)) x - f y x‖ ≤ r) : F.IsCompactUpToGauge (range f) := by
  let d (X Y : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : ℝ≥0∞ :=
    ⨅ u : F.gaugeGroup, ⨆ x, ‖F.gaugeTransform u X x - Y x‖ₑ
  have hinv {u : N → ℍ[ℝ]} (hu : u ∈ F.gaugeGroup) (X : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
      F.gaugeTransform (fun x => (u x)⁻¹) (F.gaugeTransform u X) = X := by
    rw [← gaugeTransform_mul hu (inv_mem_gaugeGroup hu)]
    have h : (u * fun x => (u x)⁻¹) = 1 :=
      funext fun x => mul_inv_cancel₀ (ne_zero_of_mem_gaugeGroup hu x)
    rw [h, gaugeTransform_one]
  have hnorm {u : N → ℍ[ℝ]} (hu : u ∈ F.gaugeGroup) (X Y x) :
      ‖F.gaugeTransform u X x - F.gaugeTransform u Y x‖ₑ = ‖X x - Y x‖ₑ := by
    rw [← ofReal_norm, norm_gaugeTransform_sub_gaugeTransform (hu.2 x), ofReal_norm]
  have hd (X Y) : d X Y ≤ d Y X := le_iInf fun u =>
    (iInf_le _ ⟨_, inv_mem_gaugeGroup u.2⟩).trans (iSup_mono fun x => by
      rw [← congrFun (hinv u.2 Y) x, hnorm (inv_mem_gaugeGroup u.2), enorm_sub_rev])
  let _ : PseudoEMetricSpace ι :=
    { edist := fun y z => d (f y) (f z)
      edist_self := fun y => le_antisymm ((iInf_le _ 1).trans (by
        simp [gaugeTransform_one])) zero_le
      edist_comm := fun y z => le_antisymm (hd _ _) (hd _ _)
      edist_triangle := fun x y z => by
        refine (le_iInf fun u => ?_).trans_eq ENNReal.iInf_add.symm
        refine (le_iInf fun v => ?_).trans_eq ENNReal.add_iInf.symm
        refine (iInf_le _ (u * v)).trans (iSup_le fun p => ?_)
        have h1 := gaugeTransform_mul u.2 v.2 (f x)
        rw [Submonoid.coe_mul, h1, ← sub_add_sub_cancel _ (F.gaugeTransform v (f y) p)]
        refine (enorm_add_le _ _).trans (add_le_add ?_ (le_iSup (fun p =>
          ‖F.gaugeTransform v (f y) p - f z p‖ₑ) p))
        rw [hnorm v.2]
        exact le_iSup (fun p => ‖F.gaugeTransform u (f x) p - f y p‖ₑ) p }
  have hlt {y z : ι} {ρ : ℝ} (hρ : edist y z < ENNReal.ofReal ρ) :
      ∃ u ∈ F.gaugeGroup, ∀ x, ‖F.gaugeTransform u (f y) x - f z x‖ ≤ ρ := by
    obtain ⟨u, hu⟩ := iInf_lt_iff.1 hρ
    refine ⟨u, u.2, fun x => (ENNReal.ofReal_le_ofReal_iff ?_).1 ?_⟩
    · exact (ENNReal.ofReal_pos.1 (zero_le.trans_lt hρ)).le
    · rw [ofReal_norm]
      exact (le_iSup (fun x => ‖F.gaugeTransform u (f y) x - f z x‖ₑ) x).trans hu.le
  have : CompactSpace ι := by
    refine ⟨IsSeqCompact.isCompact fun z _ => ?_⟩
    obtain ⟨y, h1⟩ := h z
    refine ⟨y, mem_univ _, MapClusterPt.tendsto_subseq (mapClusterPt_iff_frequently.2
      fun s hs => ?_)⟩
    obtain ⟨ε, hε, hs⟩ := EMetric.mem_nhds_iff.1 hs
    obtain ⟨ρ, hρ, hρε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
    refine (h1 ρ (by exact_mod_cast hρ)).mono fun m ⟨u, hu, hm⟩ => hs ?_
    refine ((iInf_le _ (⟨u, hu⟩ : F.gaugeGroup)).trans (iSup_le fun x => ?_)).trans_lt hρε
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal (hm x)).trans_eq ENNReal.ofReal_coe_nnreal
  intro l hl
  by_contra! h0
  choose r hr h0 using fun y => h0 (f y) (mem_range_self y)
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover
    (fun y : ι => Metric.eball y (ENNReal.ofReal (r y)))
    fun y => Metric.eball_mem_nhds y (ENNReal.ofReal_pos.2 (hr y))
  obtain ⟨y, -, hy⟩ := (Ultrafilter.finite_biUnion_mem_iff (s := fun y => {Y | ∃ u ∈ F.gaugeGroup,
    ∀ x, ‖F.gaugeTransform u Y x - f y x‖ ≤ r y}) t.finite_toSet).1 <| mem_of_superset hl <|
      range_subset_iff.2 fun z =>
        have ⟨y, hy, h1⟩ := mem_iUnion₂.1 (ht.ge (mem_univ z))
        mem_iUnion₂.2 ⟨y, hy, hlt h1⟩
  obtain ⟨Y, h1, u, hu, h2⟩ := ((h0 y).and hy).exists
  obtain ⟨p, hp⟩ := h1 u hu
  exact hp.not_ge (h2 p)

/-- **The slices of the instantons of small index** are compact up to gauge transformations. -/
theorem SliceTerm.IsRegular.isCompactUpToGauge {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} [J.Boundaryless] {N : Type} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold J ∞ N] [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]
    [SecondCountableTopology N] [ConnectedSpace N] {T : MetricFrame J N 3} {F : QuaternionBundle T}
    {S : SliceTerm F} {C : ℝ≥0} (hE : finrank ℝ E = 3) (hS : S.IsRegular)
    (hC : F.cylinder.imaginaryForms.IsEmbedded C) {k : ℤ} (hk : k < 8)
    (h : ∀ A ∈ S.smallInstantons hC 0, S.IsRegularWith ∅ A) :
    F.IsCompactUpToGauge ((fun A => timeSlice A 0) '' S.smallInstantons hC k) := by
  obtain rfl := BorelSpace.measurable_eq (α := N)
  let _ := borel N
  rw [image_eq_range]
  refine F.isCompactUpToGauge_range fun A => ?_
  let R (j : Fin 0) : SliceTerm F := j.elim0
  have h0 (X) : (S + combination R 0).toFun X = S.toFun X :=
    add_combination_toFun 0 fun j => j.elim0
  obtain ⟨B, hB, h1⟩ := SliceDatum.exists_limit (N := ⟨N, T, F, S⟩) hS hC hE (R := R)
    (fun j => j.elim0) hk h (Ultrafilter.of_le atTop) (c := 0) tendsto_const_nhds
    (fun n => mem_smallInstantons_congr (fun t => .of_forall h0) (A n).2) 0
  exact ⟨⟨B, hB⟩, fun r hr => (h1 r hr).frequently.filter_mono (Ultrafilter.of_le atTop)⟩

end FurtherProofs.InstantonKnot
