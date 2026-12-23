/-
Norms of sections over orbifolds with cylindrical ends, in charts.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Normalise
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsModel
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.ComponentNorms

/-!
# Norms over bifolds with cylindrical ends

A section over a bifold of dimension four with cylindrical ends is given by its components in the
charts.  Its norm in `L²_k` is small if and only if the norms of the components are small over
compact sets and over half cylinders.

## Main definition

* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.IsFamily`: sections which may be moved along
  the ends.

## Main result

* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.IsFamily.tendsto_iff`: the norms.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Filter MeasureTheory Manifold InstantonWeb

noncomputable section

namespace FurtherProofs.Orbifold.Official.BifoldEnds.Model

/-- The time from `b + n` to `b + n + 1`. -/
private def period (b : ℝ) (n : ℕ) : Set ℝ := Ico (b + n) (b + n + 1)

private theorem iUnion_period (b : ℝ) : ⋃ n, period b n = Ici b := by
  ext t
  rw [mem_iUnion, mem_Ici]
  constructor
  · rintro ⟨n, hn, -⟩
    linarith [n.cast_nonneg (α := ℝ)]
  · intro ht
    have h1 := Nat.floor_le (sub_nonneg.2 ht)
    have h2 := Nat.lt_floor_add_one (t - b)
    exact ⟨⌊t - b⌋₊, by linarith, by linarith⟩

private theorem pairwise_disjoint_period (b : ℝ) :
    Pairwise (Function.onFun Disjoint (period b)) := fun n n' hn => by
  have h := pairwise_disjoint_Ico_add_intCast b (Nat.cast_injective.ne hn : (n : ℤ) ≠ n')
  simpa [Function.onFun, period] using h

private theorem tendsto_zero_of_le {τ : Type*} {l : Filter τ} {f g : τ → ℝ≥0∞} {K : ℝ≥0}
    (hg : Tendsto g l (𝓝 0)) (h : ∀ t, f t ≤ K * g t) : Tendsto f l (𝓝 0) := by
  have h1 := ENNReal.Tendsto.const_mul (a := (K : ℝ≥0∞)) hg (.inr ENNReal.coe_ne_top)
  rw [mul_zero] at h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) h

/-- The points over `C` whose times, up to the sign `σ`, are in `T`. -/
private def slab (σ : ℝ) (T : Set ℝ) (C : Set (Coord 3)) : Set (Coord 4) :=
  {z | σ * z 0 ∈ T ∧ spacePart z ∈ C}

section Slab

variable {σ : ℝ} {T : Set ℝ} {C : Set (Coord 3)}

private theorem isOpen_slab (hT : IsOpen T) (hC : IsOpen C) : IsOpen (slab σ T C) :=
  ((hT.preimage (continuous_const_mul σ)).prod hC).preimage timeEquiv.symm.continuous

private theorem measurableSet_slab (hT : MeasurableSet T) (hC : MeasurableSet C) :
    MeasurableSet (slab σ T C) :=
  timeEquiv.symm.continuous.measurable ((measurable_const_mul σ hT).prod hC)

private theorem isCompact_slab (hσ : σ ≠ 0) (hT : IsCompact T) (hC : IsCompact C) :
    IsCompact (slab σ T C) :=
  timeEquiv.symm.toHomeomorph.isCompact_preimage.2
    (((Homeomorph.mulLeft₀ σ hσ).isCompact_preimage.2 hT).prod hC)

private theorem tsum_slab (hC : MeasurableSet C) (b : ℝ) (f : Coord 4 → ℝ≥0∞) :
    ∑' n, ∫⁻ z in slab σ (period b n) C, f z = ∫⁻ z in slab σ (Ici b) C, f z := by
  have h : slab σ (Ici b) C = ⋃ n, slab σ (period b n) C := by
    ext z
    simp only [slab, ← iUnion_period b, mem_ofPred_eq, mem_iUnion, exists_and_right]
  rw [h]
  exact (lintegral_iUnion (fun n => measurableSet_slab (T := period b n) measurableSet_Ico hC)
    (fun n n' hn => disjoint_left.2 fun z hz hz' => disjoint_left.1 (pairwise_disjoint_period b hn)
      hz.1 hz'.1) f).symm

end Slab

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {R : Set W}
  {A : BifoldAtlas 4 I W R} {κ : Type*} {g : BifoldMetric A} {P : BifoldBundle A}
  {N : κ → BifoldSlice} {ε ρ : κ → ℝ} [LindelofSpace W] [T2Space W] {D : BifoldEnds g P N ε ρ}
  {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)}
  {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ} (m : D.Model ho hA S δ) {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {G : Type*}
  [NormedAddCommGroup G] [NormedSpace ℝ G] {ι : Type*}

/-- The sections `s u` have the components `a i u` in the charts, and may be moved along the
ends. -/
structure IsFamily (F : MetricBundle m.frame V) (s : ι → Bifold A → V)
    (a : A.Index → ι → Coord 4 → G) : Prop where
  isSmooth (u : ι) : F.IsSmooth (s u)
  isReadAt {i : A.Index} {z : Coord 4} : z ∈ A.domain i →
    F.IsReadAt s (fun z => (A.chart i z : Bifold A)) (a i) z
  exists_translate (e : κ) {r : ℝ} (u : ι) : 0 ≤ r → ∃ u',
    (∀ i, ∀ x ∈ (N e).atlas.domain i, ∀ t, ε e * t ∈ Ioo 1 4 →
      a (D.index e i) u' (timeCons (D.time δ e t) x) =
        a (D.index e i) u (timeCons (D.time δ e (t + ε e * r)) x)) ∧
    ∀ (k : ℕ) (p : ℝ × (N e).Slice), ε e * p.1 ∈ Ioo 1 4 →
      F.orderSize k (s u') ((m.ends.endAt e).map p) =
        F.orderSize k (s u) ((m.ends.endAt e).map (p.1 + ε e * r, p.2))

variable {m} [MeasurableSpace W] [BorelSpace W]
  {F : MetricBundle m.frame V} {s : ι → Bifold A → V} {a : A.Index → ι → Coord 4 → G}

/-- The part of an end between the times `n + 2` and `n + 3`. -/
private def belt (m : D.Model ho hA S δ) (e : κ) (n : ℕ) : Set (Bifold A) :=
  (m.ends.endAt e).map.target ∩ m.ends.time ⁻¹' period 2 n

private theorem measurableSet_belt (e : κ) (n : ℕ) : MeasurableSet (belt m e n) :=
  (m.ends.endAt e).map.open_target.measurableSet.inter
    (m.ends.isEndSystem.contMDiff.continuous.measurable measurableSet_Ico)

omit [MeasurableSpace W] [BorelSpace W] in
private theorem mem_belt (hδ : 0 ≤ δ) {e : κ} {i : (N e).atlas.Index} {z : Coord 4}
    (hz : z ∈ slab (ε e) (Ioi (ρ e + δ)) ((N e).atlas.domain i)) {n : ℕ} :
    z ∈ preimage (β := Bifold A) (A.chart (D.index e i)) (belt m e n) ↔
      ε e * z 0 ∈ period (ρ e + δ + 2) n := by
  have h0 : ρ e + δ < ε e * z 0 := hz.1
  have h1 : ε e * (z 0 - ε e * (ρ e + δ)) = ε e * z 0 - (ρ e + δ) := by
    rw [mul_sub, ← mul_assoc, D.sign_mul_self, one_mul]
  let p : ℝ × (N e).Slice := (z 0 - ε e * (ρ e + δ), (N e).atlas.chart i (spacePart z))
  have hp : 0 < ε e * p.1 := (sub_pos.2 h0).trans_eq h1.symm
  have hp' := ((m.ends.endAt e).mem_source_map p).2 hp
  have h2 := (D.isPiece e).chart_timeCons i (t := z 0) (show ρ e < ε e * z 0 by linarith) hz.2
  rw [show timeCons (z 0) (spacePart z) = z from timeEquiv.apply_symm_apply z] at h2
  have h3 (x : Bifold A) (hx : x = (m.ends.endAt e).map p) :
      x ∈ belt m e n ↔ ε e * z 0 ∈ period (ρ e + δ + 2) n := by
    have h4 : ε e * p.1 ∈ period 2 n ↔ ε e * z 0 ∈ period (ρ e + δ + 2) n := by
      show ε e * (z 0 - ε e * (ρ e + δ)) ∈ _ ↔ _
      rw [h1]
      constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
    rw [hx, belt, mem_inter_iff, and_iff_right ((m.ends.endAt e).map.map_source hp'), ← h4]
    exact (congrArg (· ∈ period 2 n) (m.ends.isEndSystem.apply_map e p hp')).to_iff
  exact h3 _ (h2.trans ((m.map_eq e p hp).trans (congrArg (fun t => D.collar e (t, p.2))
    (sub_add_cancel _ _))).symm)

/-- Integrals over the parts of an end. -/
private theorem lintegral_belt {f : Bifold A → ℝ≥0∞} (hf : Measurable f) (e : κ) (n : ℕ) :
    ∫⁻ x in belt m e n, f x ∂m.frame.volume = ∫⁻ p in {p | ε e * p.1 ∈ period 2 0},
      f ((m.ends.endAt e).map (p.1 + ε e * n, p.2)) ∂(N e).frame.cylinder.volume := by
  have : SecondCountableTopology (N e).Slice :=
    OrbifoldSpace.secondCountableTopology_quotient (𝓡 3) _
  let j : OpenPartialHomeomorph (ℝ × (N e).Slice) (Bifold A) := (m.ends.endAt e).map
  set T : Set (Bifold A) := m.ends.time ⁻¹' period 2 n
  set T' : Set (ℝ × (N e).Slice) := {p | ε e * p.1 ∈ period 2 n}
  have hT : MeasurableSet T := m.ends.isEndSystem.contMDiff.continuous.measurable measurableSet_Ico
  have hT' : MeasurableSet T' := (measurable_fst.const_mul (ε e)) measurableSet_Ico
  have hj : T' ⊆ j.source := fun p hp => ((m.ends.endAt e).mem_source_map p).2 (by
    linarith [hp.1, n.cast_nonneg (α := ℝ)])
  let θ : ℝ × (N e).Slice ≃ₜ ℝ × (N e).Slice := (Homeomorph.addRight (ε e * n)).prodCongr (.refl _)
  have hθ : {p | ε e * p.1 ∈ period 2 0} = θ ⁻¹' T' := by
    ext p
    have h1 : ε e * (p.1 + ε e * n) = ε e * p.1 + n := by
      rw [mul_add, ← mul_assoc, D.sign_mul_self, one_mul]
    show _ ↔ ε e * (p.1 + ε e * n) ∈ period 2 n
    rw [h1, mem_ofPred_eq, period, period, mem_Ico, mem_Ico, add_right_comm _ (n : ℝ),
      add_le_add_iff_right, add_lt_add_iff_right, Nat.cast_zero, add_zero]
  calc _ = ∫⁻ x in j.target, T.indicator f x ∂m.frame.volume := by
        rw [belt, inter_comm, setLIntegral_indicator hT]
    _ = ∫⁻ p in j.source, T.indicator f (j p) ∂(N e).frame.cylinder.volume :=
        ((m.ends.endAt e).isIdentification.toIsIdentification.lintegral_comp
          (hf.indicator hT).aemeasurable).symm
    _ = ∫⁻ p in j.source, T'.indicator (fun p => f (j p)) p ∂(N e).frame.cylinder.volume := by
        refine setLIntegral_congr_fun j.open_source.measurableSet fun p hp => ?_
        have h1 : j p ∈ T ↔ p ∈ T' := (congrArg (· ∈ period 2 n)
          (m.ends.isEndSystem.apply_map e p hp)).to_iff
        by_cases hp' : p ∈ T'
        · rw [indicator_of_mem (h1.2 hp'), indicator_of_mem hp']
        · rw [indicator_of_notMem (mt h1.1 hp'), indicator_of_notMem hp']
    _ = ∫⁻ p in T', f (j p) ∂(N e).frame.cylinder.volume := by
        rw [setLIntegral_indicator hT', inter_eq_left.2 hj]
    _ = _ := by
        rw [hθ]
        exact (((N e).frame.measurePreserving_translate (ε e * n)).setLIntegral_comp_preimage_emb
          θ.measurableEmbedding _ _).symm

/-- **Sections may be moved along the ends.** -/
private theorem IsFamily.exists_translate_eq (h : m.IsFamily F s a) (e : κ) (k n : ℕ) (u : ι) :
    ∃ u',
    (∀ i, ∀ C ⊆ (N e).atlas.domain i, IsCompact C → ∀ l,
      ∫⁻ z in slab (ε e) (period (ρ e + δ + 2) n) C,
          ‖iteratedFDeriv ℝ l (a (D.index e i) u) z‖ₑ ^ 2 =
        ∫⁻ z in slab (ε e) (period (ρ e + δ + 2) 0) C,
          ‖iteratedFDeriv ℝ l (a (D.index e i) u') z‖ₑ ^ 2) ∧
    ∫⁻ x in belt m e n, F.orderSize k (s u) x ^ 2 ∂m.frame.volume =
      ∫⁻ x in belt m e 0, F.orderSize k (s u') x ^ 2 ∂m.frame.volume := by
  obtain ⟨u', h1, h2⟩ := h.exists_translate e u n.cast_nonneg
  refine ⟨u', fun i C hC hC' l => ?_, ?_⟩
  · set v : Coord 4 := timeCons (ε e * n) 0
    have hv (z : Coord 4) : spacePart (z + v) = spacePart z := by
      ext k
      exact add_zero (z k.succ)
    have h0 (z : Coord 4) : ε e * (z + v) 0 = ε e * z 0 + n := by
      show ε e * (z 0 + ε e * n) = _
      rw [mul_add, ← mul_assoc, D.sign_mul_self, one_mul]
    have h3 : slab (ε e) (period (ρ e + δ + 2) 0) C =
        (· + v) ⁻¹' slab (ε e) (period (ρ e + δ + 2) n) C := by
      ext z
      rw [mem_preimage, slab, slab, mem_ofPred_eq, mem_ofPred_eq, hv, h0, period, period, mem_Ico,
        mem_Ico, add_right_comm _ (n : ℝ), add_le_add_iff_right, add_lt_add_iff_right,
        Nat.cast_zero, add_zero]
    rw [← (measurePreserving_add_right volume v).setLIntegral_comp_preimage_emb
      (Homeomorph.addRight v).measurableEmbedding, ← h3]
    refine setLIntegral_congr_fun (measurableSet_slab measurableSet_Ico hC'.measurableSet)
      fun z hz => ?_
    have h4 : a (D.index e i) u' =ᶠ[𝓝 z] fun z => a (D.index e i) u (z + v) := by
      filter_upwards [(isOpen_slab (σ := ε e) (isOpen_Ioo (a := ρ e + δ + 1) (b := ρ e + δ + 4))
        ((N e).atlas.isOpen_domain i)).mem_nhds ⟨⟨by
          linarith [hz.1.1, Nat.cast_zero (R := ℝ)], by linarith [hz.1.2, Nat.cast_zero (R := ℝ)]⟩,
          hC hz.2⟩] with y hy
      have h5 := h1 i _ hy.2 (y 0 - ε e * (ρ e + δ)) (by
        rw [mul_sub, ← mul_assoc, D.sign_mul_self, one_mul]
        exact ⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩)
      rw [time, time, sub_add_cancel, sub_add_eq_add_sub, sub_add_cancel,
        show timeCons (y 0) (spacePart y) = y from timeEquiv.apply_symm_apply y] at h5
      refine h5.trans (congrArg _ ?_)
      ext k
      cases k using Fin.cases
      exacts [rfl, (add_zero _).symm]
    beta_reduce
    rw [(h4.iteratedFDeriv ℝ l).eq_of_nhds, iteratedFDeriv_comp_add_right]
  · rw [lintegral_belt ((MetricBundle.measurable_orderSize k (h.isSmooth u)).pow_const 2) e n,
      lintegral_belt ((MetricBundle.measurable_orderSize k (h.isSmooth u')).pow_const 2) e 0]
    refine setLIntegral_congr_fun (measurable_fst.const_mul (ε e) measurableSet_Ico) fun p hp => ?_
    have h3 := h2 k p ⟨by linarith [hp.1, Nat.cast_zero (R := ℝ)], by
      linarith [hp.2, Nat.cast_zero (R := ℝ)]⟩
    beta_reduce
    rw [← h3, Nat.cast_zero, mul_zero, add_zero]
    rfl

omit [LindelofSpace W] [T2Space W] [MeasurableSpace W]
  [BorelSpace W] in
private theorem slab_subset_domain (D : BifoldEnds g P N ε ρ) {e : κ} {i : (N e).atlas.Index}
    {T : Set ℝ} {C : Set (Coord 3)} (hT : T ⊆ Ioi (ρ e)) (hC : C ⊆ (N e).atlas.domain i) :
    slab (ε e) T C ⊆ A.domain (D.index e i) := fun z hz => by
  rw [(D.isPiece e).domain_eq]
  exact ⟨hT hz.1, hC hz.2⟩

/-- The norms of the components over a compact set. -/
private theorem IsFamily.exists_lintegral_le (h : m.IsFamily F s a) (k : ℕ) {i : A.Index}
    {C : Set (Coord 4)} (hC : C ⊆ A.domain i) (hC' : IsCompact C) : ∃ K : ℝ≥0, ∀ u,
      ∑ l ∈ Finset.range (k + 1), ∫⁻ z in C, ‖iteratedFDeriv ℝ l (a i u) z‖ₑ ^ 2 ≤
        K * ∫⁻ x, F.orderSize k (s u) x ^ 2 ∂m.frame.volume := by
  obtain ⟨K, h1⟩ := F.exists_lintegral_components_le (μ := volume) hC'
    (fun z hz => h.isReadAt (hC hz)) h.isSmooth k
  refine ⟨K, fun u => ?_⟩
  rw [← setLIntegral_univ]
  exact (h1 u univ .univ).trans' (Finset.sum_le_sum fun l _ => lintegral_mono_set fun z hz =>
    ⟨hz, mem_univ _⟩)

/-- **The norms of the components** over a half cylinder. -/
private theorem IsFamily.exists_lintegral_half_le (h : m.IsFamily F s a) (hδ : 0 ≤ δ) (k : ℕ)
    {e : κ} {r : ℝ} (hr : ρ e < r) {i : (N e).atlas.Index} {C : Set (Coord 3)}
    (hC : C ⊆ (N e).atlas.domain i) (hC' : IsCompact C) : ∃ K : ℝ≥0, ∀ u,
      ∑ l ∈ Finset.range (k + 1), ∫⁻ z in slab (ε e) (Ici r) C,
        ‖iteratedFDeriv ℝ l (a (D.index e i) u) z‖ₑ ^ 2 ≤
          K * ∫⁻ x, F.orderSize k (s u) x ^ 2 ∂m.frame.volume := by
  have hε : ε e ≠ 0 := left_ne_zero_of_mul_eq_one (D.sign_mul_self e)
  set b := ρ e + δ + 2
  obtain ⟨K₁, h1⟩ := h.exists_lintegral_le k (slab_subset_domain D
    (fun t ht => hr.trans_le ht.1) hC) (isCompact_slab hε (isCompact_Icc (a := r) (b := b)) hC')
  obtain ⟨K₂, h2⟩ := F.exists_lintegral_components_le (μ := volume)
    (isCompact_slab hε (isCompact_Icc (a := b) (b := b + 1)) hC') (fun z hz => h.isReadAt
      (slab_subset_domain D (fun t ht => show ρ e < t by linarith [ht.1]) hC hz)) h.isSmooth k
  refine ⟨K₁ + K₂, fun u => ?_⟩
  have h3 : slab (ε e) (Ici r) C ⊆ slab (ε e) (Icc r b) C ∪ slab (ε e) (Ici b) C := fun z hz =>
    (le_total (ε e * z 0) b).imp (fun h => ⟨⟨hz.1, h⟩, hz.2⟩) fun h => ⟨h, hz.2⟩
  have h4 (n : ℕ) : ∑ l ∈ Finset.range (k + 1), ∫⁻ z in slab (ε e) (period b n) C,
      ‖iteratedFDeriv ℝ l (a (D.index e i) u) z‖ₑ ^ 2 ≤
        K₂ * ∫⁻ x in belt m e n, F.orderSize k (s u) x ^ 2 ∂m.frame.volume := by
    obtain ⟨u', h4, h5⟩ := h.exists_translate_eq e k n u
    rw [h5, Finset.sum_congr rfl fun l _ => h4 i C hC hC' l]
    refine (Finset.sum_le_sum fun l _ => lintegral_mono_set fun z hz => ?_).trans
      (h2 u' (belt m e 0) (measurableSet_belt e 0))
    have h6 : ε e * z 0 ∈ Icc b (b + 1) := by
      simpa [period] using Ico_subset_Icc_self hz.1
    exact ⟨⟨h6, hz.2⟩, (mem_belt hδ ⟨show ρ e + δ < _ by linarith [h6.1], hC hz.2⟩).2 hz.1⟩
  calc _ ≤ ∑ l ∈ Finset.range (k + 1), ((∫⁻ z in slab (ε e) (Icc r b) C,
          ‖iteratedFDeriv ℝ l (a (D.index e i) u) z‖ₑ ^ 2) + ∑' n,
            ∫⁻ z in slab (ε e) (period b n) C, ‖iteratedFDeriv ℝ l (a (D.index e i) u) z‖ₑ ^ 2) :=
        Finset.sum_le_sum fun l _ => (lintegral_mono_set h3).trans ((lintegral_union_le _ _ _).trans
          (add_le_add le_rfl (tsum_slab hC'.measurableSet b _).ge))
    _ ≤ K₁ * ∫⁻ x, F.orderSize k (s u) x ^ 2 ∂m.frame.volume +
          K₂ * ∫⁻ x, F.orderSize k (s u) x ^ 2 ∂m.frame.volume := by
        rw [Finset.sum_add_distrib, ← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
        refine add_le_add (h1 u) ((ENNReal.tsum_le_tsum h4).trans ?_)
        rw [ENNReal.tsum_mul_left, ← lintegral_iUnion (measurableSet_belt e) fun n n' hn =>
          ((pairwise_disjoint_period 2 hn).preimage _).mono inter_subset_right inter_subset_right]
        exact mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)
    _ = _ := by rw [ENNReal.coe_add, add_mul]

/-- The norms of the sections over a compact set. -/
private theorem IsFamily.tendsto_compact (h : m.IsFamily F s a) (k : ℕ) {τ : Type*} {l : Filter τ}
    {u : τ → ι} (hu : ∀ i, ∀ C ⊆ A.domain i, IsCompact C → Tendsto (fun n =>
      ∑ j ∈ Finset.range (k + 1), ∫⁻ z in C, ‖iteratedFDeriv ℝ j (a i (u n)) z‖ₑ ^ 2) l (𝓝 0))
    {K : Set (Bifold A)} (hK : IsCompact K) :
    Tendsto (fun n => ∫⁻ x in K, F.orderSize k (s (u n)) x ^ 2 ∂m.frame.volume) l (𝓝 0) := by
  refine hK.induction_on (p := fun K => Tendsto (fun n =>
    ∫⁻ x in K, F.orderSize k (s (u n)) x ^ 2 ∂m.frame.volume) l (𝓝 0)) ?_ ?_ ?_ fun x _ => ?_
  · simpa using tendsto_const_nhds
  · exact fun K₁ K₂ hK h1 => tendsto_zero_of_le (K := 1) h1 fun n => by
      simpa using lintegral_mono_set hK
  · exact fun K₁ K₂ h1 h2 => tendsto_zero_of_le (K := 1) (by simpa using h1.add h2) fun n => by
      simpa using lintegral_union_le _ K₁ K₂
  · obtain ⟨i, z, hz, rfl⟩ := A.exists_chart x
    obtain ⟨C, hC, hzC, hCi⟩ := exists_compact_subset (A.isOpen_domain i) hz
    obtain ⟨C', hC', hC'c, K, hK⟩ := F.exists_lintegral_orderSize_le (μ := volume)
      (A.isOpen_domain i) hC hCi (fun z hz => h.isReadAt hz) h.isSmooth k
    refine ⟨(fun z => (A.chart i z : Bifold A)) '' C, mem_nhdsWithin_of_mem_nhds ?_,
      tendsto_zero_of_le (K := K) (hu i C' hC' hC'c) fun n => ?_⟩
    · exact (nhds_chart A i hz).symm ▸ image_mem_map (mem_interior_iff_mem_nhds.1 hzC)
    · refine ((hK (u n) univ .univ).trans' (lintegral_mono_set fun x hx =>
        ⟨hx, mem_univ _⟩)).trans ?_
      exact mul_le_mul' le_rfl (Finset.sum_le_sum fun l _ => lintegral_mono_set inter_subset_left)

omit [MeasurableSpace W] [BorelSpace W] in
private theorem exists_chart_eq (hδ : 0 ≤ δ) {e : κ} {i : (N e).atlas.Index} {C : Set (Coord 3)}
    (hC : C ⊆ (N e).atlas.domain i) {x : Bifold A} (hx : x ∈ belt m e 0) {y : Coord 3}
    (hy : y ∈ C) (hxy : ((m.ends.endAt e).map.symm x).2 = (N e).atlas.chart i y) :
    x ∈ image (β := Bifold A) (A.chart (D.index e i))
      (slab (ε e) (Icc (ρ e + δ + 2) (ρ e + δ + 3)) C) := by
  let p : ℝ × (N e).Slice := (m.ends.endAt e).map.symm x
  have hp' := (m.ends.endAt e).map.map_target hx.1
  have hp : 0 < ε e * p.1 := ((m.ends.endAt e).mem_source_map p).1 hp'
  have h1 : (m.ends.endAt e).map p = x := (m.ends.endAt e).map.right_inv hx.1
  have h2 : ε e * p.1 ∈ period 2 0 :=
    (congrArg (· ∈ period 2 0) (m.ends.isEndSystem.apply_map e p hp')).mp (h1.symm ▸ hx.2)
  have h3 := D.sign_mul_time δ e p.1
  refine ⟨timeCons (D.time δ e p.1) y, ⟨?_, hy⟩, ?_⟩
  · show ε e * D.time δ e p.1 ∈ _
    rw [h3]
    exact ⟨by linarith [h2.1, Nat.cast_zero (R := ℝ)], by linarith [h2.2, Nat.cast_zero (R := ℝ)]⟩
  · refine ((D.isPiece e).chart_timeCons i (show ρ e < ε e * D.time δ e p.1 by linarith)
      (hC hy)).trans ?_
    rw [← hxy]
    exact (m.map_eq e p hp).symm.trans h1

/-- The norms of the sections over an end. -/
private theorem IsFamily.tendsto_end (h : m.IsFamily F s a) (hδ : 0 ≤ δ) (k : ℕ) (e : κ) {τ : Type*}
    {l : Filter τ} {u : τ → ι} (hu : ∀ i, ∀ C ⊆ (N e).atlas.domain i, IsCompact C →
      Tendsto (fun n => ∑ j ∈ Finset.range (k + 1), ∫⁻ z in slab (ε e) (Ici (ρ e + δ + 2)) C,
        ‖iteratedFDeriv ℝ j (a (D.index e i) (u n)) z‖ₑ ^ 2) l (𝓝 0)) :
    Tendsto (fun t => ∑' n, ∫⁻ x in belt m e n, F.orderSize k (s (u t)) x ^ 2 ∂m.frame.volume) l
      (𝓝 0) := by
  have hε : ε e ≠ 0 := left_ne_zero_of_mul_eq_one (D.sign_mul_self e)
  choose u' h1 h2 using fun t n => h.exists_translate_eq e k n (u t)
  have h3 := (isCompact_univ (X := (N e).Slice)).induction_on (p := fun K => Tendsto (fun t => ∑' n,
    ∫⁻ x in belt m e 0 ∩ {x | ((m.ends.endAt e).map.symm x).2 ∈ K},
      F.orderSize k (s (u' t n)) x ^ 2 ∂m.frame.volume) l (𝓝 0)) ?_ ?_ ?_ fun y _ => ?_
  · refine tendsto_zero_of_le (K := 1) h3 fun t => ?_
    rw [ENNReal.coe_one, one_mul]
    exact ENNReal.tsum_le_tsum fun n => (h2 t n).trans_le
      (lintegral_mono_set fun x hx => ⟨hx, mem_univ _⟩)
  · refine tendsto_const_nhds.congr fun t => (ENNReal.tsum_eq_zero.2 fun n => ?_).symm
    exact nonpos_iff_eq_zero.1 ((lintegral_mono_set (t := ∅) fun x hx => hx.2).trans_eq
      (setLIntegral_empty _))
  · exact fun K₁ K₂ hK h3 => tendsto_zero_of_le (K := 1) h3 fun t => by
      rw [ENNReal.coe_one, one_mul]
      exact ENNReal.tsum_le_tsum fun n => lintegral_mono_set fun x hx => ⟨hx.1, hK hx.2⟩
  · exact fun K₁ K₂ h3 h4 => tendsto_zero_of_le (K := 1) (by simpa using h3.add h4) fun t => by
      rw [ENNReal.coe_one, one_mul, ← ENNReal.tsum_add]
      refine ENNReal.tsum_le_tsum fun n => le_trans (lintegral_mono_set ?_)
        (lintegral_union_le _ _ _)
      exact fun x hx => hx.2.imp (fun h => ⟨hx.1, h⟩) fun h => ⟨hx.1, h⟩
  · obtain ⟨i, x, hx, rfl⟩ := (N e).atlas.exists_chart y
    obtain ⟨C, hC, hxC, hCi⟩ := exists_compact_subset ((N e).atlas.isOpen_domain i) hx
    obtain ⟨C', hC', hC'c, K, hK⟩ := F.exists_lintegral_orderSize_le (μ := volume)
      (isOpen_slab (σ := ε e) (isOpen_Ioo (a := ρ e + δ + 1) (b := ρ e + δ + 4))
        ((N e).atlas.isOpen_domain i))
      (isCompact_slab hε (isCompact_Icc (a := ρ e + δ + 2) (b := ρ e + δ + 3)) hC)
      (fun z hz => ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hCi hz.2⟩)
      (fun z hz => h.isReadAt (slab_subset_domain D (fun t ht => show ρ e < t by linarith [ht.1])
        Subset.rfl hz)) h.isSmooth k
    have h4 : spacePart '' C' ⊆ (N e).atlas.domain i := image_subset_iff.2 fun z hz => (hC' hz).2
    have h5 : IsCompact (spacePart '' C') := hC'c.image timeEquiv.symm.continuous.snd
    refine ⟨(N e).atlas.chart i '' C, mem_nhdsWithin_of_mem_nhds ?_,
      tendsto_zero_of_le (K := K) (hu i _ h4 h5) fun t => ?_⟩
    · exact (nhds_chart _ i hx).symm ▸ image_mem_map (mem_interior_iff_mem_nhds.1 hxC)
    calc _ ≤ ∑' n, K * ∑ l ∈ Finset.range (k + 1),
            ∫⁻ z in slab (ε e) (period (ρ e + δ + 2) 0) (spacePart '' C'),
              ‖iteratedFDeriv ℝ l (a (D.index e i) (u' t n)) z‖ₑ ^ 2 := by
          refine ENNReal.tsum_le_tsum fun n => (lintegral_mono_set ?_).trans
            ((hK (u' t n) (belt m e 0) (measurableSet_belt e 0)).trans
              (mul_le_mul' le_rfl (Finset.sum_le_sum fun l _ => lintegral_mono_set ?_)))
          · rintro x ⟨hx, y, hy, hxy⟩
            exact ⟨exists_chart_eq hδ hCi hx hy hxy.symm, hx⟩
          · exact fun z hz => ⟨(mem_belt hδ ⟨show ρ e + δ < _ by linarith [(hC' hz.1).1.1],
              (hC' hz.1).2⟩).1 hz.2, mem_image_of_mem _ hz.1⟩
      _ = _ := by
          rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
          refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
          rw [← tsum_slab h5.measurableSet]
          exact tsum_congr fun n => (h1 t n i _ h4 h5 l).symm

variable [Finite κ]

/-- **The norms in `L²_k`** of sections over the orbifold are those of the components in the charts,
over compact sets and half cylinders. -/
theorem IsFamily.tendsto_iff (h : m.IsFamily F s a) (hδ : 0 ≤ δ) (k : ℕ) {τ : Type*} {l : Filter τ}
    {u : τ → ι} {r : κ → ℝ} (hr : ∀ e, ρ e < r e) :
    Tendsto (fun n => ∫⁻ x, F.orderSize k (s (u n)) x ^ 2 ∂m.frame.volume) l (𝓝 0) ↔
      (∀ i, ∀ C ⊆ A.domain i, IsCompact C → Tendsto (fun n => ∑ j ∈ Finset.range (k + 1),
        ∫⁻ z in C, ‖iteratedFDeriv ℝ j (a i (u n)) z‖ₑ ^ 2) l (𝓝 0)) ∧
      ∀ e i, ∀ C ⊆ (N e).atlas.domain i, IsCompact C →
        Tendsto (fun n => ∑ j ∈ Finset.range (k + 1),
          ∫⁻ z in {z | r e ≤ ε e * z 0 ∧ spacePart z ∈ C},
            ‖iteratedFDeriv ℝ j (a (D.index e i) (u n)) z‖ₑ ^ 2) l (𝓝 0) := by
  refine ⟨fun h1 => ⟨fun i C hC hC' => ?_, fun e i C hC hC' => ?_⟩, fun ⟨h1, h2⟩ => ?_⟩
  · obtain ⟨K, hK⟩ := h.exists_lintegral_le k hC hC'
    exact tendsto_zero_of_le (K := K) h1 fun n => hK (u n)
  · obtain ⟨K, hK⟩ := h.exists_lintegral_half_le hδ k (hr e) hC hC'
    exact tendsto_zero_of_le (K := K) h1 fun n => hK (u n)
  · have : Fintype κ := Fintype.ofFinite κ
    have h3 := h.tendsto_compact k h1 (m.ends.isEndSystem.isCompact_le 2)
    have h4 (e : κ) := h.tendsto_end hδ k e (u := u) (l := l) fun i C hC hC' => by
      have hε : ε e ≠ 0 := left_ne_zero_of_mul_eq_one (D.sign_mul_self e)
      have h4 := h1 _ _ (slab_subset_domain D (fun t ht => show ρ e < t by linarith [ht.1]) hC)
        (isCompact_slab hε (isCompact_Icc (a := ρ e + δ + 2) (b := r e)) hC')
      refine tendsto_zero_of_le (K := 1) (by simpa using h4.add (h2 e i C hC hC')) fun n => ?_
      rw [ENNReal.coe_one, one_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun l _ => (lintegral_mono_set fun z hz => ?_).trans
        (lintegral_union_le _ _ _)
      exact (le_total (ε e * z 0) (r e)).imp (fun h => ⟨⟨hz.1, h⟩, hz.2⟩) fun h => ⟨h, hz.2⟩
    have h5 := tendsto_finsetSum Finset.univ fun e _ => h4 e
    refine tendsto_zero_of_le (K := 1) (by simpa using h3.add h5) fun n => ?_
    rw [ENNReal.coe_one, one_mul, ← setLIntegral_univ]
    refine (lintegral_mono_set (t := {x | m.ends.time x ≤ 2} ∪ ⋃ e, ⋃ n, belt m e n)
      fun x _ => ?_).trans ((lintegral_union_le _ _ _).trans (add_le_add le_rfl
        ((lintegral_iUnion_le _ _).trans ((ENNReal.tsum_le_tsum fun e =>
          lintegral_iUnion_le _ _).trans_eq (tsum_fintype _)))))
    refine (le_total (m.ends.time x) 2).imp id fun hx => ?_
    obtain ⟨e, he⟩ := mem_iUnion.1 (m.ends.isEndSystem.iUnion_target.symm ▸ two_pos.trans_le hx :
      x ∈ ⋃ e, (m.ends.endAt e).map.target)
    obtain ⟨n, hn⟩ := mem_iUnion.1 ((iUnion_period 2).symm ▸ hx : m.ends.time x ∈ ⋃ n, period 2 n)
    exact mem_iUnion₂.2 ⟨e, n, he, hn⟩

end FurtherProofs.Orbifold.Official.BifoldEnds.Model
