/-
Smooth approximations of sections of metric bundles with bounds of the derivatives.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.Class
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.OrderSize
import Canon.Lemmas.FurtherProofs.PropertyP.Regularity.BoundedLimit

/-!
# Sobolev classes and bounded sequences

A section of class `L²_m` is on each compact set the limit in square mean of smooth sections with
supports in one compact set, which are a Cauchy sequence in `L²_m`.  Conversely limits in square
mean of smooth sections which are bounded in `L²_m` are of class `L²_m`.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.MemLoc.exists_seq_cauchy`: the approximation.
* `FurtherProofs.InstantonKnot.MetricBundle.memLoc_of_forall_exists_seq`: limits.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (IsApproximation exists_isApproximation foldr_frameDeriv_add
  memFrameL2Sobolev_of_tendsto memLp_foldr_frameDeriv)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {k : T.Index}

namespace MetricBundle

variable [T2Space M] {m : ℕ} {f : M → V}

/-- The covariant derivatives of a function with support in the domain of a gauge are bounded by its
derivatives. -/
private theorem exists_eLpNorm_orderSize_ofPiece_le (F : MetricBundle T V) {L : Set (T.piece k)}
    (hL : IsCompact L) (m : ℕ) : ∃ C : ℝ≥0, ∀ u, ContMDiff I 𝓘(ℝ, V) ∞ u → tsupport u ⊆ L →
      eLpNorm (F.orderSize m (F.ofPiece k u)) 2 T.volume ≤
        C * ∑ l ∈ (List.finite_length_le (Fin n) m).toFinset,
          eLpNorm (l.foldr (frameDeriv (T.gaugeFrame k)) u) 2 (frameVolume (T.gaugeFrame k)) := by
  have he := T.isLocalFrameOn_gaugeFrame k
  obtain ⟨C, hC⟩ := F.exists_orderSize_le_of_read hL m
  set Λ := (List.finite_length_le (Fin n) m).toFinset
  have hΛ {l : List (Fin n)} : l ∈ Λ ↔ l.length ≤ m :=
    (List.finite_length_le (Fin n) m).mem_toFinset
  refine ⟨C, fun u hu hs => ?_⟩
  have hc : HasCompactSupport u := hL.of_isClosed_subset (isClosed_tsupport _) hs
  have h0 (x : M) (hx : x ∉ Subtype.val '' L) : F.orderSize m (F.ofPiece k u) x = 0 :=
    orderSize_eq_zero_of_notMem_tsupport m fun h =>
      hx (image_mono hs (F.tsupport_ofPiece_subset hc h))
  rw [← eLpNorm_restrict_eq_of_support_subset (s := T.source k) fun x hx => by_contra fun h =>
    hx (h0 x fun ⟨y, _, hy⟩ => h (hy ▸ y.2)), T.eLpNorm_restrict_source]
  have hr : (fun x : T.piece k => F.read k (F.ofPiece k u) x) = u := funext (F.read_ofPiece u)
  have h1 (x : T.piece k) : F.orderSize m (F.ofPiece k u) x ≤
      C * (∑ l ∈ Λ, fun x => ‖l.foldr (frameDeriv (T.gaugeFrame k)) u x‖ₑ) x := by
    by_cases hx : x ∈ L
    · refine hC _ (F.isSmooth_ofPiece hu hc) x hx _ fun l hl => ?_
      rw [hr, Finset.sum_apply]
      exact Finset.single_le_sum (f := fun l : List (Fin n) =>
        ‖l.foldr (frameDeriv (T.gaugeFrame k)) u x‖ₑ) (fun _ _ => zero_le) (hΛ.2 hl)
    · rw [h0 x fun ⟨y, hy, hxy⟩ => hx (Subtype.val_injective hxy ▸ hy)]
      exact zero_le
  refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (c := C)
    (g := ∑ l ∈ Λ, fun x => ‖l.foldr (frameDeriv (T.gaugeFrame k)) u x‖ₑ)
    (ae_of_all _ fun x => h1 x) 2).trans ?_
  refine mul_le_mul' le_rfl ((eLpNorm_sum_le (fun l _ => ?_) one_le_two).trans_eq
    (Finset.sum_congr rfl fun l _ => eLpNorm_enorm _))
  exact (contMDiff_foldr_frameDeriv he hu l).continuous.enorm.aestronglyMeasurable

/-- The smooth sections `w a` have supports in one compact set, are a Cauchy sequence in `L²_m` and
tend to `f` in square mean. -/
private structure IsSobolevApproximation (F : MetricBundle T V) (m : ℕ) (f : M → V)
    (w : ℕ → M → V) : Prop where
  aestronglyMeasurable : AEStronglyMeasurable f T.volume
  isSmooth (a : ℕ) : F.IsSmooth (w a)
  exists_isCompact : ∃ S : Set M, IsCompact S ∧ ∀ a, tsupport (w a) ⊆ S
  lt_top (a : ℕ) : eLpNorm (F.orderSize m (w a)) 2 T.volume < ⊤
  cauchy : Tendsto (fun p : ℕ × ℕ =>
    eLpNorm (F.orderSize m fun x => w p.1 x - w p.2 x) 2 T.volume) atTop (𝓝 0)
  tendsto : Tendsto (fun a => eLpNorm (w a - f) 2 T.volume) atTop (𝓝 0)

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
/-- The derivatives of an approximation are Cauchy sequences. -/
private theorem tendsto_eLpNorm_foldr_sub {ι : Type*} [Fintype ι]
    {e : ι → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ) {f : M → V}
    {b : ℕ → M → V} (hb : IsApproximation e m f b) {l : List ι} (hl : l.length ≤ m) :
    Tendsto (fun p : ℕ × ℕ => eLpNorm (l.foldr (frameDeriv e) fun x => b p.1 x - b p.2 x) 2
      (frameVolume e)) atTop (𝓝 0) := by
  obtain ⟨g, hg, hlim⟩ := hb.exists_tendsto l hl
  have h1 (a : ℕ) := (contMDiff_foldr_frameDeriv he (hb.contMDiff a) l).continuous
  have h2 := (hlim.comp tendsto_fst).add (hlim.comp tendsto_snd)
  rw [prod_atTop_atTop_eq, add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
    fun p => ?_
  have h3 := foldr_frameDeriv_add he l ((hb.contMDiff p.1).sub (hb.contMDiff p.2))
    (hb.contMDiff p.2)
  simp only [sub_add_cancel] at h3
  refine le_of_eq_of_le (congrArg (fun q => eLpNorm q 2 (frameVolume e)) (funext fun x => ?_))
    (eLpNorm_sub_le ((h1 p.1).aestronglyMeasurable.sub hg.1)
      ((h1 p.2).aestronglyMeasurable.sub hg.1) one_le_two)
  rw [sub_sub_sub_cancel_right, Pi.sub_apply]
  exact eq_sub_of_add_eq (congrFun h3 x).symm

/-- The approximation of a section which is cut off in a gauge. -/
private theorem MemLoc.exists_isSobolevApproximation (hf : F.MemLoc m f) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hc : HasCompactSupport χ) (hk : tsupport χ ⊆ T.source k) :
    ∃ w, IsSobolevApproximation F m (fun x => χ x • f x) w := by
  have := T.sigmaCompactSpace_piece k
  have he := T.isLocalFrameOn_gaugeFrame k
  have hK : IsCompact (Subtype.val ⁻¹' tsupport χ : Set (T.piece k)) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hc (by rwa [Subtype.range_coe])
  have h0 (x : T.piece k) (hx : x ∉ (Subtype.val ⁻¹' tsupport χ : Set (T.piece k))) : χ x = 0 :=
    image_eq_zero_of_notMem_tsupport hx
  have hm := hf k (fun x => χ x) (hχ.comp contMDiff_subtype_val) (HasCompactSupport.intro hK h0)
  obtain ⟨b, hb⟩ := exists_isApproximation hK hm fun x hx => by rw [h0 x hx, zero_smul]
  obtain ⟨S, hS, hbs⟩ := hb.exists_isCompact
  have h1 : F.ofPiece k (fun x : T.piece k => F.read k (fun x => χ x • f x) x) =
      fun x => χ x • f x := F.ofPiece_read (f := fun x => χ x • f x)
    ((Function.support_smul_subset_left χ f).trans ((subset_tsupport χ).trans hk))
  have h2 : (fun x : T.piece k => F.read k (fun x => χ x • f x) x) =
      fun x : T.piece k => χ x • F.read k f x := funext fun x => map_smul (F.turn k x) _ _
  obtain ⟨C, hC⟩ := F.exists_eLpNorm_orderSize_ofPiece_le hS m
  refine ⟨fun a => F.ofPiece k (b a), h1 ▸ h2 ▸ (F.memLp_ofPiece hm.memLp).1,
    fun a => F.isSmooth_ofPiece (hb.contMDiff a) (hb.hasCompactSupport a),
    ⟨_, hS.image continuous_subtype_val, fun a =>
      (F.tsupport_ofPiece_subset (hb.hasCompactSupport a)).trans (image_mono (hbs a))⟩,
    fun a => ?_, ?_, hb.tendsto.congr fun a => ?_⟩
  · refine (hC _ (hb.contMDiff a) (hbs a)).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.sum_lt_top.2 fun l _ => ?_))
    exact (memLp_foldr_frameDeriv he l (hb.contMDiff a) (hb.hasCompactSupport a)).2
  · have h3 := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) (tendsto_finsetSum
      (List.finite_length_le (Fin n) m).toFinset fun l hl => tendsto_eLpNorm_foldr_sub he hb
        ((List.finite_length_le (Fin n) m).mem_toFinset.1 hl)) (Or.inr ENNReal.coe_ne_top)
    rw [Finset.sum_const_zero, mul_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
      fun p => ?_
    have h4 := F.ofPiece_sub (k := k) (b p.1) (b p.2)
    refine le_of_eq_of_le (congrArg (fun q => eLpNorm (F.orderSize m q) 2 T.volume) h4.symm)
      (hC _ ((hb.contMDiff p.1).sub (hb.contMDiff p.2)) ?_)
    exact (tsupport_sub _ _).trans (union_subset (hbs _) (hbs _))
  · rw [← h1, ← F.ofPiece_sub, F.eLpNorm_ofPiece, h2]

/-- **Approximation** in `L²_m` of a section of class `L²_m` on a compact set. -/
theorem MemLoc.exists_seq_cauchy (hf : F.MemLoc m f) {L : Set M} (hL : IsCompact L) :
    ∃ (S : Set M) (w : ℕ → M → V), IsCompact S ∧ (∀ a, F.IsSmooth (w a)) ∧
      (∀ a, tsupport (w a) ⊆ S) ∧ (∀ a, eLpNorm (F.orderSize m (w a)) 2 T.volume < ⊤) ∧
      Tendsto (fun p : ℕ × ℕ => eLpNorm (F.orderSize m fun x => w p.1 x - w p.2 x) 2 T.volume)
        atTop (𝓝 0) ∧
      Tendsto (fun a => eLpNorm (w a - f) 2 (T.volume.restrict L)) atTop (𝓝 0) := by
  classical
  obtain ⟨θ, hθ, hθc, hθ1⟩ := exists_testCutoff T.frame hL
  obtain ⟨s, χ, hχ, hc, hk, hsum⟩ := T.exists_sum_eq hθ hθc
  have key (t : Finset T.Index) :
      ∃ w, IsSobolevApproximation F m (fun x => ∑ k ∈ t, χ k x • f x) w := by
    induction t using Finset.induction_on with
    | empty =>
      have h0 : tsupport (fun _ : M => (0 : V)) = ∅ := by simp [tsupport]
      have h1 : F.orderSize m (fun _ => 0) = fun _ => 0 := funext fun x =>
        orderSize_eq_zero_of_notMem_tsupport m (h0 ▸ notMem_empty x)
      exact ⟨fun _ _ => 0, aestronglyMeasurable_const, fun _ => isSmooth_zero,
        ⟨∅, isCompact_empty, fun _ => h0.subset⟩, fun _ => by simp [h1], by simp [h1], by simp⟩
    | insert k t hkt ih =>
      obtain ⟨w, hm, hw, ⟨S, hS, hwS⟩, hfin, hcau, hlim⟩ := ih
      obtain ⟨w', hm', hw', ⟨S', hS', hwS'⟩, hfin', hcau', hlim'⟩ :=
        hf.exists_isSobolevApproximation (hχ k) (hc k) (hk k)
      simp only [Finset.sum_insert hkt]
      have hadd {u v : M → V} (hu : F.IsSmooth u) (hv : F.IsSmooth v) :
          eLpNorm (F.orderSize m fun x => u x + v x) 2 T.volume ≤
            eLpNorm (F.orderSize m u) 2 T.volume + eLpNorm (F.orderSize m v) 2 T.volume :=
        (eLpNorm_mono_enorm fun x => orderSize_add_le m hu hv x).trans
          (eLpNorm_add_le (measurable_orderSize m hu).aestronglyMeasurable
            (measurable_orderSize m hv).aestronglyMeasurable one_le_two)
      refine ⟨fun a x => w' a x + w a x, hm'.add hm, fun a => (hw' a).add (hw a), ⟨S' ∪ S,
        hS'.union hS, fun a => (tsupport_add _ _).trans (union_subset_union (hwS' a) (hwS a))⟩,
        fun a => (hadd (hw' a) (hw a)).trans_lt (ENNReal.add_lt_top.2 ⟨hfin' a, hfin a⟩), ?_, ?_⟩
      · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa using hcau'.add hcau) (fun _ => zero_le) fun p => ?_
        simp only [add_sub_add_comm]
        exact hadd ((hw' _).sub (hw' _)) ((hw _).sub (hw _))
      · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa using hlim'.add hlim) (fun _ => zero_le) fun a => ?_
        refine le_of_eq_of_le (congrArg (fun u => eLpNorm u 2 T.volume) (funext fun x => ?_))
          (eLpNorm_add_le ((hw' a).stronglyMeasurable.aestronglyMeasurable.sub hm')
            ((hw a).stronglyMeasurable.aestronglyMeasurable.sub hm) one_le_two)
        exact add_sub_add_comm _ _ _ _
  obtain ⟨w, -, hw, ⟨S, hS, hwS⟩, hfin, hcau, hlim⟩ := key s
  refine ⟨S, w, hS, hw, hwS, hfin, hcau, tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hlim (fun _ => zero_le) fun a => ?_⟩
  refine (eLpNorm_congr_ae (ae_restrict_of_forall_mem hL.measurableSet fun x hx => ?_)).trans_le
    (eLpNorm_mono_measure _ Measure.restrict_le_self)
  simp only [Pi.sub_apply, ← Finset.sum_smul, hsum, (hθ1 x hx).1, one_smul]

/-- **Approximation** of a section of class `L²_m` on a compact set, with bounds of the
derivatives. -/
theorem MemLoc.exists_seq (hf : F.MemLoc m f) {L : Set M} (hL : IsCompact L) :
    ∃ (S : Set M) (w : ℕ → M → V) (C : ℝ≥0), IsCompact S ∧ (∀ a, F.IsSmooth (w a)) ∧
      (∀ a, tsupport (w a) ⊆ S) ∧ (∀ a, eLpNorm (F.orderSize m (w a)) 2 T.volume ≤ C) ∧
      Tendsto (fun a => eLpNorm (w a - f) 2 (T.volume.restrict L)) atTop (𝓝 0) := by
  obtain ⟨S, w, hS, hw, hwS, hfin, hcau, hlim⟩ := hf.exists_seq_cauchy hL
  obtain ⟨N, hN⟩ := eventually_atTop_prod_self.1 (hcau.eventually (ge_mem_nhds zero_lt_one))
  refine ⟨S, fun a => w (N + a), 1 + (eLpNorm (F.orderSize m (w N)) 2 T.volume).toNNReal, hS,
    fun a => hw _, fun a => hwS _, fun a => ?_, hlim.comp (tendsto_atTop_mono
      (fun a => Nat.le_add_left a N) tendsto_id)⟩
  rw [ENNReal.coe_add, ENNReal.coe_one, ENNReal.coe_toNNReal (hfin N).ne]
  have h1 := orderSize_add_le m ((hw (N + a)).sub (hw N)) (hw N)
  simp only [sub_add_cancel] at h1
  exact (eLpNorm_mono_enorm h1).trans ((eLpNorm_add_le
    (measurable_orderSize m ((hw _).sub (hw N))).aestronglyMeasurable
      (measurable_orderSize m (hw N)).aestronglyMeasurable one_le_two).trans
        (add_le_add (hN _ _ (Nat.le_add_right N a) le_rfl) le_rfl))

omit [T2Space M] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- The norm of a function on the domain of a gauge which is bounded by a function on a set. -/
private theorem eLpNorm_le_of_forall_le {K : Set M} (hK : MeasurableSet K) {u : T.piece k → V}
    {g : M → ℝ≥0∞} {C : ℝ≥0} (h : ∀ x, ‖u x‖ₑ ≤ C * K.indicator g x) :
    eLpNorm u 2 (frameVolume (T.gaugeFrame k)) ≤ C * eLpNorm g 2 (T.volume.restrict K) := by
  refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (g := fun x : T.piece k => K.indicator g x)
    (ae_of_all _ h) 2).trans (mul_le_mul' le_rfl ?_)
  rw [← T.eLpNorm_restrict_source, ← eLpNorm_indicator_eq_eLpNorm_restrict hK]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

/-- **Limits of bounded sequences**: a section which is on each compact set the limit in square mean
of smooth sections which are bounded in `L²_m` there is of class `L²_m`. -/
theorem memLoc_of_forall_exists_seq (h : ∀ K : Set M, IsCompact K → ∃ (w : ℕ → M → V) (C : ℝ≥0),
      (∀ a, F.IsSmooth (w a)) ∧
      (∀ a, eLpNorm (F.orderSize m (w a)) 2 (T.volume.restrict K) ≤ C) ∧
      ConvergesInMean 2 (T.volume.restrict K) w f) : F.MemLoc m f := by
  intro k θ hθ hθc
  have := T.sigmaCompactSpace_piece k
  have he := T.isLocalFrameOn_gaugeFrame k
  set K : Set M := Subtype.val '' tsupport θ
  have hK : IsCompact K := hθc.isCompact.image continuous_subtype_val
  have hθK {x : T.piece k} (hx : (x : M) ∉ K) : x ∉ tsupport θ := fun h => hx ⟨x, h, rfl⟩
  have hθm {x : T.piece k} (hx : (x : M) ∈ K) : x ∈ tsupport θ := by
    obtain ⟨y, hy, hxy⟩ := hx
    exact Subtype.val_injective hxy ▸ hy
  obtain ⟨w, C, hw, hC, hwm, hfm, hlim⟩ := h K hK
  obtain ⟨D, hD⟩ := F.exists_enorm_foldr_read_le hθc.isCompact m
  obtain ⟨P, hP⟩ := exists_enorm_foldr_field_le he hθc.isCompact m
    (hθ.smul (contMDiff_const (c := ContinuousLinearMap.id ℝ V)))
  obtain ⟨B, hB⟩ := hθ.continuous.bounded_above_of_compact_support hθc
  have hr (a : ℕ) : ContMDiff I 𝓘(ℝ, V) ∞ fun x : T.piece k => F.read k (w a) x := fun x =>
    contMDiffAt_subtype_iff.2 ((hw a).contMDiffAt x.2)
  have hs (a : ℕ) : tsupport (fun x => θ x • F.read k (w a) x) ⊆ tsupport θ :=
    tsupport_smul_subset_left θ _
  refine memFrameL2Sobolev_of_tendsto he m (v := fun a x => θ x • F.read k (w a) x)
    (fun a => hθ.smul (hr a)) (fun l hl => ⟨P * D * C, fun a => ?_⟩) ?_ ?_
  · rw [ENNReal.coe_mul]
    refine (eLpNorm_le_of_forall_le hK.measurableSet (g := F.orderSize m (w a)) fun x => ?_).trans
      (mul_le_mul' le_rfl (hC a))
    by_cases hx : (x : M) ∈ K
    · rw [indicator_of_mem hx, ENNReal.coe_mul, mul_assoc]
      exact hP _ (hr a) x (hθm hx) _ (hD _ (hw a) x (hθm hx)) l hl
    · rw [foldr_frameDeriv_eq_zero_of_notMem_tsupport fun h => hθK hx (hs a h), enorm_zero]
      exact zero_le
  · have h1 := F.memLp_read k ((memLp_indicator_iff_restrict hK.measurableSet).2 hfm)
    refine (hθ.continuous.aestronglyMeasurable.smul h1.1).congr (ae_of_all _ fun x => ?_)
    by_cases hx : (x : M) ∈ K
    · simp [read, indicator_of_mem hx]
    · simp [image_eq_zero_of_notMem_tsupport (hθK hx)]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun a => B.toNNReal * eLpNorm (w a - f) 2 (T.volume.restrict K)) ?_ (fun _ => zero_le)
      fun a => ?_
    · simpa using ENNReal.Tendsto.const_mul hlim (Or.inr (ENNReal.coe_ne_top (r := B.toNNReal)))
    · refine (eLpNorm_le_of_forall_le hK.measurableSet (C := B.toNNReal)
        (g := fun x => ‖(w a - f) x‖ₑ) fun x => ?_).trans_eq (by rw [eLpNorm_enorm])
      have h1 : θ x • F.read k (w a) x - θ x • F.read k f x = θ x • F.turn k x ((w a - f) x) := by
        rw [← smul_sub, Pi.sub_apply, map_sub]
        rfl
      refine (congrArg enorm h1).trans_le ?_
      rw [enorm_smul, LinearIsometryEquiv.enorm_map]
      by_cases hx : (x : M) ∈ K
      · rw [indicator_of_mem hx]
        refine mul_le_mul' ?_ le_rfl
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hB x)
      · rw [image_eq_zero_of_notMem_tsupport (hθK hx), enorm_zero, zero_mul]
        exact zero_le

end MetricBundle

end FurtherProofs.InstantonKnot
