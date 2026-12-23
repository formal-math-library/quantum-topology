/-
Smooth approximations of sections over orbifolds with bounds of the derivatives.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.Approximation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.EllipticOrder
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.Class
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.PushBound
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.SupBound

/-!
# Sobolev classes and bounded sequences

A section of class `L²_m` over an orbifold is on each compact set the limit in square mean of smooth
sections with supports in one compact set, which are bounded in `L²_m`.  Conversely limits in square
mean of smooth sections which are bounded in `L²_m` are of class `L²_m`.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.MemLoc.exists_seq_cauchy`,
  `FurtherProofs.Orbifold.MetricBundle.MemLoc.exists_seq`: the approximation.
* `FurtherProofs.Orbifold.MetricBundle.memLoc_of_forall_exists_seq`: limits.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter Module

noncomputable section

namespace FurtherProofs

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {n : ℕ}
  {T : InstantonKnot.MetricFrame I M n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : InstantonKnot.MetricBundle T V} {m : ℕ} {f : M → V}

/-- Sections of the Sobolev classes on a manifold are measurable. -/
private theorem aestronglyMeasurable_of_memLoc (hf : F.MemLoc m f) :
    AEStronglyMeasurable f T.volume := by
  have key (L : Set M) (hL : IsCompact L) : AEStronglyMeasurable f (T.volume.restrict L) := by
    obtain ⟨θ, hθ, hθc, hθ1⟩ := exists_testCutoff T.frame hL
    obtain ⟨s, χ, hχ, hc, hk, hsum⟩ := T.exists_sum_eq hθ hθc
    have h (k : T.Index) : AEStronglyMeasurable (fun x => χ k x • f x) T.volume := by
      have h0 (x : T.piece k) (hx : x ∉ (Subtype.val ⁻¹' tsupport (χ k) : Set (T.piece k))) :
          χ k x = 0 := image_eq_zero_of_notMem_tsupport hx
      have hK : IsCompact (Subtype.val ⁻¹' tsupport (χ k) : Set (T.piece k)) :=
        Topology.IsInducing.subtypeVal.isCompact_preimage' (hc k)
          (by rw [Subtype.range_coe]; exact hk k)
      have hm := hf k (fun x => χ k x) ((hχ k).comp contMDiff_subtype_val)
        (HasCompactSupport.intro hK h0)
      have h1 := F.ofPiece_read (f := fun x => χ k x • f x)
        ((Function.support_smul_subset_left (χ k) f).trans ((subset_tsupport (χ k)).trans (hk k)))
      have h2 : (fun x : T.piece k => F.read k (fun x => χ k x • f x) x) =
        fun x : T.piece k => χ k x • F.read k f x := funext fun x => map_smul (F.turn k x) _ _
      exact h1 ▸ h2 ▸ (F.memLp_ofPiece hm.memLp).1
    have h3 : AEStronglyMeasurable (∑ k ∈ s, fun x => χ k x • f x) T.volume :=
      Finset.aestronglyMeasurable_sum s fun k _ => h k
    refine h3.restrict.congr ((ae_restrict_iff' hL.measurableSet).2 (ae_of_all _ fun x hx => ?_))
    rw [Finset.sum_apply, ← Finset.sum_smul, hsum, (hθ1 x hx).1, one_smul]
  rw [← Measure.restrict_univ (μ := T.volume), ← iUnion_compactCovering M,
    aestronglyMeasurable_iUnion_iff]
  exact fun k => key _ (isCompact_compactCovering M k)

end Manifold

namespace Orbifold.MetricBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] [T2Space X] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {m : ℕ} {f : X → V}

/-- The smooth sections `w a` have supports in one compact set, are a Cauchy sequence in `L²_m` and
tend to `f` in square mean. -/
private structure IsSobolevApproximation (F : MetricBundle T V) (m : ℕ) (f : X → V)
    (w : ℕ → X → V) : Prop where
  aestronglyMeasurable : AEStronglyMeasurable f T.volume
  isSmooth (a : ℕ) : F.IsSmooth (w a)
  exists_isCompact : ∃ S : Set X, IsCompact S ∧ ∀ a, tsupport (w a) ⊆ S
  lt_top (a : ℕ) : eLpNorm (F.orderSize m (w a)) 2 T.volume < ⊤
  cauchy : Tendsto (fun p : ℕ × ℕ =>
    eLpNorm (F.orderSize m fun x => w p.1 x - w p.2 x) 2 T.volume) atTop (𝓝 0)
  tendsto : Tendsto (fun a => eLpNorm (w a - f) 2 T.volume) atTop (𝓝 0)

/-- The approximation of a section with small support. -/
private theorem MemLoc.exists_isSobolevApproximation (hf : F.MemLoc m f) {χ : X → ℝ}
    (hχ : IsSmoothFunction I χ) (hc : HasCompactSupport χ) {W : Set (Cover I X)}
    {s : Finset (Move I X)} (hW : IsUniformized W s) (hχW : tsupport χ ⊆ proj '' W) :
    ∃ w, IsSobolevApproximation F m (fun x => χ x • f x) w := by
  set ψ : Cover I X → ℝ := fun y => (s.card : ℝ)⁻¹ * W.indicator (χ ∘ proj) y
  have hψ : ContMDiff I 𝓘(ℝ) ∞ ψ :=
    contMDiff_const.mul (InstantonKnot.MetricBundle.isSmooth_trivial.1
      (IsSmooth.indicator_comp_proj (F := trivial T ℝ) (isSmooth_trivial.2 hχ) hc hW hχW))
  have hK := hW.isCompact_inter_preimage hc hχW
  set K := W ∩ proj ⁻¹' tsupport χ
  have hψK : tsupport ψ ⊆ K :=
    tsupport_mul_subset_right.trans (hW.tsupport_indicator_comp_proj_subset hc hχW)
  obtain ⟨S, v, -, hv, -, hfin, hcau, hlim⟩ :=
    InstantonKnot.MetricBundle.MemLoc.exists_seq_cauchy hf hK
  have hs (z : Cover I X → V) : tsupport (fun y => ψ y • z y) ⊆ K :=
    (tsupport_smul_subset_left ψ z).trans hψK
  have hcs (z : Cover I X → V) : HasCompactSupport fun y => ψ y • z y :=
    hK.of_isClosed_subset (isClosed_tsupport _) (hs z)
  choose w hw hwS hwW using fun a => F.exists_push hW ((hv a).smul hψ) (hcs (v a))
    ((hs (v a)).trans inter_subset_left)
  have hwχ (a : ℕ) : tsupport (w a) ⊆ tsupport χ := closure_minimal ((hwS a).trans
    (image_subset_iff.2 fun y hy => (hs (v a) (subset_tsupport _ hy)).2)) (isClosed_tsupport χ)
  -- the bound of the sums over the fibres
  obtain ⟨C, hC⟩ := InstantonKnot.MetricBundle.exists_orderSize_field_le (F := F.cover)
    (F' := F.cover) (Y := fun y => ψ y • ContinuousLinearMap.id ℝ V) (fun u hu => hu.smul hψ) hK m
  have hb {p : X → V} {z : Cover I X → V} (hp : F.IsSmooth p) (hz : F.cover.IsSmooth z)
      (hpχ : tsupport p ⊆ tsupport χ) (hpz : ∀ u ∈ W, u ∈ regular →
        p (proj u) = ∑ m ∈ s, ψ (move m u) • z (move m u)) :
      eLpNorm (F.orderSize m p) 2 T.volume ≤
        s.card * (C * eLpNorm (F.cover.orderSize m z) 2 T.cover.volume) := by
    have hz' : F.cover.IsSmooth fun y => ψ y • z y := hz.smul hψ
    refine (MetricFrame.eLpNorm_le_of_le_sum hW (measurable_orderSize m hp).aestronglyMeasurable
      (InstantonKnot.MetricBundle.measurable_orderSize m hz').aestronglyMeasurable (fun x hx =>
        orderSize_eq_zero_of_notMem_tsupport m fun h => hx (hχW (hpχ h))) (fun u hu hur =>
          hp.orderSize_le_sum hW hz' (hcs z) ((hs z).trans inter_subset_left) hpz m hu hur)
            one_le_two).trans (mul_le_mul' le_rfl ?_)
    rw [← eLpNorm_restrict_eq_of_support_subset (s := K) fun y hy => by_contra fun h => hy
      (InstantonKnot.MetricBundle.orderSize_eq_zero_of_notMem_tsupport m fun h' => h (hs z h'))]
    refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (c := C) (g := F.cover.orderSize m z)
      ((ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ fun y hy => hC z hz y hy)) 2).trans
        (mul_le_mul' le_rfl (eLpNorm_mono_measure _ Measure.restrict_le_self))
  have hfm := T.aestronglyMeasurable_iff.2 (aestronglyMeasurable_of_memLoc hf)
  refine ⟨w, hχ.continuous.aestronglyMeasurable.smul hfm, hw, ⟨_, hc, hwχ⟩, fun a => ?_, ?_, ?_⟩
  · refine (hb (hw a) (hv a) (hwχ a) fun u hu hur => (hwW a u hu hur).1).trans_lt ?_
    rw [← mul_assoc]
    exact ENNReal.mul_lt_top (by finiteness) (hfin a)
  · have h1 := ENNReal.Tendsto.const_mul (a := (s.card : ℝ≥0∞) * C) hcau (Or.inr (by finiteness))
    rw [mul_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun p => ?_
    dsimp only
    rw [mul_assoc]
    refine hb ((hw p.1).sub (hw p.2)) ((hv p.1).sub (hv p.2)) ?_ fun u hu hur => ?_
    · exact (tsupport_sub _ _).trans (union_subset (hwχ _) (hwχ _))
    · rw [(hwW p.1 u hu hur).1, (hwW p.2 u hu hur).1, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ => (smul_sub _ _ _).symm
  · obtain ⟨B, hB⟩ := hψ.continuous.bounded_above_of_compact_support
      (hK.of_isClosed_subset (isClosed_tsupport _) hψK)
    have h1 := ENNReal.Tendsto.const_mul (a := (s.card : ℝ≥0∞) * B.toNNReal) hlim
      (Or.inr (by finiteness))
    rw [mul_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun a => ?_
    have h2 (u : Cover I X) (hu : u ∈ W) :
        χ (proj u) • f (proj u) = ∑ m ∈ s, ψ (move m u) • f (proj (move m u)) := by
      obtain ⟨m, hm, -⟩ := hW.surjOn hu ⟨hu, rfl⟩
      have h3 : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hm)
      rw [Finset.sum_congr rfl fun m hm => by
        rw [proj_move m (hW.subset_source hm hu), show ψ (move m u) = (s.card : ℝ)⁻¹ * χ (proj u) by
          simp only [ψ, indicator_of_mem (hW.mapsTo hm hu), Function.comp_apply,
            proj_move m (hW.subset_source hm hu)]], Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul, mul_inv_cancel_left₀ h3]
    have h3 : AEStronglyMeasurable (fun y => ‖ψ y • (v a y - f (proj y))‖ₑ) T.cover.volume :=
      (hψ.continuous.aestronglyMeasurable.smul ((hv a).stronglyMeasurable.aestronglyMeasurable.sub
        (aestronglyMeasurable_of_memLoc hf))).enorm.aestronglyMeasurable
    have h4 : AEStronglyMeasurable (fun x => ‖w a x - χ x • f x‖ₑ) T.volume :=
      ((hw a).stronglyMeasurable.aestronglyMeasurable.sub
        (hχ.continuous.aestronglyMeasurable.smul hfm)).enorm.aestronglyMeasurable
    rw [← eLpNorm_enorm]
    refine (MetricFrame.eLpNorm_le_of_le_sum hW h4 h3 (fun x hx => ?_) (fun u hu hur => ?_)
      one_le_two).trans ?_
    · have h5 : x ∉ tsupport χ := fun h => hx (hχW h)
      rw [image_eq_zero_of_notMem_tsupport h5, image_eq_zero_of_notMem_tsupport fun h =>
        h5 (hwχ a h), zero_smul, sub_zero, enorm_zero]
    · rw [(hwW a u hu hur).1, h2 u hu, ← Finset.sum_sub_distrib]
      refine (enorm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun m _ => ?_)
      rw [smul_sub]
    · rw [mul_assoc, eLpNorm_enorm]
      refine mul_le_mul' le_rfl ?_
      rw [← eLpNorm_restrict_eq_of_support_subset (s := K) fun y hy => by_contra fun h => hy
        (by rw [image_eq_zero_of_notMem_tsupport fun h' => h (hψK h'), zero_smul])]
      refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (ae_of_all _ fun y => ?_) 2
      rw [enorm_smul]
      refine mul_le_mul' ?_ le_rfl
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hB y)

/-- **Approximation** in `L²_m` of a section of class `L²_m` on a compact set. -/
theorem MemLoc.exists_seq_cauchy (hf : F.MemLoc m f) {L : Set X} (hL : IsCompact L) :
    ∃ (S : Set X) (w : ℕ → X → V), IsCompact S ∧ (∀ a, F.IsSmooth (w a)) ∧
      (∀ a, tsupport (w a) ⊆ S) ∧ (∀ a, eLpNorm (F.orderSize m (w a)) 2 T.volume < ⊤) ∧
      Tendsto (fun p : ℕ × ℕ => eLpNorm (F.orderSize m fun x => w p.1 x - w p.2 x) 2 T.volume)
        atTop (𝓝 0) ∧
      Tendsto (fun a => eLpNorm (w a - f) 2 (T.volume.restrict L)) atTop (𝓝 0) := by
  classical
  obtain ⟨t, W, s, χ, hW, hχ, hc, hχW, -, hsum⟩ := exists_partition_isUniformized (I := I) hL
  have key (t : Finset X) :
      ∃ w, IsSobolevApproximation F m (fun x => ∑ k ∈ t, χ k x • f x) w := by
    induction t using Finset.induction_on with
    | empty =>
      have h0 : tsupport (fun _ : X => (0 : V)) = ∅ := by simp [tsupport]
      have h1 : F.orderSize m (fun _ => 0) = fun _ => 0 := funext fun x =>
        orderSize_eq_zero_of_notMem_tsupport m (h0 ▸ notMem_empty x)
      exact ⟨fun _ _ => 0, aestronglyMeasurable_const, fun _ => isSmooth_zero,
        ⟨∅, isCompact_empty, fun _ => h0.subset⟩, fun _ => by simp [h1], by simp [h1], by simp⟩
    | insert k t hkt ih =>
      obtain ⟨w, hm, hw, ⟨S, hS, hwS⟩, hfin, hcau, hlim⟩ := ih
      obtain ⟨w', hm', hw', ⟨S', hS', hwS'⟩, hfin', hcau', hlim'⟩ :=
        hf.exists_isSobolevApproximation (hχ k) (hc k) (hW k) (hχW k)
      simp only [Finset.sum_insert hkt]
      have hadd {u v : X → V} (hu : F.IsSmooth u) (hv : F.IsSmooth v) :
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
  obtain ⟨w, -, hw, ⟨S, hS, hwS⟩, hfin, hcau, hlim⟩ := key t
  refine ⟨S, w, hS, hw, hwS, hfin, hcau, tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hlim (fun _ => zero_le) fun a => ?_⟩
  refine (eLpNorm_congr_ae (ae_restrict_of_forall_mem hL.measurableSet fun x hx => ?_)).trans_le
    (eLpNorm_mono_measure _ Measure.restrict_le_self)
  simp only [Pi.sub_apply, ← Finset.sum_smul, hsum x hx, one_smul]

/-- **Approximation** of a section of class `L²_m` on a compact set, with bounds of the
derivatives. -/
theorem MemLoc.exists_seq (hf : F.MemLoc m f) {L : Set X} (hL : IsCompact L) :
    ∃ (S : Set X) (w : ℕ → X → V) (C : ℝ≥0), IsCompact S ∧ (∀ a, F.IsSmooth (w a)) ∧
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

omit [T2Space X] in
/-- **Limits of bounded sequences**: a section which is on each compact set the limit in square mean
of smooth sections which are bounded in `L²_m` there is of class `L²_m`. -/
theorem memLoc_of_forall_exists_seq (h : ∀ K : Set X, IsCompact K → ∃ (w : ℕ → X → V) (C : ℝ≥0),
      (∀ a, F.IsSmooth (w a)) ∧
      (∀ a, eLpNorm (F.orderSize m (w a)) 2 (T.volume.restrict K) ≤ C) ∧
      ConvergesInMean 2 (T.volume.restrict K) w f) : F.MemLoc m f :=
  InstantonKnot.MetricBundle.memLoc_of_forall_exists_seq fun L hL => by
    obtain ⟨D, hD1, hD⟩ := T.exists_map_restrict_le hL
    obtain ⟨w, C, hw, hC, h1⟩ := h _ (hL.image continuous_proj)
    refine ⟨fun a => w a ∘ proj, D * C, hw, fun a => ?_,
      MetricFrame.convergesInMean_comp_proj hD1 hD one_le_two h1⟩
    rw [ENNReal.coe_mul]
    exact ((hw a).eLpNorm_orderSize_comp_proj_le hD1 hD one_le_two).trans
      (mul_le_mul' le_rfl (hC a))

end Orbifold.MetricBundle

end FurtherProofs
