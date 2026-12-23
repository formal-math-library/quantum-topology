/-
Solutions on short necks with edges on two circles of the torus.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Proofs.NeckDiscFacts
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.NeckEnergy
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.OuterChains

/-!
# Strips on short necks

The strip of a disc on a short neck has edges on the circles of the diagram and on two circles of
the torus.  Off boundedly many small squares it is split into its points outside and one point of
the torus, its area bounds the Dirichlet integrals of both, and these have the ends and the
crossings that the strip prescribes.

## Main definitions

* `FurtherProofs.FloerNaturality.IsNeckStrip`: such a strip.

## Main results

* `FurtherProofs.FloerNaturality.IsNeckStrip.lintegral_le`: integrals of densities bounded by that
  of the area.
* `FurtherProofs.FloerNaturality.IsNeckStrip.tendsto_parts`: the ends of the two parts.
* `FurtherProofs.FloerNaturality.IsNeckStrip.ncard_outerPoints_le`: the crossings.
* `FurtherProofs.FloerNaturality.IsNeckStrip.isOuterStrip`: the points outside.
* `FurtherProofs.FloerNaturality.exists_split_squares`: the squares.
-/

open MeasureTheory Set Metric Filter Function FloerAnalysis FloerAnalysis.Stab HeegaardFloer
open SymmetricProductSpace FloerAnalysis.PairBlend FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : PointedDiagram} {N : NeckPlace D} {A : AnalyticData D} {J : D.target.Path D.d}
  {U : Set AngleTorus} {K : ℝ≥0} {b : ℝ} {P : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus}

/-- **A strip on a short neck**, from `x × q` to `y × r`: a solution with edges on the circles of
the diagram and the circles `δ₀` and `δ₁` of the torus, with distinct points off finitely many times
and area at most `K B`, that meets the divisor of a point of the band at most `k` times. -/
structure IsNeckStrip (M : ShortNeck N A J U K b P) (δ₀ δ₁ : Circle → AngleTorus)
    (x y : D.Generator) (q r : AngleTorus) (k B : ℕ)
    (v : ℝ × ℝ → SymmetricProductSpace M.marking.Carrier (D.d + 1)) : Prop where
  notMem_zero : ∀ s, δ₀ s ∉ (torusCoordinates.coord 0).source
  notMem_one : ∀ s, δ₁ s ∉ (torusCoordinates.coord 0).source
  isStripSolution : IsStripSolution (M.tuples D.upper δ₁) (M.tuples D.lower δ₀)
    (fun z => M.path z.1) univ v
  exists_finite : ∃ E : Set (ℝ × ℝ), E.Finite ∧
    ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z ∉ E → (points (v z)).Nodup
  lintegral_areaDensity_le : ∫⁻ z in Complex.equivRealProdCLM ⁻¹' Pinch.openStrip,
    ENNReal.ofReal (areaDensity M.metric (v ∘ Complex.equivRealProdCLM) z) ≤ K * B
  ncard_le : ∀ p ∈ M.marking.map '' neckBand M.small N.coord b 1,
    {z ∈ Pinch.openStrip | p ∈ points (v z)}.Finite ∧
      {z ∈ Pinch.openStrip | p ∈ points (v z)}.ncard ≤ k
  mem_bot : q ∈ range δ₁ ∩ range δ₀
  mem_top : r ∈ range δ₁ ∩ range δ₀
  tendsto_bot : Tendsto v GLUB.stripBot (𝓝 (M.split (x.1, M.torusPart q)))
  tendsto_top : Tendsto v GLUB.stripTop (𝓝 (M.split (y.1, M.torusPart r)))

namespace IsNeckStrip

variable {M : ShortNeck N A J U K b P} {δ₀ δ₁ : Circle → AngleTorus} {x y : D.Generator}
  {q r : AngleTorus} {k B : ℕ} {v : ℝ × ℝ → SymmetricProductSpace M.marking.Carrier (D.d + 1)}
  (h : IsNeckStrip M δ₀ δ₁ x y q r k B v)

include h

/-- **Densities bounded by that of the area.** -/
theorem lintegral_le {F : ℝ × ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hF : ∀ w : ℂ, w.re ∈ Ioo (0 : ℝ) 1 → Complex.equivRealProdCLM w ∈ O →
      (points (v (Complex.equivRealProdCLM w))).Nodup →
      F (Complex.equivRealProdCLM w) ≤
        C * areaDensity M.metric (v ∘ Complex.equivRealProdCLM) w) :
    ∫⁻ z in Pinch.openStrip ∩ O, ENNReal.ofReal (F z) ≤ ENNReal.ofReal (C * (K * B)) := by
  obtain ⟨E, hE, hnd⟩ := h.exists_finite
  have hR : MeasurableSet (Complex.equivRealProdCLM ⁻¹' (Pinch.openStrip ∩ O)) :=
    (((isOpen_Ioo.prod isOpen_univ).inter hO).preimage
      Complex.equivRealProdCLM.continuous).measurableSet
  rw [← Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding, ENNReal.ofReal_mul hC]
  refine le_trans ?_ (mul_le_mul' le_rfl ((lintegral_mono_set
    (preimage_mono (inter_subset_left (t := O)))).trans (h.lintegral_areaDensity_le.trans_eq ?_)))
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono_ae' hR ?_
    filter_upwards [(hE.countable.preimage Complex.equivRealProdCLM.injective).ae_notMem volume]
      with w hwn hw
    rw [← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal (hF w hw.1.1 hw.2
      (hnd _ ⟨Ioo_subset_Icc_self hw.1.1, mem_univ _⟩ hwn))
  · rw [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast]

/-- **The crossings** of the points outside with the divisor of a point of the disc of the neck. -/
theorem ncard_outerPoints_le {a : D.Surface} (ha : a ∈ (N.coord.coord 0).source)
    (hab : b < ‖N.coord.coord 0 a‖) (ha1 : ‖N.coord.coord 0 a‖ < 1) {T : Set (ℝ × ℝ)}
    (hT : T ⊆ Pinch.openStrip) (hTs : ∀ z ∈ T, v z ∈ M.split.target) :
    {z ∈ T | a ∈ points (M.outerPoints (v z))}.Finite ∧
      {z ∈ T | a ∈ points (M.outerPoints (v z))}.ncard ≤ k := by
  have hp : M.outer a ∈ M.marking.map '' neckBand M.small N.coord b 1 :=
    ⟨_, ⟨a, ⟨M.shrunk.mem_oldMap_source fun h => by
      linarith [h.2, M.size_le, M.shrunk.pos], ha, hab, ha1⟩, rfl⟩, rfl⟩
  have hsub : {z ∈ T | a ∈ points (M.outerPoints (v z))} ⊆
      {z ∈ Pinch.openStrip | M.outer a ∈ points (v z)} := by
    rintro z ⟨hz, hza⟩
    have h1 : points (M.split (M.split.symm (v z))) = (M.split.symm _).2 ::ₘ
        (points (M.outerPoints (v z))).map M.outer := points_gluePoint _
    rw [M.split.right_inv (hTs z hz)] at h1
    exact ⟨hT hz, h1 ▸ Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem _ hza)⟩
  obtain ⟨hfin, hle⟩ := h.ncard_le _ hp
  exact ⟨hfin.subset hsub, (ncard_le_ncard hsub hfin).trans hle⟩

/-- **The ends** of the two parts. -/
theorem tendsto_parts :
    (Tendsto (fun z => M.outerPoints (v z)) GLUB.stripBot (𝓝 x.1) ∧
      Tendsto (fun z => M.outerPoints (v z)) GLUB.stripTop (𝓝 y.1)) ∧
    Tendsto (fun z => M.torusPoint (v z)) GLUB.stripBot (𝓝 q) ∧
      Tendsto (fun z => M.torusPoint (v z)) GLUB.stripTop (𝓝 r) := by
  have hpart : ∀ (g : D.Generator), ∀ p ∈ range δ₀,
      Tendsto M.outerPoints (𝓝 (M.split (g.1, M.torusPart p))) (𝓝 g.1) ∧
        Tendsto M.torusPoint (𝓝 (M.split (g.1, M.torusPart p))) (𝓝 p) := by
    rintro g _ ⟨s, rfl⟩
    have h1 := M.mem_split_source (fun a => N.notMem_of_mem_torus N.notMem_source.1 g.2.1)
      (h.notMem_zero s)
    obtain ⟨h2, h3⟩ := M.outerPoints_split h1
      (M.newMap_source_subset (M.mem_newMap_source (h.notMem_zero s)))
    have h4 := M.split.map_source h1
    have h5 := M.split.continuousAt_symm h4
    exact ⟨(congrArg 𝓝 h2) ▸ (continuous_fst.tendsto _).comp h5, (congrArg 𝓝 h3) ▸
      ContinuousAt.comp (f := fun y => (M.split.symm y).2) (M.torusPart.continuousAt_symm
        (M.split_symm_mem h4).2.2.1) ((continuous_snd.tendsto _).comp h5)⟩
  obtain ⟨h1, h2⟩ := hpart x q h.mem_bot.2
  obtain ⟨h3, h4⟩ := hpart y r h.mem_top.2
  exact ⟨⟨h1.comp h.tendsto_bot, h3.comp h.tendsto_top⟩, h2.comp h.tendsto_bot,
    h4.comp h.tendsto_top⟩

/-- **The points outside** are an outer strip, off squares outside which the strip is split and the
path is a product of `J`. -/
theorem isOuterStrip {c : ℝ} (hc : 0 < c)
    (hpos : ∀ y (u : ℂ), c * ‖u‖ ^ 2 ≤ ((starRingEnd ℂ) u * (show ℂ from P y u)).im)
    {ι : Type*} [Finite ι] {Z : ι → ℝ × ℝ} {ε δ : ℝ} (hεδ : ε < δ)
    (H : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (∀ i, ε < dist z (Z i)) →
      v z ∈ M.split.target ∧ M.IsProductAt J z.1 (v z)) :
    IsOuterStrip (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) J A.metric Z δ (K * B) x.1
      y.1 fun z => M.outerPoints (v z) := by
  have hfar : ∀ z ∉ ⋃ i, ball (Z i) δ, ∀ i, ε < dist z (Z i) := fun z hz i =>
    hεδ.trans_le (not_lt.1 fun hlt => hz (mem_iUnion.2 ⟨i, hlt⟩))
  have hball : ∀ z ∉ ⋃ i, closedBall (Z i) δ, ∀ i, ε < dist z (Z i) := fun z hz => hfar z fun h =>
    hz (iUnion_mono (fun i => ball_subset_closedBall) h)
  have hO : IsOpen {z : ℝ × ℝ | ∀ i, ε < dist z (Z i)} := by
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_id.dist
      continuous_const)
  obtain ⟨E, hE, hnd⟩ := h.exists_finite
  refine ⟨⟨_, fun z hz => hfar z hz.2, M.isStripSolution_outerPoints h.notMem_zero h.notMem_one
    (h.isStripSolution.mono hO (subset_univ _)) (fun z hz => (H z hz.2 hz.1).1)
    fun z hz => (H z hz.2 hz.1).2⟩, hE.countable.mono fun z hz => ?_, ?_, h.tendsto_parts.1.1,
    h.tendsto_parts.1.2⟩
  · have hzS : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨Ioo_subset_Icc_self hz.1.1, mem_univ _⟩
    exact by_contra fun hzE => hz.2.2 ((nodup_split_iff _ _ _ (H z hzS (hball z hz.2.1)).1).1
      (hnd z hzS hzE))
  · rw [← one_mul ((K : ℝ) * B)]
    refine h.lintegral_le zero_le_one
      (isClosed_iUnion_of_finite fun i => isClosed_closedBall).isOpen_compl fun w hw hwO hn => ?_
    rw [one_mul, Complex.equivRealProdCLM.symm_apply_apply]
    exact (M.sq_norm_torusPoint_le hw h.isStripSolution (mem_univ _) (H _ ⟨by
      simpa using Ioo_subset_Icc_self hw, mem_univ _⟩ (hball _ hwO)).1 hn hc hpos).2.2

end IsNeckStrip

/-- **The squares** off which a strip on a short neck is split. -/
theorem exists_split_squares (d k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ {D : PointedDiagram} {N : NeckPlace D} {A : AnalyticData D}
      {J : D.target.Path D.d} {U : Set AngleTorus} {K : ℝ≥0} {b : ℝ}
      {P : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus} {M : ShortNeck N A J U K b P}
      {δ₀ δ₁ : Circle → AngleTorus} {x y : D.Generator} {q r : AngleTorus} {B : ℕ}
      {v : ℝ × ℝ → SymmetricProductSpace M.marking.Carrier (D.d + 1)},
      IsNeckStrip M δ₀ δ₁ x y q r k B v → D.d = d → b < b₀ →
      ∃ Z : Fin k → ℝ × ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (∀ i, ε < dist z (Z i)) →
        v z ∈ M.split.target := by
  obtain ⟨b₀, hb₀, H⟩ := exists_neck_squares d k hε
  refine ⟨b₀, hb₀, fun {D N A J U K b P M δ₀ δ₁ x y q r B v} h hd hb => ?_⟩
  subst hd
  have : CompactSpace M.marking.Carrier := M.diagram.isOfType.compactSpace
  obtain ⟨h0, h1, h2, h3⟩ := M.sqrt_bounds
  have hold := M.isShortNeck.toIsNeckMarking.contMDiffOn_old
  have hv := h.isStripSolution
  obtain ⟨E, hE, hnd⟩ := h.exists_finite
  obtain ⟨Z, hZ⟩ := H M.shrunk M.size_le hb M.marking.map.toHomeomorph
    (trans_mem_maximalAtlas hold.2 (by simpa using hold.1) (N.coord.coord_mem 0))
    (J := fun z => M.path z.1) (v := v)
    (hv.contMDiffOn.continuousOn.mono fun z hz => ⟨mem_univ z, hz⟩)
    ⟨isOpen_Ioo.prod isOpen_univ, hv.contMDiffOn.mono fun z hz => ⟨mem_univ z, hz.2⟩,
      fun z hz => hv.equation z ⟨mem_univ z, hz.2⟩, fun _ _ => mem_univ _, fun _ _ => mem_univ _⟩
    (hE.subset fun z hz => by_contra fun h => hz.2
      (hnd z ⟨Ioo_subset_Icc_self hz.1.1, mem_univ _⟩ h)).countable
    (fun z hz y hy v => M.isShortNeck.eq_I z.1 (Ioo_subset_Icc_self hz.1) y hy v)
    (fun t => ⟨(M.exists_of_mem_tuples N.notMem_source.2.1 h.notMem_one
        (hv.edge_zero t (mem_univ _))).1,
      (M.exists_of_mem_tuples N.notMem_source.1 h.notMem_zero (hv.edge_one t (mem_univ _))).1⟩)
    h.ncard_le
  exact ⟨Z, fun z hz hfar => hZ z hz hfar (√b / 2) (2 * √b) (by linarith) (by linarith)
    (by linarith)⟩

end FurtherProofs.FloerNaturality
