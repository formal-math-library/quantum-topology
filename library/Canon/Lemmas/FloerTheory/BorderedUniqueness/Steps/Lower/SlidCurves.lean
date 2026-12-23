/-
The α-curves of the right piece after a band sum.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.NeckBands
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.BandSumSides
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Exchange
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.PieceMap

/-!
# The slid curves

Let a band path between glued lower circles avoid the fixed side, as the band of the circle at
its end does.  The detour map then fixes the fixed side, and read on the right piece it carries the
α-curves of `H` to α-curves of the same surface and chart: their complement is that of `H` changed
across the region of the band sum.

## Main definitions

* `FloerTheory.BorderedUniqueness.Lower.slidPieceMap`: the detour map on the piece.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.exists_slidCurves`: the slid curves.
* `FloerTheory.BorderedUniqueness.Lower.crosses_slidCurves`: they cross the β-circles.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Filter Function Metric HeegaardFloer Manifold3 FloerAnalysis BorderedFloer
open BorderedFloer.Gluing
open FloerAnalysis.Isotopy (IsBandFamily)
open FloerTheory.BorderedMoves (AlphaCurves BetaCurves)
open FloerTheory.BorderedUniqueness.Cap (IsNeckBands)
open FloerTheory.BorderedUniqueness.Glue (fixedSide)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

/-- The detour map read on the piece. -/
abbrev slidPieceMap (G : Fin (L.genus + H.genus) → ℝ × ℝ → GluedSurface L H)
    (s j : Fin (L.genus + H.genus)) (ψ : ℝ × ℝ → GluedSurface L H) (u₀ w₀ δ ε η : ℝ) :
    H.Surface → H.Surface :=
  pieceMap L H (detourMap G s j ψ u₀ w₀ δ ε η)

variable {Q B : Set (GluedSurface L H)} {G : Fin (L.genus + H.genus) → ℝ × ℝ → GluedSurface L H}
  {s j : Fin (L.genus + H.genus)} {ψ : ℝ × ℝ → GluedSurface L H} {u₀ w₀ δ ε η : ℝ}
  (hG : IsNeckBands L H Q G) (hψ : IsBandPath G B s j ψ u₀ w₀ δ)
  (hψK : Disjoint (pathRect ψ δ 1) (fixedSide L H ∪ Q))
  (hjfix : ∀ p : ℝ × ℝ, |p.2| < 1 → G j p ∉ fixedSide L H)
  (hε : 0 < ε) (hεδ : ε < δ) (hη : 0 < η) (hηδ : η < δ)

include hG in
/-- The middle circles are the glued lower circles. -/
theorem coreUnion_eq : coreUnion G = circleSet (lowerCircle L H) := by
  rw [coreUnion, ← circleSet_comp _ (lowerIndex L H)]
  exact iUnion_congr fun k => hG.core k

include hψ hψK in
/-- The foot is off the fixed side. -/
theorem foot_notMem_fixedSide {x : ℝ} (hx : |x| ≤ δ) : G s (u₀ + x, 0) ∉ fixedSide L H := by
  rw [← rect_zero hψ hx]
  exact fun h => disjoint_left.1 hψK
    (mem_image_of_mem ψ ⟨abs_le.1 hx, left_mem_Icc.2 zero_le_one⟩) (Or.inl h)

include hψ hψK hjfix hη hηδ in
/-- The detour is off the fixed side. -/
theorem detourSpace_notMem_fixedSide {p : GluedSurface L H} (hp : p ∈ detourSpace G j ψ δ η) :
    p ∉ fixedSide L H := by
  rcases hp with ⟨q, hq, rfl⟩ | ⟨w, rfl⟩
  · exact fun h => disjoint_left.1 hψK (mem_image_of_mem ψ
      ⟨Ioo_subset_Icc_self hq.1, hq.2.1.le, by linarith [hq.2.2]⟩) (Or.inl h)
  · exact hjfix _ (abs_lt.2 ⟨by linarith, by linarith [hψ.lt]⟩)

include hG hψ hψK hε hεδ in
/-- The detour map fixes the fixed side. -/
theorem eqOn_detourMap : EqOn (detourMap G s j ψ u₀ w₀ δ ε η) id (fixedSide L H) :=
  fun p hp => detourMap_of_notMem hG.bands hψ hε hεδ fun ⟨x, hx, he⟩ => by
    refine foot_notMem_fixedSide hψ hψK ((abs_lt.2 hx).trans hεδ).le ?_
    rw [show G s (u₀ + x, 0) = p from he]
    exact hp

include hG hψ hψK hjfix hε hεδ hη hηδ in
/-- The detour map keeps the complement of the fixed side. -/
theorem mapsTo_detourMap :
    MapsTo (detourMap G s j ψ u₀ w₀ δ ε η) (fixedSide L H)ᶜ (fixedSide L H)ᶜ := by
  intro p hp
  by_cases h : p ∈ (fun x => G s (u₀ + x, 0)) '' Ioo (-ε) ε
  · obtain ⟨x, hx, rfl⟩ := h
    rw [detourMap_foot hG.bands hψ ⟨by linarith [hx.1], by linarith [hx.2]⟩]
    exact detourSpace_notMem_fixedSide hψ hψK hjfix hη hηδ (detour_mem hψ hε hεδ hηδ hx)
  · rwa [detourMap_of_notMem hG.bands hψ hε hεδ h]

include hG hψ hψK hjfix hε hεδ hη hηδ in
/-- The map of the piece is injective on the α-curves. -/
theorem injOn_slidPieceMap :
    InjOn (slidPieceMap G s j ψ u₀ w₀ δ ε η) (AlphaCurves.self H).points := by
  refine injOn_pieceMap (mapsTo_detourMap hG hψ hψK hjfix hε hεδ hη hηδ) ?_
  refine (injOn_detourMap hG.bands hψ hε hεδ hη hηδ (C := coreUnion G) ?_).mono ?_
  · refine disjoint_left.2 fun p hp hp' => ?_
    obtain ⟨k, u, hu⟩ := mem_iUnion.1 hp
    exact detourSpace_notMem_core hG.bands hψ hη hηδ hp' k u hu.symm
  · rintro _ ⟨y, ⟨hy, hyc⟩, rfl⟩
    rw [coreUnion_eq hG]
    exact (mem_lowerCircle_iff hyc).2 hy

include hG hψ hψK hε hεδ in
/-- Off the closed inner foot the map of the piece is the identity near the point. -/
theorem eventually_slidPieceMap_eq {y : H.Surface}
    (hy : y ∈ closure H.endChart.source ∨
      right L H y ∉ (fun x => G s (u₀ + x, 0)) '' Icc (-ε) ε) :
    ∀ᶠ z in 𝓝 y, slidPieceMap G s j ψ u₀ w₀ δ ε η z = z := by
  set K : Set H.Surface := (right L H).symm '' ((fun x => G s (u₀ + x, 0)) '' Icc (-ε) ε)
  have hfoot : ∀ p ∈ (fun x => G s (u₀ + x, 0)) '' Icc (-ε) ε, p ∉ fixedSide L H := by
    rintro _ ⟨x, hx, rfl⟩
    exact foot_notMem_fixedSide hψ hψK ((abs_le.2 hx).trans hεδ.le)
  have hK : IsClosed K := by
    refine ((isCompact_Icc.image ((hG.bands.isBand s).contMDiff.continuous.comp
      ((continuous_const.add continuous_id).prodMk continuous_const))).image_of_continuousOn
      ((right L H).continuousOn_symm.mono fun p hp =>
        (Glue.symm_notMem_closure L H (hfoot p hp)).1)).isClosed
  have hyK : y ∉ K := by
    rintro ⟨p, hp, rfl⟩
    obtain ⟨ht, hc⟩ := Glue.symm_notMem_closure L H (hfoot p hp)
    rcases hy with h | h
    · exact hc h
    · exact h (((right L H).right_inv ht).symm ▸ hp)
  filter_upwards [hK.isOpen_compl.mem_nhds hyK] with z hz
  by_cases hzc : z ∈ closure H.endChart.source
  · exact pieceMap_of_mem hzc
  rw [slidPieceMap, pieceMap, if_neg hzc, detourMap_of_notMem hG.bands hψ hε hεδ,
    (right L H).left_inv (Glue.mem_source_of_notMem_closure L H hzc)]
  rintro ⟨x, hx, he⟩
  exact hz ⟨_, ⟨x, Ioo_subset_Icc_self hx, he⟩,
    (right L H).left_inv (Glue.mem_source_of_notMem_closure L H hzc)⟩

include hG hψ hψK hjfix hε hεδ hη hηδ in
/-- **Regular α-curves stay regular.** -/
theorem regular_slidPieceMap {c : Circle → H.Surface} {w : Circle}
    (hc : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ c w) (hv : velocity c w ≠ 0)
    (hmem : ∀ᶠ z in 𝓝 w, c z ∈ (AlphaCurves.self H).points) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ (slidPieceMap G s j ψ u₀ w₀ δ ε η ∘ c) w ∧
      velocity (slidPieceMap G s j ψ u₀ w₀ δ ε η ∘ c) w ≠ 0 := by
  set F := slidPieceMap G s j ψ u₀ w₀ δ ε η
  set Φ := detourMap G s j ψ u₀ w₀ δ ε η
  by_cases hin : c w ∈ closure H.endChart.source ∨
      right L H (c w) ∉ (fun x => G s (u₀ + x, 0)) '' Icc (-ε) ε
  · have he : F ∘ c =ᶠ[𝓝 w] c :=
      hc.continuousAt.eventually (eventually_slidPieceMap_eq hG hψ hψK hε hεδ hin)
    exact ⟨hc.congr_of_eventuallyEq he, velocity_congr_of_eventuallyEq he ▸ hv⟩
  rw [not_or, not_not] at hin
  obtain ⟨hcl, x, hx, hxw⟩ := hin
  obtain ⟨he, he'⟩ := Glue.mdifferentiableOn_right L H
  have hs := Glue.mem_source_of_notMem_closure L H hcl
  obtain ⟨a, ha, hmul⟩ := exists_mul_velocity_comp (right L H) he he' hs
  set d : Circle → GluedSurface L H := right L H ∘ c
  have hd : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ d w :=
    ((StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn (right L H).open_source
      he).contMDiffAt ((right L H).open_source.mem_nhds hs)).comp w hc
  have hdv : velocity d w ≠ 0 := by rw [hmul c w rfl hc]; exact mul_ne_zero ha hv
  -- near the parameter the curve runs on the middle circle of `s`
  have hout : ∀ᶠ z in 𝓝 w, c z ∉ closure H.endChart.source :=
    hc.continuousAt.preimage_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hcl)
  have hother : IsClosed (⋃ k, ⋃ _ : k ≠ s, range fun u => G k (u, 0)) := by
    refine isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun _ => ?_
    rw [← (show Periodic (fun u => G k (u, 0)) (2 * π) from
      fun u => (hG.bands.isBand k).periodic u 0).image_Icc Real.two_pi_pos 0]
    exact (isCompact_Icc.image ((hG.bands.isBand k).contMDiff.continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed
  have hcore : ∀ᶠ z in 𝓝 w, d z ∈ range fun u => G s (u, 0) := by
    have hnot : d w ∉ ⋃ k, ⋃ _ : k ≠ s, range fun u => G k (u, 0) := fun h => by
      simp only [mem_iUnion] at h
      obtain ⟨k, hk, u, hu⟩ := h
      exact hk (hG.bands.eq_of_apply_eq k s _ _ (by norm_num) (by norm_num) (hu.trans hxw.symm))
    filter_upwards [hout, hmem, hd.continuousAt.preimage_mem_nhds
      (hother.isOpen_compl.mem_nhds hnot)] with z h1 h2 h3
    have h4 : d z ∈ coreUnion G := coreUnion_eq hG ▸ (mem_lowerCircle_iff h1).2 h2
    obtain ⟨k, hk⟩ := mem_iUnion.1 h4
    by_cases hks : k = s
    · exact hks ▸ hk
    · exact absurd (mem_iUnion₂.2 ⟨k, hks, hk⟩) h3
  obtain ⟨t, rfl⟩ := Circle.exp_surjective w
  obtain ⟨hdt, hdt'⟩ := regular_comp_exp_iff.2 ⟨hd, hdv⟩
  obtain ⟨hΦd, hΦv⟩ := (regular_comp_exp_iff (c := Φ ∘ d) (t := t)).1 (regular_detourMap
    hG.bands hψ hε hεδ hη hηδ
    hdt hdt' fun _ => (Circle.exp.continuous.tendsto t).eventually hcore)
  have hΦt : Φ (d (Circle.exp t)) ∉ fixedSide L H :=
    mapsTo_detourMap hG hψ hψK hjfix hε hεδ hη hηδ (right_notMem_fixedSide hcl)
  have htgt := (Glue.symm_notMem_closure L H hΦt).1
  obtain ⟨b, hb, hmul'⟩ := exists_mul_velocity_comp (right L H).symm he' he htgt
  have hΦd' : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ (Φ ∘ d) (Circle.exp t) := hΦd
  have heq : F ∘ c =ᶠ[𝓝 (Circle.exp t)] (right L H).symm ∘ (Φ ∘ d) := by
    filter_upwards [hout] with z hz
    exact if_neg hz
  refine ⟨(((StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn (right L H).open_target
    he').contMDiffAt ((right L H).open_target.mem_nhds htgt)).comp (Circle.exp t)
      hΦd').congr_of_eventuallyEq
      heq, ?_⟩
  rw [velocity_congr_of_eventuallyEq heq, hmul' (Φ ∘ d) _ rfl hΦd']
  exact mul_ne_zero hb hΦv

include hG hψ hψK hjfix hε hεδ hη hηδ in
/-- The complement of the carried curves is connected. -/
theorem isConnected_compl_slid_points {g : ℝ → ℝ} (hg : IsStrandWidth g ε η)
    (hgs : ∀ X Y : ℝ, (Y ∈ Icc 0 (1 - η) ∧ X = g Y) ↔
      ∃ t ∈ Icc (0 : ℝ) 1, strand ε η t = (X, Y))
    (hclosed : IsClosed (slidPieceMap G s j ψ u₀ w₀ δ ε η '' (AlphaCurves.self H).points)) :
    IsConnected (slidPieceMap G s j ψ u₀ w₀ δ ε η '' (AlphaCurves.self H).points)ᶜ := by
  have : CompactSpace (GluedSurface L H) := (isOfType_gluedSurface L H).compactSpace
  have hfix := eqOn_detourMap (η := η) hG hψ hψK hε hεδ
  have hoff := mapsTo_detourMap hG hψ hψK hjfix hε hεδ hη hηδ
  have hB := hG.bands
  have hΓ := coreUnion_eq hG
  have him := image_detourMap_coreUnion hB hψ hε hεδ hη hηδ hgs
  constructor
  · have hu : ((1 / 2 : ℝ) : ℂ) ∈ H.endChart.target :=
      H.endChart_spec.2.2.1 ▸ (mem_ball_zero_iff.2 (by
        rw [Complex.norm_real, Real.norm_eq_abs]; norm_num))
    refine ⟨H.endChart.symm ((1 / 2 : ℝ) : ℂ), ?_⟩
    rintro ⟨y, hy, he⟩
    have hcl : y ∈ closure H.endChart.source :=
      (pieceMap_mem_iff hoff).1 (by
        rw [show pieceMap L H _ y = _ from he]
        exact subset_closure (H.endChart.map_target hu))
    rw [slidPieceMap, pieceMap_of_mem hcl] at he
    exact (AlphaCurves.self H).symm_ofReal_notMem_points le_rfl ⟨by norm_num, by norm_num⟩
      (he ▸ hy)
  have hRK : closure (bandSumRegion G j ψ g η) ⊆ (fixedSide L H)ᶜ := fun p hp => by
    rcases closure_bandSumRegion_subset_closed hB hψ hg hεδ hηδ hp with
      ⟨q, ⟨hY, hX⟩, rfl⟩ | ⟨q, ⟨-, ht⟩, rfl⟩
    · exact fun h => disjoint_left.1 hψK (mem_image_of_mem ψ ⟨abs_le.1
        (hX.trans ((clampWidth_mem hψ hg hηδ _).2.trans hεδ.le)), hY⟩) (Or.inl h)
    · exact hjfix q (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2, hψ.lt]⟩)
  have hnewF : Disjoint (slidUnion G s j ψ u₀ w₀ ε η g \ coreUnion G) (fixedSide L H) := by
    rw [slidUnion_diff_coreUnion hB hψ hε hεδ hη hηδ hgs]
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact detourSpace_notMem_fixedSide hψ hψK hjfix hη hηδ (detour_mem hψ hε hεδ hηδ hx)
  have hfootΓ' : ∀ x ∈ Ioo (-ε) ε, G s (u₀ + x, 0) ∉ slidUnion G s j ψ u₀ w₀ ε η g := by
    intro x hx h
    rw [← him] at h
    obtain ⟨q, hq, he⟩ := h
    by_cases hqf : q ∈ (fun x => G s (u₀ + x, 0)) '' Ioo (-ε) ε
    · obtain ⟨y, hy, rfl⟩ := hqf
      rw [detourMap_foot hB hψ ⟨by linarith [hy.1], by linarith [hy.2]⟩] at he
      exact detourSpace_notMem_core hB hψ hη hηδ (detour_mem hψ hε hεδ hηδ hy) s _ he
    · rw [detourMap_of_notMem hB hψ hε hεδ hqf] at he
      exact hqf ⟨x, hx, he.symm⟩
  refine isPreconnected_compl_of_exchange_image (right L H)
    (F := fixedSide L H) (fun p hp => (Glue.symm_notMem_closure L H hp).1)
    (AlphaCurves.self H).connected.2 hclosed ?_ (Γ := coreUnion G)
    (Γ' := slidUnion G s j ψ u₀ w₀ ε η g) (R := bandSumRegion G j ψ g η) ?_ ?_
    (isOpen_bandSumRegion hB hψ hg hεδ hηδ) (isPreconnected_bandSumRegion hB hψ hg hεδ hη hηδ)
    (disjoint_region_slidUnion hB hψ hg hεδ hη hηδ) (K := closure (bandSumRegion G j ψ g η))
    isClosed_closure.isCompact (disjoint_left.2 fun p hp => hRK hp) Subset.rfl ?_
    (isPreconnected_slidUnion_diff hB hψ hε hεδ hη hηδ hgs) hnewF ?_ ?_ ?_
  · intro x hx
    have hcl : x ∈ closure H.endChart.source := by_contra fun h =>
      right_notMem_fixedSide h (hx (Glue.mem_source_of_notMem_closure L H h))
    refine ⟨fun h => ⟨x, h, pieceMap_of_mem hcl⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    rwa [slidPieceMap, pieceMap_of_mem ((pieceMap_mem_iff hoff).1 hcl)]
  · intro p hp
    obtain ⟨ht, hc⟩ := Glue.symm_notMem_closure L H hp
    rw [hΓ]
    refine (mem_lowerCircle_iff (L := L) hc).symm.trans ?_
    rw [(right L H).right_inv ht]
  · intro p hp
    rw [← him, hΓ]
    exact symm_mem_image_points_iff hfix hoff hp
  · refine (closure_bandSumRegion_subset hB hψ hg hεδ hη hηδ).trans ?_
    rintro p (((h | h) | h) | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inr h)
    · obtain ⟨v, rfl⟩ := h
      exact Or.inl (Or.inr (core_mem G j v))
    · obtain ⟨x, -, rfl⟩ := h
      exact Or.inl (Or.inr (core_mem G s _))
  · rintro p ⟨hp, hp'⟩
    by_cases hf : p ∈ (fun x => G s (u₀ + x, 0)) '' Ioo (-ε) ε
    · obtain ⟨x, hx, rfl⟩ := hf
      exact foot_subset_closure_region hB hψ hg hεδ hη hηδ hx
    · exact absurd (him ▸ ⟨p, hp, detourMap_of_notMem hB hψ hε hεδ hf⟩) hp'
  · exact fun p hp hpM => exists_outer_nhds hB hψ hg hεδ hη hηδ
      ((isClosed_coreUnion hB).union (Glue.isClosed_fixedSide L H)) subset_union_left hp hpM
  · have h0 : G s (u₀, 0) ∉ fixedSide L H := by
      have h := foot_notMem_fixedSide hψ hψK (x := 0) (by simpa using hψ.pos.le)
      rwa [add_zero] at h
    have h1 : G s (u₀, 0) ∉ slidUnion G s j ψ u₀ w₀ ε η g := by
      have h := hfootΓ' 0 ⟨by linarith, hε⟩
      rwa [add_zero] at h
    exact exists_crossing_foot hB hψ hg hε hεδ hη hηδ (Glue.isClosed_fixedSide L H) h0 h1

include hG hψ hψK hjfix hε hεδ hη hηδ in
/-- **The slid curves**: the α-curves carried by the detour map. -/
theorem exists_slidCurves : ∃ A : AlphaCurves H 1,
    (∀ i, A.alpha i = slidPieceMap G s j ψ u₀ w₀ δ ε η ∘ H.alpha i) ∧
      ∀ i, A.arc i = slidPieceMap G s j ψ u₀ w₀ δ ε η ∘ H.arc i := by
  obtain ⟨g, hgc, hg0, hg1, hgb, -, hgs⟩ :=
    exists_strandWidth (η := η) hε (height_lt_one hψ hηδ)
  have hg : IsStrandWidth g ε η := ⟨hgc, hg0, hg1, hgb⟩
  set F := slidPieceMap G s j ψ u₀ w₀ δ ε η
  have := SmoothEmbedding.isManifold_real H.Surface
  have hinj := injOn_slidPieceMap hG hψ hψK hjfix hε hεδ hη hηδ
  have hreg := fun {c : Circle → H.Surface} {w : Circle} =>
    regular_slidPieceMap hG hψ hψK hjfix hε hεδ hη hηδ (c := c) (w := w)
  have hoff := mapsTo_detourMap hG hψ hψK hjfix hε hεδ hη hηδ
  have hpa : ∀ i u, H.alpha i u ∈ (AlphaCurves.self H).points := fun i u =>
    Or.inl (Or.inr (mem_iUnion.2 ⟨i, u, rfl⟩))
  have hpc : ∀ i u, H.arc i u ∈ (AlphaCurves.self H).points := fun i u =>
    Or.inr (mem_iUnion.2 ⟨i, u, rfl⟩)
  have hpunct : H.puncture ∈ closure H.endChart.source := subset_closure H.endChart_spec.1
  have hregα : ∀ i u, ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ (F ∘ H.alpha i) u ∧
      velocity (F ∘ H.alpha i) u ≠ 0 := fun i u =>
    hreg ((H.circle_spec.2.1 i).1.contMDiff u)
      (DomainFiniteness.velocity_ne_zero (H.circle_spec.2.1 i).1 u) (Eventually.of_forall (hpa i))
  have hregc : ∀ i u, u ≠ 1 → ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ (F ∘ H.arc i) u ∧
      velocity (F ∘ H.arc i) u ≠ 0 := fun i u hu =>
    hreg ((H.arc_spec.1 i).2.2.1 u hu).1 ((H.arc_spec.1 i).2.2.1 u hu).2
      (Eventually.of_forall (hpc i))
  have harc1 : ∀ i, F (H.arc i 1) = H.puncture := fun i => by
    rw [(H.arc_spec.1 i).2.1]
    exact pieceMap_of_mem hpunct
  have hemb : ∀ i, Topology.IsEmbedding (F ∘ H.arc i) := fun i => by
    refine (Continuous.isClosedEmbedding ?_ fun u v h =>
      (H.arc_spec.1 i).1.injective (hinj (hpc i u) (hpc i v) h)).isEmbedding
    refine continuous_iff_continuousAt.2 fun u => ?_
    by_cases hu : u = 1
    · subst hu
      refine ((H.arc_spec.1 i).1.continuous.continuousAt).congr ?_
      exact ((H.arc_spec.1 i).1.continuous.tendsto 1).eventually
        (eventually_slidPieceMap_eq hG hψ hψK hε hεδ (Or.inl ((H.arc_spec.1 i).2.1 ▸ hpunct)))
        |>.mono fun z hz => hz.symm
    · exact (hregc i u hu).1.continuousAt
  have hα : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (F ∘ H.alpha i) := fun i =>
    SmoothEmbedding.isSmoothEmbedding_comp_circle (ι := id) contMDiff_id
      (fun x => by rw [mfderiv_id]; exact fun _ _ h => h) (fun _ => rfl)
      (fun u v h => (H.circle_spec.2.1 i).1.isEmbedding.injective (hinj (hpa i u) (hpa i v) h))
      (fun θ => contMDiffAt_comp_exp_iff.2 (hregα i _).1) fun u => (hregα i u).2
  have hchart : ∀ {y : H.Surface}, F y ∈ closure H.endChart.source → F y = y := fun h =>
    pieceMap_of_mem ((pieceMap_mem_iff hoff).1 h)
  have hdis : ∀ {a b : Set H.Surface}, a ⊆ (AlphaCurves.self H).points →
      b ⊆ (AlphaCurves.self H).points → Disjoint a b → Disjoint (F '' a) (F '' b) := by
    intro a b ha hb hab
    refine disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, he⟩
    exact disjoint_left.1 hab hy (hinj (hb hz) (ha hy) he ▸ hz)
  have himage : {H.puncture} ∪ (⋃ i, range (F ∘ H.alpha i)) ∪ ⋃ i, range (F ∘ H.arc i) =
      F '' (AlphaCurves.self H).points := by
    rw [AlphaCurves.points, image_union, image_union, image_singleton, image_iUnion, image_iUnion]
    simp only [range_comp]
    rw [show F H.puncture = H.puncture from pieceMap_of_mem hpunct]
    rfl
  have hclosed : IsClosed (F '' (AlphaCurves.self H).points) := by
    rw [← himage]
    exact (isClosed_singleton.union (isClosed_iUnion_of_finite fun i =>
      (isCompact_range (hα i).contMDiff.continuous).isClosed)).union
      (isClosed_iUnion_of_finite fun i => (isCompact_range (hemb i).continuous).isClosed)
  refine ⟨{ alpha := fun i => F ∘ H.alpha i
            arc := fun i => F ∘ H.arc i
            circle_spec := ⟨fun i => ⟨hα i, ?_⟩, fun i i' h => ?_⟩
            arc_spec := ⟨fun i => ⟨hemb i, harc1 i, hregc i, fun i' => ?_⟩, fun i i' h => ?_⟩
            arc_rays := fun i z hz => ?_
            connected := himage.symm ▸
              isConnected_compl_slid_points hG hψ hψK hjfix hε hεδ hη hηδ hg hgs hclosed },
    fun i => rfl, fun i => rfl⟩
  · rw [Glue.endDisc_one]
    refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ h
    exact alpha_notMem H i u (hchart (subset_closure h) ▸ h)
  · show Disjoint (range (F ∘ H.alpha i)) (range (F ∘ H.alpha i'))
    rw [range_comp, range_comp]
    exact hdis (range_subset_iff.2 (hpa i)) (range_subset_iff.2 (hpa i'))
      ((AlphaCurves.self H).circle_spec.2 h)
  · rw [range_comp, range_comp]
    exact hdis (range_subset_iff.2 (hpc i)) (range_subset_iff.2 (hpa i'))
      ((H.arc_spec.1 i).2.2.2 i')
  · rw [range_comp, range_comp, ← hinj.image_inter (range_subset_iff.2 (hpc i))
      (range_subset_iff.2 (hpc i')), H.arc_spec.2 i i' h, image_singleton]
    exact congrArg _ (pieceMap_of_mem hpunct)
  · rw [Complex.ofReal_one, one_mul, ← H.arc_rays i z hz]
    have hs : H.endChart.symm z ∈ closure H.endChart.source :=
      subset_closure (H.endChart.map_target (H.endChart_spec.2.2.1 ▸ hz))
    constructor
    · rintro ⟨u, hu⟩
      have hu' : F (H.arc i u) = H.endChart.symm z := hu
      exact ⟨u, (pieceMap_of_mem ((pieceMap_mem_iff hoff).1 (by
        rw [show pieceMap L H _ (H.arc i u) = _ from hu']
        exact hs))).symm.trans hu'⟩
    · rintro ⟨u, hu⟩
      exact ⟨u, (show F (H.arc i u) = H.arc i u from pieceMap_of_mem (hu.symm ▸ hs)).trans hu⟩

include hG hψ hψK hjfix hε hεδ hη hηδ in
/-- **The slid curves cross the β-circles** when the copy crosses the glued upper circles and the
rectangle misses these. -/
theorem crosses_slidCurves (hB : circleSet (upperCircle L H) ⊆ B)
    (hcopy : ∀ k σ θ, upperCircle L H (.inr k) (Circle.exp σ) = G j (θ, η) →
      signedArea (curveVelocity (upperCircle L H (.inr k) ∘ Circle.exp) σ)
        (curveVelocity (fun u => G j (u, η)) θ) ≠ 0)
    {A : AlphaCurves H 1} (hα : ∀ i, A.alpha i = slidPieceMap G s j ψ u₀ w₀ δ ε η ∘ H.alpha i)
    (hc : ∀ i, A.arc i = slidPieceMap G s j ψ u₀ w₀ δ ε η ∘ H.arc i) :
    A.Crosses (BetaCurves.self H) := by
  obtain ⟨g, hgc, hg0, hg1, hgb, -, hgs⟩ :=
    exists_strandWidth (η := η) hε (height_lt_one hψ hηδ)
  set F := slidPieceMap G s j ψ u₀ w₀ δ ε η
  set Φ := detourMap G s j ψ u₀ w₀ δ ε η
  have hBd := hG.bands
  have hfix := eqOn_detourMap (η := η) hG hψ hψK hε hεδ
  have hoff := mapsTo_detourMap hG hψ hψK hjfix hε hεδ hη hηδ
  have hη1 : |η| < 1 := abs_lt.2 ⟨by linarith, height_lt_one hψ hηδ⟩
  have hC : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞
      (Manifold.circleDescent fun u => G j (u, η)) := by
    have := SmoothEmbedding.isManifold_real (GluedSurface L H)
    refine Manifold.isSmoothEmbedding_circleDescent (by simp)
      ((hBd.isBand j).contMDiff.comp (contDiff_id.prodMk contDiff_const).contMDiff)
      (fun u => (hBd.isBand j).periodic u η) (fun u h => ?_) fun u v h =>
        ((hBd.isBand j).injective _ _ hη1 hη1 h).2
    obtain ⟨Φ', hp, hΦ'⟩ := (hBd.isBand j).isLocalDiffeomorphAt (u, η) hη1
    have h1 := (regular_comp (Φ := G j) (γ := fun v => G j (v, η)) (q := fun v => (v, η))
      ((hBd.isBand j).isLocalDiffeomorphAt (u, η) hη1)
      (contDiff_id.prodMk contDiff_const).contDiffAt
      ((hasDerivAt_id u).prodMk (hasDerivAt_const u η)) (by simp) EventuallyEq.rfl).2
    exact h1 (by rw [curveVelocity, h]; rfl)
  have hCe : ∀ u, Manifold.circleDescent (fun u => G j (u, η)) (Circle.exp u) = G j (u, η) :=
    Manifold.circleDescent_exp fun u => (hBd.isBand j).periodic u η
  -- a crossing of one curve
  have key : ∀ (c : Circle → H.Surface) (w : Circle) (k : Fin H.genus) (t : Circle),
      ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ c w → velocity c w ≠ 0 →
      (∀ z, c z ∈ (AlphaCurves.self H).points) → F (c w) = H.beta k t →
      (∀ t, c w = H.beta k t → (conj (velocity c w) * velocity (H.beta k) t).im ≠ 0) →
      (conj (velocity (F ∘ c) w) * velocity (H.beta k) t).im ≠ 0 := by
    intro c w k t hcs hcv hpts hmeet htr
    by_cases hin : c w ∈ closure H.endChart.source ∨
        right L H (c w) ∉ (fun x => G s (u₀ + x, 0)) '' Icc (-ε) ε
    · have he : F ∘ c =ᶠ[𝓝 w] c :=
        hcs.continuousAt.eventually (eventually_slidPieceMap_eq hG hψ hψK hε hεδ hin)
      rw [velocity_congr_of_eventuallyEq he]
      exact htr t (he.self_of_nhds.symm.trans hmeet)
    rw [not_or, not_not] at hin
    obtain ⟨hcl, x, hx, hxw⟩ := hin
    obtain ⟨hcs', hcv'⟩ := regular_slidPieceMap hG hψ hψK hjfix hε hεδ hη hηδ hcs hcv
      (Eventually.of_forall hpts)
    set p := right L H (H.beta k t) with hp
    have hbs : H.beta k t ∈ (right L H).source :=
      mem_piece' L H (notMem_disc H (beta_notMem H k t) (ball_subset_ball (by norm_num)))
    have hpB : p ∈ B := hB (mem_iUnion.2 ⟨.inr k, t, rfl⟩)
    have hpΦ : p = detour G j ψ w₀ ε η x := by
      rw [hp, ← hmeet, (pieceMap_spec hoff hcl).1, ← hxw]
      exact detourMap_foot hBd hψ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hnot : p ∉ pathRect ψ δ 1 := fun h => disjoint_left.1 hψ.disjoint h hpB
    obtain ⟨θ, -, hθ⟩ : p ∈ (fun u => G j (u, η)) '' Icc (w₀ + ε) (w₀ + 2 * π - ε) := by
      rcases (image_detour hBd hψ hε hεδ hη hηδ hgs).subset ⟨x, hx, hpΦ.symm⟩ with h | h
      · exact h
      rcases h with ⟨y, hy, he⟩ | ⟨y, hy, he⟩
      all_goals
        refine absurd (he ▸ mem_image_of_mem ψ ?_) hnot
        exact ⟨abs_le.1 (by simp only [abs_neg, abs_of_pos (hgb y hy).1]; linarith [(hgb y hy).2]),
          hy.1, by linarith [hy.2]⟩
    set d : Circle → GluedSurface L H := right L H ∘ (F ∘ c) with hd
    have hFs : F (c w) ∈ (right L H).source := hmeet ▸ hbs
    obtain ⟨he, he'⟩ := Glue.mdifferentiableOn_right L H
    obtain ⟨m, hm, hmul⟩ := exists_mul_velocity_comp (right L H) he he' hbs
    have hd' : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ d w :=
      ((StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn (right L H).open_source
        he).contMDiffAt ((right L H).open_source.mem_nhds hFs)).comp w hcs'
    have hsub : ∀ᶠ z in 𝓝 w, d z ∈ range (Manifold.circleDescent fun u => G j (u, η)) := by
      have hrect : IsClosed (pathRect ψ δ 1) := by
        obtain ⟨U, -, hsub, hψc, -, -⟩ := exists_rect_open hψ
        exact ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (hψc.mono hsub)).isClosed
      have hdw : d w = p := congrArg (right L H) hmeet
      have hN : d w ∉ coreUnion G ∪ pathRect ψ δ 1 := by
        rw [hdw]
        rintro (h | h)
        · rw [← hθ] at h
          exact copy_notMem_coreUnion hBd hψ hη hηδ θ h
        · exact hnot h
      filter_upwards [hd'.continuousAt.preimage_mem_nhds
        (((isClosed_coreUnion hBd).union hrect).isOpen_compl.mem_nhds hN),
        hcs.continuousAt.preimage_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hcl)]
        with z hz hzc
      have hdz : d z ∈ slidUnion G s j ψ u₀ w₀ ε η g := by
        rw [← image_detourMap_coreUnion hBd hψ hε hεδ hη hηδ hgs, coreUnion_eq hG]
        exact ⟨_, (mem_lowerCircle_iff hzc).2 (hpts z), (pieceMap_spec hoff hzc).1.symm⟩
      rcases hdz with h | (⟨v, -, h⟩ | ⟨v, -, h⟩) | (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · simp only [mem_iUnion] at h
        obtain ⟨l, -, h⟩ := h
        exact absurd (Or.inl (mem_iUnion.2 ⟨l, h⟩)) hz
      · exact absurd (Or.inl (h ▸ core_mem G s v)) hz
      · exact ⟨Circle.exp v, (hCe v).trans h⟩
      all_goals
        refine absurd (Or.inr (h ▸ mem_image_of_mem ψ ?_)) hz
        exact ⟨abs_le.1 (by simp only [abs_neg, abs_of_pos (hgb y hy).1]; linarith [(hgb y hy).2]),
          hy.1, by linarith [hy.2]⟩
    obtain ⟨r, hr⟩ := exists_real_mul_velocity (t := Circle.exp θ) hC.isEmbedding
      (hC.contMDiff _) (DomainFiniteness.velocity_ne_zero hC _) hd'
      (((congrArg (right L H) hmeet).trans hθ.symm).trans (hCe θ).symm) hsub
    have hva : velocity d w = m * velocity (F ∘ c) w := hmul _ w hmeet hcs'
    have hvb : velocity (upperCircle L H (.inr k)) t = m * velocity (H.beta k) t :=
      hmul (H.beta k) t rfl ((H.circle_spec.1 k).1.contMDiff t)
    have hr0 : r ≠ 0 := fun h0 => mul_ne_zero hm hcv' (by
      rw [← hva, hr, h0, Complex.ofReal_zero, zero_mul])
    obtain ⟨σ, rfl⟩ := Circle.exp_surjective t
    have hU := (upperCircle_spec L H).1 (.inr k)
    have h1 := hcopy k σ θ hθ.symm
    rw [show (upperCircle L H (.inr k) ∘ Circle.exp) =
        fun u : ℝ => upperCircle L H (.inr k) (Circle.exp u) from rfl,
      curveVelocity_comp_exp (hU.contMDiff _),
      show (fun u => G j (u, η)) =
        fun u : ℝ => Manifold.circleDescent (fun u => G j (u, η)) (Circle.exp u) from
        funext fun u => (hCe u).symm, curveVelocity_comp_exp (hC.contMDiff _), hvb] at h1
    intro h0
    refine h1 ?_
    have h2 : (conj ((r : ℂ) * velocity (Manifold.circleDescent fun u => G j (u, η))
        (Circle.exp θ)) * (m * velocity (H.beta k) (Circle.exp σ))).im = 0 := by
      rw [← hr, hva, show conj (m * velocity (F ∘ c) w) * (m * velocity (H.beta k) (Circle.exp σ)) =
        (Complex.normSq m : ℂ) * (conj (velocity (F ∘ c) w) * velocity (H.beta k) (Circle.exp σ)) by
        rw [map_mul, Complex.normSq_eq_conj_mul_self]; ring, Complex.im_ofReal_mul, h0, mul_zero]
    rw [map_mul, Complex.conj_ofReal, mul_assoc, Complex.im_ofReal_mul] at h2
    have h3 := (mul_eq_zero.1 h2).resolve_left hr0
    simp only [signedArea, Complex.mul_im, Complex.conj_re, Complex.conj_im] at h3 ⊢
    linarith
  refine ⟨fun i k u t e => ?_, fun i k u t e => ?_⟩
  · rw [hα] at e ⊢
    exact key _ u k t ((H.circle_spec.2.1 i).1.contMDiff u)
      (DomainFiniteness.velocity_ne_zero (H.circle_spec.2.1 i).1 u)
      (fun z => Or.inl (Or.inr (mem_iUnion.2 ⟨i, z, rfl⟩))) e
      fun t' e' => H.transverse.1 i k u t' e'
  · rw [hc] at e ⊢
    have hu : u ≠ 1 := fun h => beta_notMem H k t (by
      have e1 : F (H.arc i u) = H.beta k t := e
      rw [h, (H.arc_spec.1 i).2.1,
        show F H.puncture = H.puncture from
          pieceMap_of_mem (subset_closure H.endChart_spec.1)] at e1
      exact e1 ▸ H.endChart_spec.1)
    exact key _ u k t ((H.arc_spec.1 i).2.2.1 u hu).1 ((H.arc_spec.1 i).2.2.1 u hu).2
      (fun z => Or.inr (mem_iUnion.2 ⟨i, z, rfl⟩)) e fun t' e' => H.transverse.2 i k u t' e'

end FloerTheory.BorderedUniqueness.Lower

end
