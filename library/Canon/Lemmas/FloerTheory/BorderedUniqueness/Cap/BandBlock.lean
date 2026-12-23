/-
Open places of the two band cores, with test points outside them.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.BandCores
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.NeckRegions

/-!
# Places of the band cores

For neck bands and a wave, disjoint band cores have disjoint open neighbourhoods without the
basepoint, and there are finitely many test points outside them, off the curves and off a given
thin set, so that near every point outside the neighbourhoods each region of the lower circles,
their translate and the upper circles has a test point.  So does the capped piece outside the
right neighbourhood.

## Main results

* `FloerTheory.BorderedUniqueness.Cap.IsNeckBands.exists_bandBlock`: the places and the test points.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Function Filter HeegaardFloer FloerAnalysis Manifold3 BorderedFloer
open BorderedFloer.Gluing

noncomputable section

namespace FloerTheory.BorderedUniqueness.Cap

namespace IsNeckBands

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W} {K : Set (GluedSurface L H)}
  {G : Fin (L.genus + H.genus) → ℝ × ℝ → GluedSurface L H} (hG : IsNeckBands L H K G) (i : Fin 2)

include hG

/-- The basepoint is in neither band core. -/
theorem basepoint_notMem_bandCores {ε δ : ℝ} (hδ : δ < 1) :
    gluedBasepoint L H ∉ rightBandCore L H G i ε δ ∪ leftBandCore L H G i ε δ := by
  have hn := neckAt_notMem_cores L H (r := 1 / 4) ⟨by norm_num, by norm_num⟩ 0
  have hband : ∀ k (s t : ℝ), t ∈ Icc (-δ) δ → G k (s, t) ≠ gluedBasepoint L H := fun k s t ht he =>
    hG.bands.notMem k (s, t) ((abs_le.2 ht).trans_lt hδ) (Or.inl he)
  rintro ((h | ⟨⟨s, t⟩, ⟨-, ht⟩, he⟩) | h | ⟨⟨s, t⟩, ⟨-, ht⟩, he⟩)
  exacts [hn.2 h, hband _ _ _ ht he, hn.1 h, hband _ _ _ ht he]

/-- The basepoint is off a translate of the lower circles. -/
theorem basepoint_notMem_translate {v : ℝ × ℝ} (hv : |v.1| + |v.2| < 1) :
    gluedBasepoint L H ∉ circleSet (Isotopy.bandCurve G v) := by
  intro h
  obtain ⟨k, hk⟩ := mem_iUnion.1 h
  rw [hG.bands.range_bandCurve] at hk
  obtain ⟨t, ht⟩ := hk
  exact hG.bands.notMem k (t, Isotopy.wave v t) ((Isotopy.abs_wave_le v t).trans_lt hv) (Or.inl ht)

/-- **Places and test points of the band cores.**  The band cores lie in disjoint open sets
without the basepoint, and finitely many points off these and off `X` meet the regions of the
glued lower circles, their translate and the upper circles near every point outside both; finitely
many points off the right one do the same for the capped piece of `i`. -/
theorem exists_bandBlock {v : ℝ × ℝ} (hv : |v.1| + |v.2| < 1) (hne : v ≠ 0) {ε δ : ℝ}
    (hδ : δ < 1) (hd : Disjoint (rightBandCore L H G i ε δ) (leftBandCore L H G i ε δ))
    {X : Set (GluedSurface L H)} (hX : IsClosed X) (hXd : Dense Xᶜ) :
    let C := circleSet (lowerCircle L H) ∪ circleSet (Isotopy.bandCurve G v) ∪
      circleSet (upperCircle L H)
    let C' := circleSet (cappedBased L H i).lower ∪
      circleSet (fun k => Isotopy.bandCurve G v ((lowerIndex L H).symm (cappedIndex L H i k))) ∪
      circleSet (cappedBased L H i).upper
    ∃ U V Q Q' : Set (GluedSurface L H), IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧
      rightBandCore L H G i ε δ ⊆ V ∧ leftBandCore L H G i ε δ ⊆ U ∧
      gluedBasepoint L H ∉ U ∪ V ∪ C ∧ Q.Finite ∧ Disjoint Q (U ∪ V ∪ X ∪ C) ∧
      Q'.Finite ∧ Disjoint Q' (V ∪ X ∪ C) ∧
      (∀ p ∉ V ∪ U, ∀ᶠ q in 𝓝 p, q ∈ Cᶜ → ∃ z ∈ Q, q ∈ connectedComponentIn Cᶜ z) ∧
      ∀ p ∉ V, ∀ᶠ q in 𝓝 p, q ∈ C'ᶜ → ∃ z ∈ Q', q ∈ connectedComponentIn C'ᶜ z := by
  intro C C'
  have : CompactSpace (GluedSurface L H) := (isOfType_gluedSurface L H).compactSpace
  set R := rightBandCore L H G i ε δ
  set R' := leftBandCore L H G i ε δ
  have hR : IsCompact R := hG.isCompact_rightBandCore i ε δ
  have hR' : IsCompact R' := hG.isCompact_leftBandCore i ε δ
  have h0 : |(0 : ℝ × ℝ).1| + |(0 : ℝ × ℝ).2| < 1 := by simp
  have hclosed : ∀ {n : ℕ} {c : Fin n → Circle → GluedSurface L H},
      CurveFamily.IsCurveFamily c → IsClosed (circleSet c) := fun hc =>
    isClosed_iUnion_of_finite fun j => (isCompact_range (hc.continuous j)).isClosed
  have hlow : IsClosed (circleSet (lowerCircle L H)) := by
    rw [← hG.iUnion_range_bandCurve_zero]
    exact hclosed (hG.bands.isCurveFamily_bandCurve h0)
  have hup : IsClosed (circleSet (upperCircle L H)) := isClosed_iUnion_of_finite fun a =>
    (isCompact_range ((upperCircle_spec L H).1 a).isEmbedding.continuous).isClosed
  have htr := hclosed (hG.bands.isCurveFamily_bandCurve hv)
  have hbC : gluedBasepoint L H ∉ C := by
    rintro ((h | h) | h)
    · exact (isPreconnected_compl_lowerCircle L H).2 h
    · exact hG.basepoint_notMem_translate hv h
    · exact neckAt_notMem_upper L H ⟨by norm_num, by norm_num⟩ 0 h
  -- test points of the three glued families, off `X`
  obtain ⟨Q, hQf, hQd, hQ⟩ := hG.exists_finite_bandMarks i hv hne ε δ hXd
  -- test points of the capped piece, off `X` and all curves
  set f : Fin H.genus → Fin (L.genus + H.genus) :=
    fun k => (lowerIndex L H).symm (cappedIndex L H i k)
  have hf : Injective f := (lowerIndex L H).symm.injective.comp (cappedIndex_injective L H i)
  have hfam : ∀ u : ℝ × ℝ, |u.1| + |u.2| < 1 →
      CurveFamily.IsCurveFamily fun k => Isotopy.bandCurve G u (f k) := fun u hu =>
    have h := hG.bands.isCurveFamily_bandCurve hu
    ⟨fun k => h.injective _, h.disjoint.comp_of_injective hf, fun k => h.contMDiff _,
      fun k s => h.velocity_ne_zero _ s⟩
  have hzero : (⋃ k, range (Isotopy.bandCurve G 0 (f k))) =
      circleSet (cappedBased L H i).lower := by
    refine iUnion_congr fun k => ?_
    rw [hG.bands.range_bandCurve_zero, hG.core, Equiv.apply_symm_apply]
    rfl
  have hXC : Dense (X ∪ C)ᶜ := by
    have htrd : Dense (circleSet (Isotopy.bandCurve G v))ᶜ :=
      dense_compl_iUnion_range (hG.bands.isCurveFamily_bandCurve hv)
    rw [compl_union, compl_union, compl_union]
    exact hXd.inter_of_isOpen_left (((dense_compl_lower L H).inter_of_isOpen_left htrd
      hlow.isOpen_compl).inter_of_isOpen_left (dense_compl_upper L H)
        (hlow.isOpen_compl.inter htr.isOpen_compl)) hX.isOpen_compl
  have hER : circleSet (cappedBased L H i).upper ⊆ interior R :=
    (iUnion_subset fun k => (isSplitPiece_cappedBased L H i).upper_subset k).trans
      (interior_mono subset_union_left)
  have hupR : IsClosed (circleSet (cappedBased L H i).upper) :=
    hclosed (cappedBased L H i).isCurveFamily_upper
  obtain ⟨Q', hQ'f, hQ'd, hQ'⟩ := exists_finite_meets_of_crosses (hfam 0 h0) (hfam v hv)
    (fun a b => (hG.bands.isTransverse_waveGraph h0 hv hne.symm).velocity_circleDescent
      (hG.bands.isCircleSystem_waveGraph h0) (hG.bands.isCircleSystem_waveGraph hv) (f a) (f b))
    hupR hR.isClosed hER hXC
  rw [hzero] at hQ'd hQ'
  -- the two places
  obtain ⟨V₀, U₀, hV₀, hU₀, hRV, hR'U, hVU⟩ :=
    SeparatedNhds.of_isCompact_isCompact hR hR' hd
  have hb := hG.basepoint_notMem_bandCores i (ε := ε) hδ
  have hQR : ∀ z ∈ Q, z ∉ R ∪ R' := fun z hz h =>
    disjoint_left.1 hQd hz (Or.inl (Or.inl h))
  have hQ'R : ∀ z ∈ Q', z ∉ R := fun z hz h => disjoint_left.1 hQ'd hz (Or.inl (Or.inl h))
  have hRV' : R ⊆ V₀ \ insert (gluedBasepoint L H) (Q ∪ Q') := fun x hx => ⟨hRV hx, by
    rintro (rfl | h | h)
    exacts [hb (Or.inl hx), hQR x h (Or.inl hx), hQ'R x h hx]⟩
  have hR'U' : R' ⊆ U₀ \ insert (gluedBasepoint L H) Q := fun x hx => ⟨hR'U hx, by
    rintro (rfl | h)
    exacts [hb (Or.inr hx), hQR x h (Or.inr hx)]⟩
  refine ⟨U₀ \ insert (gluedBasepoint L H) Q, V₀ \ insert (gluedBasepoint L H) (Q ∪ Q'),
    Q, Q', hU₀.sdiff (hQf.insert _).isClosed,
    hV₀.sdiff ((hQf.union hQ'f).insert _).isClosed,
    hVU.symm.mono sdiff_subset sdiff_subset, hRV', hR'U',
    ?_, hQf, ?_, hQ'f, ?_, fun p hp => ?_, fun p hp => ?_⟩
  · rintro ((⟨-, h⟩ | ⟨-, h⟩) | h)
    exacts [h (mem_insert _ _), h (mem_insert _ _), hbC h]
  · refine disjoint_left.2 fun z hz h => ?_
    rcases h with ((⟨-, h⟩ | ⟨-, h⟩) | h) | h
    exacts [h (mem_insert_of_mem _ hz), h (mem_insert_of_mem _ (Or.inl hz)),
      disjoint_left.1 hQd hz (Or.inl (Or.inr h)), disjoint_left.1 hQd hz (Or.inr h)]
  · refine disjoint_left.2 fun z hz h => ?_
    rcases h with (⟨-, h⟩ | h) | h
    exacts [h (mem_insert_of_mem _ (Or.inr hz)),
      disjoint_left.1 hQ'd hz (Or.inl (Or.inr (Or.inl h))),
      disjoint_left.1 hQ'd hz (Or.inl (Or.inr (Or.inr h)))]
  · have hpR : p ∉ R ∪ R' := fun h => hp (h.imp (fun h' => hRV' h') fun h' => hR'U' h')
    filter_upwards [(hR.union hR').isClosed.isOpen_compl.mem_nhds hpR] with q hq hqC
    obtain ⟨z, hz, hzq⟩ := hQ q hqC fun h => hq (interior_subset h)
    exact ⟨z, hz, connectedComponentIn_eq hzq ▸ mem_connectedComponentIn hqC⟩
  · filter_upwards [hR.isClosed.isOpen_compl.mem_nhds fun h => hp (hRV' h)] with q hq hqC
    obtain ⟨z, hz, hzq⟩ := hQ' q hqC fun h => hq (interior_subset h)
    exact ⟨z, hz, connectedComponentIn_eq hzq ▸ mem_connectedComponentIn hqC⟩

end IsNeckBands

end FloerTheory.BorderedUniqueness.Cap

end
