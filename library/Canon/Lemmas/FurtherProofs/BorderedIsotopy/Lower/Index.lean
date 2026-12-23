/-
The index of a static curve is that of its moving map.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.Adjunction
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.AngularExists
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.EulerField
import Canon.Lemmas.BorderedFloer.Strips.Compactness.LevelIndex
import Canon.Lemmas.FloerTheory.BorderedPairing.PieceDomain
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Adjunction.Adjunction
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Count.CurveClasses
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Lower.Windings

/-!
# The index of a static curve

The index of an embedded curve is fixed by its source, its chords and the multiplicities near its
two generators.  These lie off the support of the twist, where a static curve and its moving map
have the same windings, so the two indices agree.

## Main results

* `BorderedFloer.Isotopy.TwistedDiagram.IsLowerMap.embeddedIndex_eq`: the two indices agree.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer FloerAnalysis StripCover AlgebraicTopology

noncomputable section

namespace BorderedFloer

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- The index in terms of the Euler characteristic that the adjunction gives. -/
theorem AnalyticBorderedDiagram.embeddedIndex_eq_of_adjunction {H : AnalyticBorderedDiagram Z}
    {W : H.Surface → ℂ} (hW : Strips.IsAngularField H W) {x y : H.Generator}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {n m : H.Surface → ℤ}
    (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a)
    (hxy : IndexAdditivity.HasCornerJumps n x y)
    (hm : ∀ a ∈ x.1 ∪ y.1, H.HasQuadrantSum n a (m a)) {χ : ℤ}
    (h : 2 * Strips.Adjunction.maslovNumber H W n x y = 4 * (χ - H.genus) +
      (∑ᶠ a ∈ x.1, m a) + (∑ᶠ a ∈ y.1, m a) + 2 * twiceIotaSequence ρs) :
    H.embeddedIndex x y n ρs = χ - H.genus +
      2 * (∑ᶠ a ∈ x.1, pointMeasureAt (fun _ : Fin 1 => H.alphaSet)
        (fun _ : Fin 1 => H.betaSet) n a) +
      2 * (∑ᶠ a ∈ y.1, pointMeasureAt (fun _ : Fin 1 => H.alphaSet)
        (fun _ : Fin 1 => H.betaSet) n a) + ρs.length + twiceIotaSequence ρs := by
  have h1 := Strips.Adjunction.maslovNumber_eq_two_mul_eulerMeasure hW hn hxy
  have h2 := congrArg (fun z : ℤ => (z : ℚ)) h
  push_cast at h2
  simp only [AnalyticBorderedDiagram.embeddedIndex,
    finsum_pointMeasureAt hn x fun a ha => hm a (Or.inl ha),
    finsum_pointMeasureAt hn y fun a ha => hm a (Or.inr ha)]
  push_cast
  linarith

namespace Isotopy.TwistedDiagram

variable {H : TwistedDiagram Z}

/-- At a crossing off the support the point measures agree for multiplicities that agree off the
support. -/
theorem pointMeasureAt_lower {p : H.Surface} (hp : p ∈ H.alphaSet ∩ H.betaSet)
    (hs : p ∉ H.twist.support) {n n' : H.Surface → ℤ}
    (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a)
    (hn' : ∀ a ∉ H.lower.alphaSet ∪ H.lower.betaSet,
      ∀ b ∈ connectedComponentIn (H.lower.alphaSet ∪ H.lower.betaSet)ᶜ a, n' b = n' a)
    (he : ∀ a ∈ H.twist.supportᶜ, a ∉ H.alphaSet ∪ H.betaSet → n a = n' a) :
    pointMeasureAt (fun _ : Fin 1 => H.lower.alphaSet) (fun _ : Fin 1 => H.lower.betaSet) n' p =
      pointMeasureAt (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet) n p := by
  obtain ⟨Ψ, hΨ, hax⟩ := FloerTheory.BorderedPairing.exists_straightening
    H.toAnalyticBorderedDiagram hp
  obtain ⟨Ψ', hΨ', hax', hq⟩ := FloerTheory.BorderedPairing.exists_straightening_image
    (OpenPartialHomeomorph.refl H.Surface) mdifferentiableOn_id mdifferentiableOn_id
    (L := H.lower.alphaSet) (U := H.lower.betaSet) H.twist.isClosed_support.isOpen_compl
    (subset_univ _) (fun _ _ => .rfl) (fun a ha => by
      rw [betaSet_lower]
      exact H.twist.bot.mem_image_iff ha) hs hΨ hax
  exact (FloerTheory.BorderedPairing.pointMeasureAt_eq_of_transfer (iUnion_const _) (iUnion_const _)
    (iUnion_const _) (iUnion_const _) hn hn' he
    (CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax)
    (CornerChart.isCrossingChart_onUniv hΨ'.target_eq hΨ'.mem_source hΨ'.map_self hax') hq).symm

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {Pm Pp E : Set X} {u U : X → H.Surface} {v : X → ℂ} {V : Set H.Surface}
  {x' y' : H.lower.Generator}

/-- **The index of a static curve is that of its moving map.** -/
theorem IsLowerMap.embeddedIndex_eq (hl : H.IsLowerMap Pm Pp u v U)
    (h : H.bot.IsCurve J x y ρs Pm Pp E u v) {W : H.Surface → ℂ} (hW : IsAngularField H W)
    (hV : V ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hx : x'.1 = x.1) (hy : y'.1 = y.1) {n n' : H.Surface → ℤ} (hn : H.IsDomain Pm Pp u v n)
    (hn' : H.lower.IsDomain U n') :
    H.lower.embeddedIndex x' y' n' ρs = H.embeddedIndex x y n ρs := by
  have hK : H.lower.IsEmbeddedCurve J x' y' ρs Pm Pp E U v := (hl.isCurve_iff hJ hx hy).1 h
  have hsK := Strips.isSimpleCurve_of_isCurve hK
  have := h.source.1
  have := h.source.2
  obtain ⟨W', hW'⟩ := Strips.Adjunction.exists_isAngularField H.lower
  obtain ⟨hjump', m', hm'⟩ := hsK.exists_quadrantSums hJ hn'
  have e' := AnalyticBorderedDiagram.embeddedIndex_eq_of_adjunction hW' hn'.1 hjump' hm'
    (Strips.Adjunction.adjunction_of_isCurve hK hV hJ hW' hn' hm')
  have hgen : ∀ a ∈ x.1 ∪ y.1, a ∉ H.twist.support := fun a ha => ha.elim
    (fun ha => disjoint_left.1 (isGenerator_lower_iff.1 x'.2).2 (hx ▸ ha))
    fun ha => disjoint_left.1 (isGenerator_lower_iff.1 y'.2).2 (hy ▸ ha)
  obtain ⟨w, hw, hwn⟩ := id hn
  have hd : IsChordDomain H.toAnalyticBorderedDiagram x y n ρs :=
    isChordDomain_of_mem_tautMaps (H := H.bot) hV hJ ⟨hwn, X, _, _, Pm, Pp, E, u, v, h, hw⟩
  have hconst := hd.eq_on_regions
  choose! m hm using fun p (hp : p ∈ H.alphaSet ∩ H.betaSet) =>
    IndexAdditivity.exists_hasQuadrantSum hd.corners hp
  have hm : ∀ a ∈ x.1 ∪ y.1, H.HasQuadrantSum n a (m a) := fun a ha => hm a
    (ha.elim (fun ha => ⟨(x.2.1 ha).1.1, (x.2.1 ha).2⟩) fun ha => ⟨(y.2.1 ha).1.1, (y.2.1 ha).2⟩)
  have e := AnalyticBorderedDiagram.embeddedIndex_eq_of_adjunction hW.toIsAngularField hconst
    hd.corners hm (Adjunction.adjunction_of_isCurve (H := H.bot) h hV hJ
      ⟨hW.toIsAngularField, hW.ne_zero_support⟩ hn hd hm)
  have hnn : ∀ a ∈ H.twist.supportᶜ, a ∉ H.alphaSet ∪ H.betaSet → n a = n' a := by
    intro a hs ha
    obtain ⟨w', hw', -⟩ := hsK.exists_isTautological
    have haK : a ∉ H.lower.alphaSet ∪ H.lower.betaSet := fun h' => ha <| h'.imp id fun hb => by
      rw [betaSet_lower] at hb
      exact (H.twist.bot.mem_image_iff hs).1 hb
    have h1 := Strips.Adjunction.hasWindingAt_domain hsK hw' hJ hn' haK
    exact (hl.hasWindingAt hsK.isStripMap hsK.ncard_bot h.continuous.1
      (fun q hq => hgen _ (hq.imp (fun hq => h.asymptotic.1.2 ▸ mem_image_of_mem u hq)
        fun hq => h.asymptotic.2.2 ▸ mem_image_of_mem u hq)) hw hw' hs
      (fun q hq hqa => (isSimpleCurve_of_isCurve h).notMem_boundary (hqa ▸ ha) hq)
      (hwn a ha)).unique h1
  have hpm : ∀ (z : H.Generator) (z' : H.lower.Generator), z'.1 = z.1 → z.1 ⊆ x.1 ∪ y.1 →
      (∑ᶠ a ∈ z'.1, pointMeasureAt (fun _ : Fin 1 => H.lower.alphaSet)
        (fun _ : Fin 1 => H.lower.betaSet) n' a) = ∑ᶠ a ∈ z.1,
          pointMeasureAt (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet) n a :=
    fun z z' hz hsub => by
      rw [hz]
      exact finsum_mem_congr rfl fun a ha => pointMeasureAt_lower
        ⟨(z.2.1 ha).1.1, (z.2.1 ha).2⟩ (hgen a (hsub ha)) hconst hn'.1 hnn
  rw [e', e, hpm x x' hx subset_union_left, hpm y y' hy subset_union_right]

end Isotopy.TwistedDiagram

end BorderedFloer
