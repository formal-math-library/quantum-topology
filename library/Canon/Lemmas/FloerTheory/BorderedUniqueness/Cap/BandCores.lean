/-
Cores of the two pieces that follow an occupied arc through the neck.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.NeckBands
import Canon.Lemmas.FloerAnalysis.Diag.Regions
import Canon.Lemmas.FloerAnalysis.ISO.BandPeriodicClasses

/-!
# Band cores

For neck bands and an occupied arc `i`, the right band core is the right core with a thin closed
band round the right half of the arc `i`, reaching past its two crossings of the middle of the
neck, and the left band core is the same on the left with the other arc.  They are disjoint for
small widths.  With a translate of the lower circles by a wave, finitely many points off the
cores meet every region that leaves them.

## Main definitions

* `FloerTheory.BorderedUniqueness.Cap.rightBandCore`, `FloerTheory.BorderedUniqueness.Cap.leftBandCore`

## Main results

* `FloerTheory.BorderedUniqueness.Cap.exists_disjoint_bandCores`: they are disjoint.
* `FloerTheory.BorderedUniqueness.Cap.exists_finite_meets_of_crosses`: finitely many points meet
  the regions of crossing families that leave a closed set.
* `FloerTheory.BorderedUniqueness.Cap.exists_finite_bandMarks`: the marks outside the band cores.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Metric Function HeegaardFloer FloerAnalysis Manifold3 BorderedFloer BorderedFloer.Gluing

noncomputable section

namespace FloerTheory.BorderedUniqueness.Cap

/-- Finitely many points off a closed set `R` and off a thin set `X` meet every region of two
crossing families and a closed set inside `R` that leaves the interior of `R`. -/
theorem exists_finite_meets_of_crosses {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [CompactSpace S] {d e : ℕ} {a : Fin d → Circle → S} {b : Fin e → Circle → S}
    (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b)
    (hab : ∀ i j s t, a i s = b j t → (conj (velocity (a i) s) * velocity (b j) t).im ≠ 0)
    {E R X : Set S} (hE : IsClosed E) (hR : IsClosed R) (hER : E ⊆ interior R)
    (hX : Dense Xᶜ) :
    ∃ Q : Set S, Q.Finite ∧
      Disjoint Q (R ∪ X ∪ ((⋃ i, range (a i)) ∪ (⋃ j, range (b j)) ∪ E)) ∧
      ∀ p ∉ ((⋃ i, range (a i)) ∪ (⋃ j, range (b j)) ∪ E), p ∉ interior R →
        ∃ z ∈ Q, z ∈ connectedComponentIn
          ((⋃ i, range (a i)) ∪ (⋃ j, range (b j)) ∪ E)ᶜ p := by
  classical
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  set C := (⋃ i, range (a i)) ∪ (⋃ j, range (b j)) ∪ E with hC
  have hclosed : ∀ {m : ℕ} {c : Fin m → Circle → S}, CurveFamily.IsCurveFamily c →
      IsClosed (⋃ j, range (c j)) := fun hc =>
    isClosed_iUnion_of_finite fun j => (isCompact_range (hc.continuous j)).isClosed
  have hCc : IsClosed C := ((hclosed ha).union (hclosed hb)).union hE
  have hloc : ∀ p : ((interior R)ᶜ : Set S), ∃ U ∈ 𝓝 (p : S), ∃ P : Bool × Bool → Set S,
      (∀ σ, IsPreconnected (P σ) ∧ P σ ⊆ Cᶜ) ∧ U \ C ⊆ ⋃ σ, P σ := fun p => by
    refine Diag.exists_preconnected_cover_of_eventually ha hb hab ?_
    filter_upwards [hE.isOpen_compl.mem_nhds fun h => p.2 (hER h)] with x hx hxC
    exact hxC.resolve_right hx
  choose U hU P hP hcov using hloc
  obtain ⟨s, hs⟩ := (isOpen_interior (s := R)).isClosed_compl.isCompact.elim_finite_subcover
    (fun p => interior (U p)) (fun _ => isOpen_interior)
    fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, mem_interior_iff_mem_nhds.2 (hU ⟨p, hp⟩)⟩
  -- one point off `R` in every piece that has such a point in its region
  set pick : ((interior R)ᶜ : Set S) × (Bool × Bool) → Set S := fun k =>
    if h : ∃ z, z ∉ R ∪ X ∧ z ∉ C ∧ ∀ y ∈ P k.1 k.2, z ∈ connectedComponentIn Cᶜ y then {h.choose}
    else ∅ with hpick
  refine ⟨⋃ k ∈ s ×ˢ (Finset.univ : Finset (Bool × Bool)), pick k,
    (Finset.finite_toSet _).biUnion fun k _ => ?_, ?_, fun p hpC hpR => ?_⟩
  · simp only [hpick]
    split_ifs <;> simp
  · refine disjoint_iUnion₂_left.2 fun k _ => ?_
    simp only [hpick]
    split_ifs with h
    · exact disjoint_singleton_left.2 fun hh => hh.elim h.choose_spec.1 h.choose_spec.2.1
    · exact empty_disjoint _
  obtain ⟨q, hq, hpU⟩ := mem_iUnion₂.1 (hs hpR)
  obtain ⟨σ, hpσ⟩ := mem_iUnion.1 (hcov q ⟨interior_subset hpU, hpC⟩)
  have hopen : IsOpen (connectedComponentIn Cᶜ p ∩ Rᶜ) :=
    hCc.isOpen_compl.connectedComponentIn.inter hR.isOpen_compl
  obtain ⟨z, ⟨hz, hzR⟩, hzX⟩ := hX.inter_open_nonempty _ hopen
    (mem_closure_iff.1 (by rw [closure_compl]; exact hpR) _ hCc.isOpen_compl.connectedComponentIn
      (mem_connectedComponentIn hpC))
  have hsame : ∀ y ∈ P q σ, connectedComponentIn Cᶜ y = connectedComponentIn Cᶜ p :=
    fun y hy => connectedComponentIn_eq
      (((hP q σ).1).subset_connectedComponentIn hy (hP q σ).2 hpσ)
  have h : ∃ z, z ∉ R ∪ X ∧ z ∉ C ∧ ∀ y ∈ P q σ, z ∈ connectedComponentIn Cᶜ y :=
    ⟨z, not_or.2 ⟨hzR, hzX⟩, connectedComponentIn_subset _ _ hz,
      fun y hy => (hsame y hy).symm ▸ hz⟩
  exact ⟨_, mem_iUnion₂.2 ⟨(q, σ), by simp [hq], by simp only [hpick, dif_pos h]; rfl⟩,
    h.choose_spec.2.2 p hpσ⟩

variable {W : PointedMatchedCircle 1} (L : AnalyticBorderedDiagram W.reverse)
  (H : AnalyticBorderedDiagram W) {K : Set (GluedSurface L H)}
  {G : Fin (L.genus + H.genus) → ℝ × ℝ → GluedSurface L H}

variable (G) in
/-- The right core with the band of width `δ` round the right half of the arc `i`, lengthened by
`ε` at both ends. -/
def rightBandCore (i : Fin 2) (ε δ : ℝ) : Set (GluedSurface L H) :=
  rightCore L H ∪ G (arcPlace L H i) '' (Icc (π - ε) (2 * π + ε) ×ˢ Icc (-δ) δ)

variable (G) in
/-- The left core with the band round the left half of the other arc. -/
def leftBandCore (i : Fin 2) (ε δ : ℝ) : Set (GluedSurface L H) :=
  leftCore L H ∪ G (arcPlace L H (Fin.rev i)) '' (Icc (-ε) (π + ε) ×ˢ Icc (-δ) δ)

namespace IsNeckBands

variable {L H} (hG : IsNeckBands L H K G) (i : Fin 2)

include hG

/-- The right band core is compact. -/
theorem isCompact_rightBandCore (ε δ : ℝ) : IsCompact (rightBandCore L H G i ε δ) :=
  (isSplitPiece_cappedBased L H i).isCompact.union
    ((isCompact_Icc.prod isCompact_Icc).image (hG.bands.isBand _).contMDiff.continuous)

/-- The left band core is compact. -/
theorem isCompact_leftBandCore (ε δ : ℝ) : IsCompact (leftBandCore L H G i ε δ) :=
  (isSplitPiece_cappedBased L H i).isCompact_left.union
    ((isCompact_Icc.prod isCompact_Icc).image (hG.bands.isBand _).contMDiff.continuous)

/-- The right half of an arc misses the left core. -/
theorem notMem_leftCore {s : ℝ} (hs : s ∈ Icc π (2 * π)) (l : Fin (2 * 1)) :
    G (arcPlace L H l) (s, 0) ∉ leftCore L H := by
  have hsub : leftCore L H ⊆ leftPart L H := image_mono fun x hx =>
    notMem_disc_of_ball (show (1 / 4 : ℝ) < 1 / 3 by norm_num) hx
  refine fun h => ?_
  obtain ⟨q, -, h0, hπ⟩ := hG.crossing l
  rcases hs.1.eq_or_lt with rfl | h1
  · exact (neckPoint_notMem_parts L H _).1 (hsub (hπ ▸ h))
  rcases hs.2.eq_or_lt with rfl | h2
  · have hp := (hG.bands.isBand (arcPlace L H l)).periodic 0 0
    rw [zero_add] at hp
    exact (neckPoint_notMem_parts L H _).1 (hsub (h0 ▸ hp ▸ h))
  · exact disjoint_left.1 (disjoint_leftPart_rightPart L H) (hsub h)
      (hG.mem_rightPart l s ⟨h1, h2⟩)

/-- The left half of an arc misses the right core. -/
theorem notMem_rightCore {s : ℝ} (hs : s ∈ Icc 0 π) (l : Fin (2 * 1)) :
    G (arcPlace L H l) (s, 0) ∉ rightCore L H := by
  have hsub : rightCore L H ⊆ rightPart L H := image_mono fun x hx =>
    notMem_disc_of_ball (show (1 / 4 : ℝ) < 1 / 3 by norm_num) hx
  refine fun h => ?_
  obtain ⟨q, -, h0, hπ⟩ := hG.crossing l
  rcases hs.1.eq_or_lt with rfl | h1
  · exact (neckPoint_notMem_parts L H _).2 (hsub (h0 ▸ h))
  rcases hs.2.eq_or_lt with rfl | h2
  · exact (neckPoint_notMem_parts L H _).2 (hsub (hπ ▸ h))
  · exact disjoint_left.1 (disjoint_leftPart_rightPart L H)
      (hG.mem_leftPart l s ⟨h1, h2⟩) (hsub h)

/-- A closed set that misses part of a core misses a rectangle round it. -/
private theorem exists_rectangle (k : Fin (L.genus + H.genus)) {C : Set (GluedSurface L H)}
    (hC : IsClosed C) {a b : ℝ} (hab : a ≤ b) (h : ∀ s ∈ Icc a b, G k (s, 0) ∉ C) :
    ∃ r > 0, ∀ s t : ℝ, a - r ≤ s → s ≤ b + r → |t| ≤ r → G k (s, t) ∉ C := by
  obtain ⟨r, hr, hsub⟩ :=
    (isCompact_Icc.prod (isCompact_singleton (x := (0 : ℝ)))).exists_thickening_subset_open
      (hC.isOpen_compl.preimage (hG.bands.isBand k).contMDiff.continuous)
      (show Icc a b ×ˢ {(0 : ℝ)} ⊆ G k ⁻¹' Cᶜ from fun p hp => by
        obtain ⟨hp1, hp2⟩ := hp
        rw [show p = (p.1, (0 : ℝ)) from Prod.ext rfl hp2]
        exact h _ hp1)
  refine ⟨r / 2, half_pos hr, fun s t h1 h2 h3 => ?_⟩
  refine hsub (mem_thickening_iff.2 ⟨(max a (min s b), 0), ⟨⟨le_max_left _ _,
    max_le hab (min_le_right _ _)⟩, rfl⟩, ?_⟩)
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
  refine max_lt (lt_of_le_of_lt ?_ (half_lt_self hr)) (h3.trans_lt (half_lt_self hr))
  rw [abs_le]
  rcases le_total s a with h4 | h4
  · rw [min_eq_left (h4.trans hab), max_eq_left h4]
    constructor <;> linarith
  rcases le_total s b with h5 | h5
  · rw [min_eq_left h5, max_eq_right h4]
    constructor <;> linarith
  · rw [min_eq_right h5, max_eq_right hab]
    constructor <;> linarith

/-- **The band cores are disjoint** for small widths. -/
theorem exists_disjoint_bandCores :
    ∃ r > 0, ∀ ε δ : ℝ, ε ≤ r → δ ≤ r →
      Disjoint (rightBandCore L H G i ε δ) (leftBandCore L H G i ε δ) := by
  have hP := isSplitPiece_cappedBased L H i
  obtain ⟨r₁, hr₁, h₁⟩ := exists_rectangle hG (arcPlace L H i) hP.isCompact_left.isClosed
    (by linarith [Real.pi_pos] : π ≤ 2 * π) fun s hs => hG.notMem_leftCore hs i
  obtain ⟨r₂, hr₂, h₂⟩ := exists_rectangle hG (arcPlace L H (Fin.rev i)) hP.isCompact.isClosed
    Real.pi_pos.le fun s hs => hG.notMem_rightCore hs (Fin.rev i)
  refine ⟨min (min r₁ r₂) (1 / 2), by positivity, fun ε δ hε hδ => ?_⟩
  have hne : arcPlace L H i ≠ arcPlace L H (Fin.rev i) :=
    (arcPlace_injective L H).ne fun he => by
      have := congrArg Fin.val he
      simp only [Fin.val_rev] at this
      omega
  simp only [le_min_iff] at hε hδ
  have hδ1 : ∀ t ∈ Icc (-δ) δ, |t| ≤ δ := fun t ht => abs_le.2 ht
  refine disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨?_, ?_⟩, disjoint_union_right.2 ⟨?_, ?_⟩⟩
  · exact hP.disjoint.mono_left (hP.subset_source.trans_eq rfl)
  · refine disjoint_right.2 ?_
    rintro _ ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
    exact h₂ s t (by linarith [hs.1]) (by linarith [hs.2]) ((hδ1 t ht).trans hδ.1.2)
  · refine disjoint_left.2 ?_
    rintro _ ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
    exact h₁ s t (by linarith [hs.1]) (by linarith [hs.2]) ((hδ1 t ht).trans hδ.1.1)
  · refine disjoint_left.2 ?_
    rintro _ ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩ ⟨⟨s', t'⟩, ⟨-, ht'⟩, he⟩
    exact hne (hG.bands.eq_of_apply_eq _ _ (s, t) (s', t')
      ((hδ1 t ht).trans_lt (by linarith [hδ.2])) ((hδ1 t' ht').trans_lt (by linarith [hδ.2]))
      he.symm)

/-- An inner point of the rectangle is in the interior of the right band core. -/
theorem mem_interior_rightBandCore {ε δ s t : ℝ} (hs : s ∈ Ioo (π - ε) (2 * π + ε))
    (ht : |t| < δ) (hδ : δ ≤ 1) :
    G (arcPlace L H i) (s, t) ∈ interior (rightBandCore L H G i ε δ) := by
  refine interior_maximal ?_ (hG.bands.isBandSystem.isOpen_image (arcPlace L H i)
    (Ioo (π - ε) (2 * π + ε) ×ˢ Ioo (-δ) δ) (isOpen_Ioo.prod isOpen_Ioo) fun p hp =>
      ⟨mem_univ _, Ioo_subset_Ioo (by linarith) hδ hp.2⟩) ⟨_, ⟨hs, abs_lt.1 ht⟩, rfl⟩
  exact (image_mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)).trans subset_union_right

/-- An inner point of the rectangle is in the interior of the left band core. -/
theorem mem_interior_leftBandCore {ε δ s t : ℝ} (hs : s ∈ Ioo (-ε) (π + ε))
    (ht : |t| < δ) (hδ : δ ≤ 1) :
    G (arcPlace L H (Fin.rev i)) (s, t) ∈ interior (leftBandCore L H G i ε δ) := by
  refine interior_maximal ?_ (hG.bands.isBandSystem.isOpen_image (arcPlace L H (Fin.rev i))
    (Ioo (-ε) (π + ε) ×ˢ Ioo (-δ) δ) (isOpen_Ioo.prod isOpen_Ioo) fun p hp =>
      ⟨mem_univ _, Ioo_subset_Ioo (by linarith) hδ hp.2⟩) ⟨_, ⟨hs, abs_lt.1 ht⟩, rfl⟩
  exact (image_mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)).trans subset_union_right

/-- The unchanged circles are the waves of zero. -/
theorem iUnion_range_bandCurve_zero :
    (⋃ k, range (Isotopy.bandCurve G 0 k)) = circleSet (lowerCircle L H) := by
  simp only [hG.bands.range_bandCurve_zero, hG.core]
  exact (lowerIndex L H).surjective.iUnion_comp fun a => range (lowerCircle L H a)

omit hG in
/-- The glued upper circles are inside the band cores. -/
theorem upper_subset_interior (i : Fin 2) (ε δ : ℝ) :
    circleSet (upperCircle L H) ⊆
      interior (rightBandCore L H G i ε δ ∪ leftBandCore L H G i ε δ) := by
  have hP := isSplitPiece_cappedBased L H i
  refine iUnion_subset fun a => ?_
  rcases a with a | a
  · refine (upper_pieceUpper L H (.inl a)).symm ▸ (hP.upper_left a).trans
      (interior_mono (subset_union_left.trans subset_union_right))
  · exact (hP.upper_subset a).trans (interior_mono (subset_union_left.trans subset_union_left))

/-- **The marks outside the band cores.**  For a wave `v` finitely many points off the two band
cores, off a thin set and off the three families meet every region of the lower circles, their
translate and the upper circles that leaves the interior of the cores. -/
theorem exists_finite_bandMarks {v : ℝ × ℝ} (hv : |v.1| + |v.2| < 1) (hne : v ≠ 0) (ε δ : ℝ)
    {X : Set (GluedSurface L H)} (hX : Dense Xᶜ) :
    let R := rightBandCore L H G i ε δ ∪ leftBandCore L H G i ε δ
    let C := circleSet (lowerCircle L H) ∪ circleSet (Isotopy.bandCurve G v) ∪
      circleSet (upperCircle L H)
    ∃ Q : Set (GluedSurface L H), Q.Finite ∧ Disjoint Q (R ∪ X ∪ C) ∧
      ∀ p ∉ C, p ∉ interior R → ∃ z ∈ Q, z ∈ connectedComponentIn Cᶜ p := by
  intro R C
  have : CompactSpace (GluedSurface L H) := (isOfType_gluedSurface L H).compactSpace
  have h0 : |(0 : ℝ × ℝ).1| + |(0 : ℝ × ℝ).2| < 1 := by simp
  have hup : IsClosed (circleSet (upperCircle L H)) := isClosed_iUnion_of_finite fun a =>
    (isCompact_range ((upperCircle_spec L H).1 a).isEmbedding.continuous).isClosed
  have h := exists_finite_meets_of_crosses (hG.bands.isCurveFamily_bandCurve h0)
    (hG.bands.isCurveFamily_bandCurve hv)
    ((hG.bands.isTransverse_waveGraph h0 hv hne.symm).velocity_circleDescent
      (hG.bands.isCircleSystem_waveGraph h0) (hG.bands.isCircleSystem_waveGraph hv))
    hup ((hG.isCompact_rightBandCore i ε δ).union (hG.isCompact_leftBandCore i ε δ)).isClosed
    (upper_subset_interior (G := G) i ε δ) hX
  rwa [hG.iUnion_range_bandCurve_zero] at h

end IsNeckBands

end FloerTheory.BorderedUniqueness.Cap

end
