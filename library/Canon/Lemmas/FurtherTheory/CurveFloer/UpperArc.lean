/-
Regions cut off the closed half plane by one arc.
-/
import Canon.Lemmas.FloerAnalysis.CPT.PlanarCurl
import Canon.Lemmas.Jordan.ArcChain
import Canon.Lemmas.Jordan.Subdivision
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Regions under arcs of the half plane

An arc of the closed upper half plane with both ends on the axis bounds, with the interval between
its ends, a compact region.  A connected subset of the half plane that avoids the arc lies in the
region or outside it, and the region lies in every closed convex set containing the arc.

## Main definitions

* `FurtherTheory.CurveFloer.IsUpperArc`: pieces of smooth curves that are such arcs.
* `FurtherTheory.CurveFloer.IsArcRegion`: the region under an arc.

## Main results

* `FurtherTheory.CurveFloer.IsUpperArc.isArcRegion`: the region exists.
* `FurtherTheory.CurveFloer.IsArcRegion.subset_of_convex`: it lies in the closed convex sets
  around the arc.
-/

open Complex Set Filter Metric Jordan
open scoped Topology ContDiff

noncomputable section

namespace FurtherTheory.CurveFloer

/-- The closed upper half plane. -/
abbrev closedUpper : Set ℂ := {z | 0 ≤ z.im}

/-- A point of an interval is an end or lies inside. -/
theorem eq_or_eq_or_mem_uIoo {a b τ : ℝ} (h : τ ∈ uIcc a b) : τ = a ∨ τ = b ∨ τ ∈ uIoo a b := by
  rcases le_total a b with hab | hab
  · rw [uIcc_of_le hab] at h
    rw [uIoo_of_le hab]
    rcases h.1.eq_or_lt with h1 | h1
    · exact .inl h1.symm
    · rcases h.2.eq_or_lt with h2 | h2
      · exact .inr (.inl h2)
      · exact .inr (.inr ⟨h1, h2⟩)
  · rw [uIcc_of_ge hab] at h
    rw [uIoo_of_ge hab]
    rcases h.1.eq_or_lt with h1 | h1
    · exact .inr (.inl h1.symm)
    · rcases h.2.eq_or_lt with h2 | h2
      · exact .inl h2
      · exact .inr (.inr ⟨h1, h2⟩)

/-- The piece of the curve `u` between the times `s` and `t` is an arc of the closed upper half
plane: it is smoothly embedded and above the axis except for its ends, where it crosses the
axis. -/
structure IsUpperArc (u : ℝ → ℂ) (s t : ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ u
  injOn : InjOn u (uIcc s t)
  deriv_ne : ∀ τ ∈ uIcc s t, deriv u τ ≠ 0
  im_pos : ∀ τ ∈ uIoo s t, 0 < (u τ).im
  ne : s ≠ t
  start_im : (u s).im = 0
  end_im : (u t).im = 0
  start_transverse : (deriv u s).im ≠ 0
  end_transverse : (deriv u t).im ≠ 0

/-- The region `R` is the one that the arc `A` with ends `a` and `b` cuts off the closed upper half
plane: it is compact, contains the arc, meets the axis in the interval between the ends, is open in
the half plane away from the arc, and no connected subset of the half plane off the arc leaves
it. -/
structure IsArcRegion (A : Set ℂ) (a b : ℝ) (R : Set ℂ) : Prop where
  isCompact : IsCompact R
  subset_closedUpper : R ⊆ closedUpper
  mem_axis : ∀ z : ℂ, z.im = 0 → (z ∈ R ↔ z.re ∈ uIcc a b)
  subset : A ⊆ R
  mem_nhds : ∀ z ∈ R, z ∉ A → R ∈ 𝓝[closedUpper] z
  subset_of_isPreconnected : ∀ S, IsPreconnected S → S ⊆ closedUpper →
    Disjoint S A → (S ∩ R).Nonempty → S ⊆ R

/-- The closed curve formed by an arc and the interval between its ends. -/
def upperCurve (u : ℝ → ℂ) (s t : ℝ) : Set ℂ := u '' uIcc s t ∪ segment ℝ (u t) (u s)

/-- The points of the segment between two points of the axis. -/
theorem mem_segment_iff {p q z : ℂ} (hp : p.im = 0) (hq : q.im = 0) :
    z ∈ segment ℝ p q ↔ z.im = 0 ∧ z.re ∈ uIcc p.re q.re := by
  rw [← segment_eq_uIcc]
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    exact ⟨by simp [hp, hq], a, b, ha, hb, hab, by simp⟩
  · rintro ⟨hz, a, b, ha, hb, hab, h⟩
    exact ⟨a, b, ha, hb, hab, Complex.ext (by simpa using h) (by simp [hp, hq, hz])⟩

namespace IsUpperArc

variable {u : ℝ → ℂ} {s t : ℝ}

/-- The arc run backwards. -/
theorem symm (hu : IsUpperArc u s t) : IsUpperArc u t s :=
  ⟨hu.contDiff, uIcc_comm s t ▸ hu.injOn, uIcc_comm s t ▸ hu.deriv_ne, uIoo_comm s t ▸ hu.im_pos,
    hu.ne.symm, hu.end_im, hu.start_im, hu.end_transverse, hu.start_transverse⟩

/-- The ends of an arc are different. -/
theorem apply_ne (hu : IsUpperArc u s t) : u s ≠ u t := fun h =>
  hu.ne (hu.injOn left_mem_uIcc right_mem_uIcc h)

/-- Only the ends of the arc are on the axis. -/
theorem eq_or_eq_of_im (hu : IsUpperArc u s t) {z : ℂ} (hz : z ∈ u '' uIcc s t) (h0 : z.im = 0) :
    z = u s ∨ z = u t := by
  obtain ⟨τ, hτ, rfl⟩ := hz
  rcases eq_or_eq_or_mem_uIoo hτ with rfl | rfl | hi
  exacts [.inl rfl, .inr rfl, absurd h0 (hu.im_pos τ hi).ne']

/-- The arc lies in the closed half plane. -/
theorem image_subset_closedUpper (hu : IsUpperArc u s t) : u '' uIcc s t ⊆ closedUpper := by
  rintro _ ⟨τ, hτ, rfl⟩
  rcases eq_or_eq_or_mem_uIoo hτ with rfl | rfl | hi
  exacts [hu.start_im.ge, hu.end_im.ge, (hu.im_pos τ hi).le]

/-- The arc and the interval form a Jordan curve. -/
theorem isJordanCurve (hu : IsUpperArc u s t) : IsJordanCurve (upperCurve u s t) := by
  have harc : IsArc (u '' uIcc s t) (u s) (u t) := by
    rcases hu.ne.lt_or_gt with h | h
    · have := IsArc.of_Icc h hu.contDiff.continuous.continuousOn (uIcc_of_lt h ▸ hu.injOn)
      rwa [uIcc_of_lt h]
    · have := IsArc.of_Icc h hu.contDiff.continuous.continuousOn (uIcc_of_gt h ▸ hu.injOn)
      rw [uIcc_of_gt h]
      exact this.symm
  refine harc.isJordanCurve_union (isArc_segment hu.apply_ne.symm) ?_
  ext z
  constructor
  · rintro ⟨h1, h2⟩
    exact hu.eq_or_eq_of_im h1 ((mem_segment_iff hu.end_im hu.start_im).1 h2).1
  · rintro (rfl | rfl)
    · exact ⟨mem_image_of_mem u left_mem_uIcc, right_mem_segment ℝ _ _⟩
    · exact ⟨mem_image_of_mem u right_mem_uIcc, left_mem_segment ℝ _ _⟩

/-- The closed curve lies in the closed half plane. -/
theorem upperCurve_subset (hu : IsUpperArc u s t) : upperCurve u s t ⊆ closedUpper :=
  union_subset hu.image_subset_closedUpper fun _ hz =>
    ((mem_segment_iff hu.end_im hu.start_im).1 hz).1.ge

/-- The part of the closed lower half plane off the closed curve is outside. -/
theorem mem_outside (hu : IsUpperArc u s t) {z : ℂ} (hz : z.im ≤ 0) (hzJ : z ∉ upperCurve u s t) :
    z ∈ outside (upperCurve u s t) := by
  set J := upperCurve u s t
  have hlow : Convex ℝ {w : ℂ | w.im < 0} :=
    convex_halfSpace_lt (f := fun w : ℂ => w.im) ⟨fun _ _ => by simp, fun _ _ => by simp⟩ 0
  -- a point of the open half plane far away
  obtain ⟨r, hr⟩ := hu.isJordanCurve.isCompact.isBounded.subset_closedBall (0 : ℂ)
  have hfar : (-((|r| + 1 : ℝ) : ℂ) * I) ∈ outside J := compl_closedBall_subset_outside hr (by
    rw [mem_compl_iff, mem_closedBall_zero_iff, norm_mul, norm_neg, norm_real, norm_I, mul_one,
      Real.norm_eq_abs, abs_of_pos (by positivity), not_le]
    linarith [le_abs_self r])
  have hpre : IsPreconnected (insert z {w : ℂ | w.im < 0}) :=
    hlow.isPreconnected.subset_closure (subset_insert _ _) (insert_subset
      (by rw [closure_setOfPred_im_lt]; exact hz) subset_closure)
  refine subset_outside_of_isPreconnected hpre ?_ (.inr ?_) hfar (mem_insert _ _)
  · rw [disjoint_left]
    rintro w (rfl | hw) hwJ
    · exact hzJ hwJ
    · exact absurd (show 0 ≤ w.im from hu.upperCurve_subset hwJ) (not_le.2 hw)
  · simp only [mem_ofPred_eq, neg_mul, neg_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re,
      mul_zero, add_zero, neg_lt_zero]
    positivity

/-- The inside of the closed curve lies above the axis. -/
theorem im_pos_of_mem_inside (hu : IsUpperArc u s t) {z : ℂ}
    (hz : z ∈ inside (upperCurve u s t)) : 0 < z.im := by
  by_contra h
  exact disjoint_left.1 (disjoint_inside_outside _) hz
    (hu.mem_outside (not_lt.1 h) (disjoint_left.1 (disjoint_inside _) hz))

/-- **Every arc of the half plane cuts off a region.** -/
theorem isArcRegion (hu : IsUpperArc u s t) :
    IsArcRegion (u '' uIcc s t) (u s).re (u t).re (cell (upperCurve u s t)) := by
  set J := upperCurve u s t with hJdef
  have hJ : IsJordanCurve J := hu.isJordanCurve
  have hsub : cell J ⊆ closedUpper := union_subset (fun z hz => (hu.im_pos_of_mem_inside hz).le)
    hu.upperCurve_subset
  have hacl : IsClosed (u '' uIcc s t) :=
    (isCompact_uIcc.image hu.contDiff.continuous).isClosed
  have hnhds : ∀ z ∈ cell J, z ∉ u '' uIcc s t → cell J ∈ 𝓝[closedUpper] z := fun z hz hzA => by
    rcases hz with hz | hz
    · exact nhdsWithin_le_nhds (mem_of_superset (hJ.isOpen_inside.mem_nhds hz)
        (inside_subset_cell J))
    have hz0 : z.im = 0 := ((mem_segment_iff hu.end_im hu.start_im).1 (hz.resolve_left hzA)).1
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hacl.isOpen_compl z hzA
    have hup : Convex ℝ {w : ℂ | 0 < w.im} :=
      convex_halfSpace_gt (f := fun w : ℂ => w.im) ⟨fun _ _ => by simp, fun _ _ => by simp⟩ 0
    have hdis : Disjoint (ball z r ∩ {w : ℂ | 0 < w.im}) J := disjoint_left.2 fun w hw hwJ => by
      rcases hwJ with hwJ | hwJ
      · exact hball hw.1 hwJ
      · exact absurd ((mem_segment_iff hu.end_im hu.start_im).1 hwJ).1 hw.2.ne'
    -- the half disc contains points inside
    obtain ⟨w, hwi, hwb⟩ : ∃ w, w ∈ inside J ∧ w ∈ ball z r :=
      ((mem_closure_iff_frequently.1 (frontier_subset_closure (hJ.frontier_inside.symm ▸ hz))
        ).and_eventually (ball_mem_nhds z hr)).exists
    have hin : ball z r ∩ {w : ℂ | 0 < w.im} ⊆ inside J := subset_inside_of_isPreconnected
      ((convex_ball z r).inter hup).isPreconnected hdis ⟨hwb, hu.im_pos_of_mem_inside hwi⟩ hwi
    refine mem_nhdsWithin.2 ⟨ball z r, isOpen_ball, mem_ball_self hr, fun v hv => ?_⟩
    rw [hJ.cell_eq_closure]
    refine closure_mono hin (isOpen_ball.inter_closure ⟨hv.1, ?_⟩)
    rw [closure_setOfPred_lt_im]
    exact hv.2
  refine ⟨hJ.isCompact_cell, hsub, fun z hz => ⟨fun h => ?_, fun h => ?_⟩,
    fun z hz => .inr (.inl hz), hnhds, fun S hS hSup hSA hne => ?_⟩
  · rcases h with h | h | h
    · exact absurd hz (hu.im_pos_of_mem_inside h).ne'
    · rcases hu.eq_or_eq_of_im h hz with rfl | rfl
      exacts [left_mem_uIcc, right_mem_uIcc]
    · rw [uIcc_comm]
      exact ((mem_segment_iff hu.end_im hu.start_im).1 h).2
  · rw [uIcc_comm] at h
    exact .inr (.inr ((mem_segment_iff hu.end_im hu.start_im).2 ⟨hz, h⟩))
  · have := isPreconnected_iff_preconnectedSpace.1 hS
    have hcl : IsClopen ((↑) ⁻¹' cell J : Set S) :=
      ⟨hJ.isCompact_cell.isClosed.preimage continuous_subtype_val,
        isOpen_iff_mem_nhds.2 fun x hx => by
        rw [preimage_coe_mem_nhds_subtype]
        exact nhdsWithin_mono _ hSup (hnhds x hx (disjoint_left.1 hSA x.2))⟩
    obtain ⟨x, hxS, hx⟩ := hne
    have huniv := hcl.eq_univ ⟨⟨x, hxS⟩, hx⟩
    exact fun y hy => huniv.symm.subset (mem_univ (⟨y, hy⟩ : S))

end IsUpperArc

namespace IsArcRegion

variable {A R : Set ℂ} {a b : ℝ}

/-- The region under an arc lies in each closed convex set that contains the arc. -/
theorem subset_of_convex (hR : IsArcRegion A a b R) (h0 : ∃ z ∈ A, z.im = 0) {C : Set ℂ}
    (hC : Convex ℝ C) (hCcl : IsClosed C) (hAC : A ⊆ C) : R ⊆ C := by
  intro z hz
  by_contra hzn
  obtain ⟨φ, t, hlt, htz⟩ := geometric_hahn_banach_closed_point hC hCcl hzn
  have hsub : ∀ y ∈ C, φ y < φ z := fun y hy => (hlt y hy).trans htz
  -- some direction of the closed half plane increases `φ`
  obtain ⟨w, hwi, hwφ⟩ : ∃ w : ℂ, 0 ≤ w.im ∧ 0 < φ w := by
    by_contra! hneg
    have h1r : φ 1 ≤ 0 := hneg 1 (by simp)
    have h1l : φ (-1) ≤ 0 := hneg (-1) (by simp)
    have hI : φ I ≤ 0 := hneg I (by simp)
    rw [map_neg] at h1l
    obtain ⟨v, hvA, hv0⟩ := h0
    have hφ : ∀ y : ℂ, φ y = y.im * φ I := fun y => by
      rw [FloerAnalysis.CPT.apply_eq_re_im φ y, show φ 1 = 0 by linarith]
      simp
    have := hsub _ (hAC hvA)
    rw [hφ, hφ z, hv0, zero_mul] at this
    exact absurd this (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (hR.subset_closedUpper hz) hI))
  have hray : IsPreconnected ((fun r : ℝ => z + r • w) '' Ici 0) :=
    isPreconnected_Ici.image _ (by fun_prop)
  have hrayup : (fun r : ℝ => z + r • w) '' Ici 0 ⊆ closedUpper := by
    rintro _ ⟨r, hr, rfl⟩
    have : 0 ≤ r * w.im := mul_nonneg hr hwi
    have hz0 : 0 ≤ z.im := hR.subset_closedUpper hz
    show 0 ≤ (z + r • w).im
    simp only [add_im, smul_im, smul_eq_mul]
    linarith
  have hdis : Disjoint ((fun r : ℝ => z + r • w) '' Ici 0) A := by
    rw [disjoint_left]
    rintro _ ⟨r, hr, rfl⟩ hmem
    have := hsub _ (hAC hmem)
    simp only [map_add, map_smul, smul_eq_mul] at this
    nlinarith [mem_Ici.1 hr]
  have hin := hR.subset_of_isPreconnected _ hray hrayup hdis
    ⟨z, ⟨0, self_mem_Ici, by simp⟩, hz⟩
  obtain ⟨B, hB⟩ := hR.isCompact.bddAbove_image φ.continuous.continuousOn
  obtain ⟨r, hr0, hrB⟩ : ∃ r : ℝ, 0 ≤ r ∧ B < φ z + r * φ w := by
    refine ⟨(|B - φ z| + 1) / φ w, by positivity, ?_⟩
    rw [div_mul_cancel₀ _ hwφ.ne']
    linarith [le_abs_self (B - φ z)]
  have := hB (mem_image_of_mem φ (hin ⟨r, hr0, rfl⟩))
  simp only [map_add, map_smul, smul_eq_mul] at this
  linarith

variable {v : ℝ → ℂ} {p q : ℝ}

/-- An arc that avoids the arc of a region and starts over its interval lies in the region. -/
theorem arc_subset (hR : IsArcRegion A a b R) (hv : IsUpperArc v p q)
    (hdis : Disjoint (v '' uIcc p q) A) (hin : (v p).re ∈ uIcc a b) : v '' uIcc p q ⊆ R :=
  hR.subset_of_isPreconnected _ (isPreconnected_uIcc.image v hv.contDiff.continuous.continuousOn)
    hv.image_subset_closedUpper hdis
    ⟨v p, mem_image_of_mem v left_mem_uIcc, (hR.mem_axis _ hv.start_im).2 hin⟩

/-- An arc that avoids the arc of a region and starts off its interval avoids the region. -/
theorem arc_disjoint (hR : IsArcRegion A a b R) (hv : IsUpperArc v p q)
    (hdis : Disjoint (v '' uIcc p q) A) (hout : (v p).re ∉ uIcc a b) :
    Disjoint (v '' uIcc p q) R := by
  rw [disjoint_left]
  intro z hz hzR
  exact hout ((hR.mem_axis _ hv.start_im).1 (hR.subset_of_isPreconnected _
    (isPreconnected_uIcc.image v hv.contDiff.continuous.continuousOn) hv.image_subset_closedUpper
    hdis ⟨z, hz, hzR⟩ (mem_image_of_mem v left_mem_uIcc)))

end IsArcRegion

/-- A smooth injective curve of the plane with velocity nowhere zero that crosses the axis
transversally. -/
structure IsTransverseLine (ℓ : ℝ → ℂ) : Prop where
  contDiff : ContDiff ℝ ∞ ℓ
  injective : Function.Injective ℓ
  deriv_ne : ∀ t, deriv ℓ t ≠ 0
  transverse : ∀ t, (ℓ t).im = 0 → (deriv ℓ t).im ≠ 0

/-- The curve reflected through the origin crosses the axis transversally as well. -/
theorem IsTransverseLine.neg {ℓ : ℝ → ℂ} (hℓ : IsTransverseLine ℓ) :
    IsTransverseLine (fun t => -ℓ t) := by
  have hd : ∀ t, deriv (fun t => -ℓ t) t = -deriv ℓ t := fun t => deriv.neg
  refine ⟨hℓ.contDiff.neg, fun a b h => hℓ.injective (neg_injective h), fun t => ?_,
    fun t h => ?_⟩
  · rw [hd, neg_ne_zero]
    exact hℓ.deriv_ne t
  · rw [hd, neg_im, neg_ne_zero]
    exact hℓ.transverse t (by simpa using h)

/-- A piece of a transverse line between two crossings, above the axis inside, is an arc of the
half plane. -/
theorem IsTransverseLine.isUpperArc {ℓ : ℝ → ℂ} (hℓ : IsTransverseLine ℓ) {s t : ℝ} (hst : s ≠ t)
    (hpos : ∀ τ ∈ uIoo s t, 0 < (ℓ τ).im) (hs : (ℓ s).im = 0) (ht : (ℓ t).im = 0) :
    IsUpperArc ℓ s t :=
  ⟨hℓ.contDiff, hℓ.injective.injOn, fun τ _ => hℓ.deriv_ne τ, hpos, hst, hs, ht,
    hℓ.transverse s hs, hℓ.transverse t ht⟩

end FurtherTheory.CurveFloer
