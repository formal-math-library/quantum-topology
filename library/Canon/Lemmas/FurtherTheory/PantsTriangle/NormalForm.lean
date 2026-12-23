/-
The edges of a triangle in the open pair of pants form the real axis without two points.
-/
import Canon.Lemmas.FurtherTheory.PantsTriangle.Axis
import Canon.Lemmas.FurtherTheory.PantsTriangle.Punctures
import Canon.Lemmas.Jordan.Annulus
import Canon.Lemmas.Jordan.ArcFamilyStraightening

/-!
# The normal form of a triangle in a pair of pants

Three arcs join the lowest points of the boundary circles of the standard pair of pants pairwise
and meet only at their ends.  A homeomorphism of the open pair of pants onto the plane without
`-1` and `1` carries them to the three parts of the real axis.  So any two such triples of arcs
differ by a homeomorphism of the open pair of pants.

## Main results

* `FurtherTheory.PantsTriangle.exists_normalForm`.
* `FurtherTheory.PantsTriangle.exists_homeomorph`.
-/

open Metric Set Surface.Planar Filter Topology

noncomputable section

namespace FurtherTheory.PantsTriangle

variable {A B C : Set ℂ}

/-- An arc of the pair of pants is an arc of the plane. -/
theorem isArc_of_isPantsArc {p q : ℂ} (h : IsPantsArc A p q) : Jordan.IsArc A p q := by
  obtain ⟨γ, hγ, rfl, rfl, rfl, -⟩ := h
  exact Jordan.IsArc.of_path ⟨⟨γ, hγ.continuous⟩, rfl, rfl⟩ hγ.injective

/-- The points of an arc other than its ends lie in the open pair of pants. -/
theorem mem_of_isPantsArc {p q : ℂ} (h : IsPantsArc A p q) {z : ℂ} (hz : z ∈ A) (hp : z ≠ p)
    (hq : z ≠ q) : z ∈ openHoledDisc 2 pantsHoles := by
  obtain ⟨γ, -, rfl, rfl, rfl, hi⟩ := h
  obtain ⟨t, rfl⟩ := hz
  exact hi t (fun h => hp (h ▸ rfl)) fun h => hq (h ▸ rfl)

section Triangle

variable (hA : IsPantsArc A leftPoint rightPoint) (hB : IsPantsArc B leftPoint outerPoint)
  (hC : IsPantsArc C rightPoint outerPoint) (hAB : A ∩ B = {leftPoint})
  (hAC : A ∩ C = {rightPoint}) (hBC : B ∩ C = {outerPoint})

include hA hB hC hAB hAC hBC

/-- The edges of a triangle form a Jordan curve. -/
theorem isJordanCurve : Jordan.IsJordanCurve (A ∪ B ∪ C) := by
  refine ((isArc_of_isPantsArc hA).symm.union (isArc_of_isPantsArc hB) hAB).isJordanCurve_union
    (isArc_of_isPantsArc hC).symm ?_
  rw [union_inter_distrib_right, hAC, hBC]
  rfl

/-- **The normal form of a triangle.**  A homeomorphism of the open pair of pants onto the plane
without `-1` and `1` carries the edges to the three parts of the real axis. -/
theorem exists_normalForm : ∃ Φ : OpenPartialHomeomorph ℂ ℂ,
    Φ.source = openHoledDisc 2 pantsHoles ∧ Φ.target = {-1, 1}ᶜ ∧
      Φ '' (A ∩ openHoledDisc 2 pantsHoles) = ((↑) : ℝ → ℂ) '' Ioo (-1) 1 ∧
      Φ '' (B ∩ openHoledDisc 2 pantsHoles) = ((↑) : ℝ → ℂ) '' Iio (-1) ∧
      Φ '' (C ∩ openHoledDisc 2 pantsHoles) = ((↑) : ℝ → ℂ) '' Ioi 1 := by
  have hJ := isJordanCurve hA hB hC hAB hAC hBC
  set J := A ∪ B ∪ C with hJdef
  have hl : leftPoint ∈ A := (hAB.ge rfl).1
  have hr : rightPoint ∈ A := (hAC.ge rfl).1
  have hoA : outerPoint ∉ A := fun h => by
    have := congrArg Complex.re (mem_singleton_iff.1 (hAB.le ⟨h, (hBC.ge rfl).1⟩))
    norm_num [outerPoint, leftPoint] at this
  have hsub : J \ {outerPoint} ⊆ openHoledDisc 2 pantsHoles ∪ {leftPoint, rightPoint} := by
    rintro z ⟨(hz | hz) | hz, hzo⟩
    all_goals
      by_cases h1 : z = leftPoint
      · exact Or.inr (Or.inl h1)
      by_cases h2 : z = rightPoint
      · exact Or.inr (Or.inr h2)
      left
    exacts [mem_of_isPantsArc hA hz h1 h2, mem_of_isPantsArc hB hz h1 hzo,
      mem_of_isPantsArc hC hz h2 hzo]
  have hAJ : A ⊆ J \ {outerPoint} := fun z hz => ⟨Or.inl (Or.inl hz), fun h => hoA (h ▸ hz)⟩
  have hBJ : B \ {outerPoint} ⊆ J \ {outerPoint} :=
    sdiff_subset_sdiff_left fun z hz => Or.inl (Or.inr hz)
  have hCJ : C \ {outerPoint} ⊆ J \ {outerPoint} := sdiff_subset_sdiff_left fun z hz => Or.inr hz
  have hfc := continuousOn_puncture.mono hsub
  have hfi := injOn_puncture.mono hsub
  obtain ⟨G, hG, hGl, hGr⟩ := hJ.exists_homeomorph_axis (Or.inr (hBC.ge rfl).2) hfc hfi
    (tendsto_puncture.mono_left (nhdsWithin_mono _ fun z hz =>
      mem_ball_zero_iff.2 (norm_bounds (hsub hz)).2.2)) (hAJ hl) (hAJ hr) (fun h => by
        have := congrArg Complex.re h
        norm_num [rightPoint, leftPoint] at this)
  set E : ℂ → ℂ := G ∘ puncture with hE
  have hEl : E leftPoint = ((-1 : ℝ) : ℂ) := hGl.trans (by simp)
  have hEr : E rightPoint = ((1 : ℝ) : ℂ) := hGr.trans (by simp)
  have hEc : ContinuousOn E (J \ {outerPoint}) := G.continuous.comp_continuousOn hfc
  have hEi : InjOn E (J \ {outerPoint}) := G.injective.comp_injOn hfi
  have hEG : E '' (J \ {outerPoint}) = range ((↑) : ℝ → ℂ) := by rw [hE, image_comp, hG]
  have hreal : ∀ z ∈ J \ {outerPoint}, ∃ x : ℝ, E z = x := fun z hz =>
    (hEG.le (mem_image_of_mem E hz)).imp fun _ => Eq.symm
  -- the edge `A` is the interval between the two points
  have hEA : E '' A = ((↑) : ℝ → ℂ) '' Icc (-1) 1 := by
    have h1 := (isArc_of_isPantsArc hA).image (hEc.mono hAJ) (hEi.mono hAJ)
    rw [hEl, hEr] at h1
    exact h1.eq_ofReal_Icc (by norm_num) ((image_mono hAJ).trans hEG.le)
  have hA1 : ∀ z ∈ A, ∀ x : ℝ, E z = x → x ∈ Icc (-1 : ℝ) 1 := by
    intro z hz x h
    obtain ⟨y, hy, h'⟩ := hEA.le (mem_image_of_mem E hz)
    rwa [← Complex.ofReal_injective (h'.trans h)]
  have hA2 : ∀ z ∈ J \ {outerPoint}, ∀ x ∈ Icc (-1 : ℝ) 1, E z = x → z ∈ A := by
    intro z hz x hx h
    obtain ⟨w, hw, h'⟩ := hEA.ge ⟨x, hx, rfl⟩
    exact hEi (hAJ hw) hz (h'.trans h.symm) ▸ hw
  -- the other edges are connected and meet it in one point, so they are the two rays
  have hbetween : ∀ X ⊆ J \ {outerPoint}, IsPreconnected X → ∀ z ∈ X, ∀ w ∈ X, ∀ s t x : ℝ,
      E z = s → E w = t → x ∈ Icc s t → ∃ v ∈ X, E v = x := by
    intro X hX hc z hz w hw s t x hs ht hx
    obtain ⟨_, ⟨v, hv, rfl⟩, h⟩ := ((hc.image E (hEc.mono hX)).image Complex.re
      Complex.continuous_re.continuousOn).ordConnected.out ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        ⟨_, ⟨w, hw, rfl⟩, rfl⟩ (by rwa [hs, ht, Complex.ofReal_re, Complex.ofReal_re])
    obtain ⟨y, hy⟩ := hreal v (hX hv)
    exact ⟨v, hv, by rw [← h, hy, Complex.ofReal_re]⟩
  have hB1 : ∀ z ∈ B \ {outerPoint}, ∀ x : ℝ, E z = x → x ≤ -1 := by
    intro z hz x h
    by_contra hx
    rw [not_le] at hx
    have h1 : -1 < min x 1 := lt_min hx (by norm_num)
    obtain ⟨v, hv, h'⟩ := hbetween _ hBJ (isArc_of_isPantsArc hB).isPreconnected_diff_right
      leftPoint ⟨(hAB.ge rfl).2, (hAJ hl).2⟩ z hz _ _ _ hEl h ⟨h1.le, min_le_left x 1⟩
    obtain rfl : v = leftPoint :=
      hAB.le ⟨hA2 v (hBJ hv) _ ⟨h1.le, min_le_right x 1⟩ h', hv.1⟩
    exact h1.ne (Complex.ofReal_injective (hEl.symm.trans h'))
  have hC1 : ∀ z ∈ C \ {outerPoint}, ∀ x : ℝ, E z = x → 1 ≤ x := by
    intro z hz x h
    by_contra hx
    rw [not_le] at hx
    have h1 : max x (-1) < 1 := max_lt hx (by norm_num)
    obtain ⟨v, hv, h'⟩ := hbetween _ hCJ (isArc_of_isPantsArc hC).isPreconnected_diff_right
      z hz rightPoint ⟨(hAC.ge rfl).2, (hAJ hr).2⟩ _ _ _ h hEr ⟨le_max_left x (-1), h1.le⟩
    obtain rfl : v = rightPoint :=
      hAC.le ⟨hA2 v (hCJ hv) _ ⟨le_max_right x (-1), h1.le⟩ h', hv.1⟩
    exact h1.ne (Complex.ofReal_injective (h'.symm.trans hEr))
  have htarget : (puncture.transHomeomorph G).target = {-1, 1}ᶜ := by
    ext w
    rw [OpenPartialHomeomorph.transHomeomorph_target, puncture_target, mem_preimage, ← hGl, ← hGr]
    simp [Homeomorph.symm_apply_eq]
  have hopen : ∀ z ∈ J \ {outerPoint}, z ∈ openHoledDisc 2 pantsHoles ↔ E z ≠ -1 ∧ E z ≠ 1 := by
    refine fun z hz => ⟨fun h => ?_, fun h => (hsub hz).resolve_right ?_⟩
    · exact not_or.1 (htarget.le ((puncture.transHomeomorph G).map_source (puncture_source.ge h)))
    · rintro (rfl | rfl)
      exacts [h.1 hGl, h.2 hGr]
  have hout : outerPoint ∉ openHoledDisc 2 pantsHoles := fun h => by
    have := h.1
    simp [outerPoint] at this
  have him : ∀ X ⊆ J, ∀ S : Set ℝ,
      (∀ z ∈ X \ {outerPoint}, ∀ x : ℝ, E z = x → x ≠ -1 → x ≠ 1 → x ∈ S) →
      (∀ z ∈ J \ {outerPoint}, ∀ x ∈ S, E z = x → x ≠ -1 ∧ x ≠ 1 ∧ z ∈ X) →
      puncture.transHomeomorph G '' (X ∩ openHoledDisc 2 pantsHoles) = ((↑) : ℝ → ℂ) '' S := by
    intro X hX S h1 h2
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨z, ⟨hz, hzo⟩, rfl⟩
      have hzJ : z ∈ J \ {outerPoint} := ⟨hX hz, fun h => hout (h ▸ hzo)⟩
      obtain ⟨x, hx⟩ := hreal z hzJ
      obtain ⟨h3, h4⟩ := (hopen z hzJ).1 hzo
      rw [hx] at h3 h4
      exact ⟨x, h1 z ⟨hz, hzJ.2⟩ x hx (by exact_mod_cast h3) (by exact_mod_cast h4), hx.symm⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨z, hz, h⟩ := hEG.ge ⟨x, rfl⟩
      obtain ⟨h3, h4, h5⟩ := h2 z hz x hx h
      have h6 : E z ≠ -1 ∧ E z ≠ 1 := by
        rw [h]
        exact ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩
      exact ⟨z, ⟨h5, (hopen z hz).2 h6⟩, h⟩
  refine ⟨puncture.transHomeomorph G, puncture_source, htarget, him A ?_ _ ?_ ?_, him B ?_ _ ?_ ?_,
    him C ?_ _ ?_ ?_⟩
  · exact fun z hz => Or.inl (Or.inl hz)
  · exact fun z hz x h h1 h2 => ⟨lt_of_le_of_ne (hA1 z hz.1 x h).1 h1.symm,
      lt_of_le_of_ne (hA1 z hz.1 x h).2 h2⟩
  · exact fun z hz x hx h => ⟨hx.1.ne', hx.2.ne, hA2 z hz x ⟨hx.1.le, hx.2.le⟩ h⟩
  · exact fun z hz => Or.inl (Or.inr hz)
  · exact fun z hz x h h1 h2 => lt_of_le_of_ne (hB1 z hz x h) h1
  · rintro z hz x (hx : x < -1) h
    refine ⟨hx.ne, by linarith, ?_⟩
    rcases hz.1 with (h1 | h1) | h1
    · linarith [(hA1 z h1 x h).1]
    · exact h1
    · linarith [hC1 z ⟨h1, hz.2⟩ x h]
  · exact fun z hz => Or.inr hz
  · exact fun z hz x h h1 h2 => lt_of_le_of_ne (hC1 z hz x h) h2.symm
  · rintro z hz x (hx : 1 < x) h
    refine ⟨by linarith, hx.ne', ?_⟩
    rcases hz.1 with (h1 | h1) | h1
    · linarith [(hA1 z h1 x h).2]
    · linarith [hB1 z ⟨h1, hz.2⟩ x h]
    · exact h1

/-- **Any two triangles are alike in the open pair of pants.**  A homeomorphism of the open pair of
pants carries the edges of one to those of the other. -/
theorem exists_homeomorph {A' B' C' : Set ℂ} (hA' : IsPantsArc A' leftPoint rightPoint)
    (hB' : IsPantsArc B' leftPoint outerPoint) (hC' : IsPantsArc C' rightPoint outerPoint)
    (hAB' : A' ∩ B' = {leftPoint}) (hAC' : A' ∩ C' = {rightPoint}) (hBC' : B' ∩ C' = {outerPoint}) :
    ∃ f : openHoledDisc 2 pantsHoles ≃ₜ openHoledDisc 2 pantsHoles,
      f '' (Subtype.val ⁻¹' A) = Subtype.val ⁻¹' A' ∧
      f '' (Subtype.val ⁻¹' B) = Subtype.val ⁻¹' B' ∧
      f '' (Subtype.val ⁻¹' C) = Subtype.val ⁻¹' C' := by
  obtain ⟨Φ, hs, ht, hΦA, hΦB, hΦC⟩ := exists_normalForm hA hB hC hAB hAC hBC
  obtain ⟨Ψ, hs', ht', hΨA, hΨB, hΨC⟩ := exists_normalForm hA' hB' hC' hAB' hAC' hBC'
  have hsrc : (Φ.trans Ψ.symm).source = openHoledDisc 2 pantsHoles := by
    rw [OpenPartialHomeomorph.trans_source, Ψ.symm_source, ht', ← ht, hs]
    exact inter_eq_left.2 fun z hz => Φ.map_source (hs.ge hz)
  have htgt : (Φ.trans Ψ.symm).target = openHoledDisc 2 pantsHoles := by
    rw [OpenPartialHomeomorph.trans_target, Ψ.symm_target, Ψ.symm_symm, ht, ← ht', hs']
    exact inter_eq_left.2 fun z hz => Ψ.map_source (hs'.ge hz)
  let f := (Φ.trans Ψ.symm).homeomorphOfImageSubsetSource (s := openHoledDisc 2 pantsHoles)
    (t := openHoledDisc 2 pantsHoles) hsrc.ge (by
      rw [← hsrc, OpenPartialHomeomorph.image_source_eq_target, htgt, hsrc])
  have key : ∀ {X X' S : Set ℂ}, Φ '' (X ∩ openHoledDisc 2 pantsHoles) = S →
      Ψ '' (X' ∩ openHoledDisc 2 pantsHoles) = S →
        f '' (Subtype.val ⁻¹' X) = Subtype.val ⁻¹' X' := by
    intro X X' S h h'
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨v, ⟨hv, hvo⟩, e⟩ := h'.ge (h.le ⟨z, ⟨hz, z.2⟩, rfl⟩)
      show Ψ.symm (Φ z) ∈ X'
      rwa [← e, Ψ.left_inv (hs'.ge hvo)]
    · intro hw
      obtain ⟨z, ⟨hz, hzo⟩, e⟩ := h.ge (h'.le ⟨w, ⟨hw, w.2⟩, rfl⟩)
      refine ⟨⟨z, hzo⟩, hz, Subtype.ext ?_⟩
      show Ψ.symm (Φ z) = w
      rw [e, Ψ.left_inv (hs'.ge w.2)]
  exact ⟨f, key hΦA hΨA, key hΦB hΨB, key hΦC hΨC⟩

end Triangle

end FurtherTheory.PantsTriangle
