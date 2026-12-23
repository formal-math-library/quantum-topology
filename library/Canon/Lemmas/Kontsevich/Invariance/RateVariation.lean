/-
The boundary terms of the variation of the integral in the size of the cut.
-/
import Canon.Lemmas.Kontsevich.Invariance.Variation
import Canon.Lemmas.Kontsevich.Invariance.WordTip
import Canon.Lemmas.Kontsevich.Invariance.FormBound
import Canon.Lemmas.Kontsevich.Invariance.WordBound
import Canon.Lemmas.Kontsevich.Invariance.LogBound

/-!
# The variation of the integral of a cut-off picture in the size of the cut

The pictures of a family of Morse knots are cut off at the distance `η` from their critical
levels.  The derivative in `η` of the part of degree `m` of the integral of the cut-off picture
consists of boundary terms: one chord of a word sits at the upper or at the lower end of the
common heights of its two edges.  This file bounds these terms by `C η ^ (-3/4)`, uniformly
over a compact interval of times.

In a boundary term the coefficient of the chord at the end is, up to the sign, the form of its
pair of edges at the end.  When the pair consists of the two edges at a maximum and the chord
sits at the cut-off level of the maximum, the term vanishes: either an earlier chord has a foot
on one of the two edges, which have no heights above that level, or the chord is isolated in
the diagram of the word.  The same holds at a minimum, with the later chords.  In all other
terms the end is at distance at least `η` from the ends of the two edges and away from the level
of a critical point that the edges share, so that the form is of size `η ^ (-1/2)`, and the
integrals of the two remaining parts of the word are bounded by a power of `1 + |log η|`.

## Main results

* `Picture.endCoeff_pairHi_truncFamily`, `Picture.endCoeff_pairLo_truncFamily`: the coefficients
  of the boundary terms of the family of the cut-offs of a picture are forms of pairs of edges.
* `Picture.cutIntegral_eq_zero_or_of_max`, `Picture.cutIntegral_eq_zero_or_of_min`: the boundary
  terms at a cut-off critical point vanish.
* `Picture.norm_wordVariation_truncFamily_mul_le`: the bound of the boundary terms of a word.
* `PictureFamily.IsMorseLikeOn.exists_norm_termVariation_truncFamily_le`: the boundary terms of
  the part of degree `m` are at most `C η ^ (-3/4)`.
-/

open scoped ContDiff
open MeasureTheory ChordDiagram Set

noncomputable section

namespace Kontsevich

namespace Invariance

/-! ### The family of the cut-offs of a picture -/

/-- In the family of the cut-offs of a picture the upper end of the common heights of a pair of
edges is the upper end in the picture, lowered by the size of the cut. -/
theorem Picture.pairHi_truncFamily (M : Picture) (q : Fin M.c × Fin M.c) (η : ℝ) :
    M.truncFamily.pairHi q η = min (M.hi q.1) (M.hi q.2) - η :=
  min_sub_sub_right _ _ _

/-- In the family of the cut-offs of a picture the lower end of the common heights of a pair of
edges is the lower end in the picture, raised by the size of the cut. -/
theorem Picture.pairLo_truncFamily (M : Picture) (q : Fin M.c × Fin M.c) (η : ℝ) :
    M.truncFamily.pairLo q η = max (M.lo q.1) (M.lo q.2) + η :=
  max_add_add_right _ _ _

/-- Along the upper end of the common heights of a pair of edges, which goes down at unit speed
as the cut grows, the coefficient of the variation is minus the form of the pair. -/
theorem Picture.endCoeff_pairHi_truncFamily (M : Picture) (q : Fin M.c × Fin M.c) (η : ℝ)
    (h1 : DifferentiableAt ℝ (M.pos q.1) (min (M.hi q.1) (M.hi q.2) - η))
    (h2 : DifferentiableAt ℝ (M.pos q.2) (min (M.hi q.1) (M.hi q.2) - η)) :
    M.truncFamily.endCoeff q (M.truncFamily.pairHi q) η =
      -M.form q (min (M.hi q.1) (M.hi q.2) - η) := by
  have hd : deriv (fun x => M.pos q.1 (min (M.hi q.1) (M.hi q.2) - x) -
      M.pos q.2 (min (M.hi q.1) (M.hi q.2) - x)) η =
      -(deriv (M.pos q.1) (min (M.hi q.1) (M.hi q.2) - η) -
        deriv (M.pos q.2) (min (M.hi q.1) (M.hi q.2) - η)) := by
    rw [← deriv_fun_sub h1 h2]
    exact deriv_comp_const_sub (fun t => M.pos q.1 t - M.pos q.2 t) _ η
  show deriv (fun x => M.pos q.1 (M.truncFamily.pairHi q x) -
      M.pos q.2 (M.truncFamily.pairHi q x)) η /
      (M.pos q.1 (M.truncFamily.pairHi q η) - M.pos q.2 (M.truncFamily.pairHi q η)) = _
  simp only [Picture.pairHi_truncFamily]
  rw [hd, neg_div]
  rfl

/-- Along the lower end of the common heights of a pair of edges, which goes up at unit speed
as the cut grows, the coefficient of the variation is the form of the pair. -/
theorem Picture.endCoeff_pairLo_truncFamily (M : Picture) (q : Fin M.c × Fin M.c) (η : ℝ)
    (h1 : DifferentiableAt ℝ (M.pos q.1) (max (M.lo q.1) (M.lo q.2) + η))
    (h2 : DifferentiableAt ℝ (M.pos q.2) (max (M.lo q.1) (M.lo q.2) + η)) :
    M.truncFamily.endCoeff q (M.truncFamily.pairLo q) η =
      M.form q (max (M.lo q.1) (M.lo q.2) + η) := by
  have hd : deriv (fun x => M.pos q.1 (max (M.lo q.1) (M.lo q.2) + x) -
      M.pos q.2 (max (M.lo q.1) (M.lo q.2) + x)) η =
      deriv (M.pos q.1) (max (M.lo q.1) (M.lo q.2) + η) -
        deriv (M.pos q.2) (max (M.lo q.1) (M.lo q.2) + η) := by
    rw [← deriv_fun_sub h1 h2]
    exact deriv_comp_const_add (fun t => M.pos q.1 t - M.pos q.2 t) _ η
  show deriv (fun x => M.pos q.1 (M.truncFamily.pairLo q x) -
      M.pos q.2 (M.truncFamily.pairLo q x)) η /
      (M.pos q.1 (M.truncFamily.pairLo q η) - M.pos q.2 (M.truncFamily.pairLo q η)) = _
  simp only [Picture.pairLo_truncFamily]
  rw [hd]
  rfl

/-! ### The terms that vanish -/

/-- In the cut-off of size `η` of a picture, clipped below at the level `M.hi z - η`, the edge
`z` has no heights. -/
theorem Picture.not_alive_clipBelow_trunc (M : Picture) (η : ℝ) (z : Fin M.c) (t : ℝ) :
    ¬ ((M.trunc fun _ => η).clipBelow (M.hi z - η)).Alive z t := by
  rintro ⟨h1, h2⟩
  have h1' : max (M.lo z + η) (M.hi z - η) < t := h1
  have h2' : t < M.hi z - η := h2
  exact absurd (lt_of_le_of_lt (le_max_right _ _) h1') (not_lt.mpr h2'.le)

/-- In the cut-off of size `η` of a picture, clipped above at the level `M.lo z + η`, the edge
`z` has no heights. -/
theorem Picture.not_alive_clipAbove_trunc (M : Picture) (η : ℝ) (z : Fin M.c) (t : ℝ) :
    ¬ ((M.trunc fun _ => η).clipAbove (M.lo z + η)).Alive z t := by
  rintro ⟨h1, h2⟩
  have h1' : M.lo z + η < t := h1
  have h2' : t < min (M.hi z - η) (M.lo z + η) := h2
  exact absurd (lt_of_lt_of_le h2' (min_le_right _ _)) (not_lt.mpr h1'.le)

/-- **The term at a cut-off maximum vanishes.** Let the letter number `k` of a word join the two
edges at a maximum, its height being fixed at the cut-off level of the maximum.  Either a
letter before it has a foot on one of the two edges, and then the integral over the heights
above that level vanishes, or the chord diagram of the word has an isolated chord. -/
theorem Picture.cutIntegral_eq_zero_or_of_max (M : Picture) (η : ℝ) {m : ℕ}
    (w : Fin m → Fin M.c × Fin M.c) (hw : ∀ i, (w i).1 ≠ (w i).2) (k : Fin m) (e : Fin M.c)
    (hup : M.up e = true) (halt : M.up (finRotate M.c e) = !M.up e)
    (hhi : M.hi (finRotate M.c e) = M.hi e)
    (hk : w k = (e, finRotate M.c e) ∨ w k = (finRotate M.c e, e)) :
    (M.trunc fun _ => η).cutIntegral w k (M.hi e - η) = 0 ∨
      ReducedSpace.of ℂ (wordDiagram M.up w) = 0 := by
  by_cases hfree : ∀ i, i < k → (w i).1 ≠ e ∧ (w i).2 ≠ e ∧ (w i).1 ≠ finRotate M.c e ∧
      (w i).2 ≠ finRotate M.c e
  · right
    refine ReducedSpace.of_eq_zero_of_hasIsolatedChord ℂ
      (hasIsolatedChord_wordDiagram_of_tip M.up w e k halt hk (fun i hi => hfree i ?_) hw)
    rwa [if_pos hup] at hi
  · left
    push Not at hfree
    obtain ⟨i, hik, hi⟩ := hfree
    have hzero : ((M.trunc fun _ => η).clipBelow (M.hi e - η)).wordIntegral (wordBefore w k)
        = 0 := by
      refine Picture.wordIntegral_eq_zero_of_forall_not_alive _ _ ⟨i, hik⟩ (fun t ht => ?_)
      have hwi : wordBefore w k ⟨i, hik⟩ = w i := rfl
      rw [hwi] at ht
      have hsucc := M.not_alive_clipBelow_trunc η (finRotate M.c e) t
      rw [hhi] at hsucc
      by_cases h1 : (w i).1 = e
      · exact M.not_alive_clipBelow_trunc η e t (h1 ▸ ht.1)
      by_cases h2 : (w i).2 = e
      · exact M.not_alive_clipBelow_trunc η e t (h2 ▸ ht.2)
      by_cases h3 : (w i).1 = finRotate M.c e
      · exact hsucc (h3 ▸ ht.1)
      · exact hsucc (hi h1 h2 h3 ▸ ht.2)
    exact mul_eq_zero_of_left hzero _

/-- **The term at a cut-off minimum vanishes.** Let the letter number `k` of a word join the two
edges at a minimum, its height being fixed at the cut-off level of the minimum.  Either a
letter after it has a foot on one of the two edges, and then the integral over the heights
below that level vanishes, or the chord diagram of the word has an isolated chord. -/
theorem Picture.cutIntegral_eq_zero_or_of_min (M : Picture) (η : ℝ) {m : ℕ}
    (w : Fin m → Fin M.c × Fin M.c) (hw : ∀ i, (w i).1 ≠ (w i).2) (k : Fin m) (e : Fin M.c)
    (hup : M.up e = false) (halt : M.up (finRotate M.c e) = !M.up e)
    (hlo : M.lo (finRotate M.c e) = M.lo e)
    (hk : w k = (e, finRotate M.c e) ∨ w k = (finRotate M.c e, e)) :
    (M.trunc fun _ => η).cutIntegral w k (M.lo e + η) = 0 ∨
      ReducedSpace.of ℂ (wordDiagram M.up w) = 0 := by
  by_cases hfree : ∀ i, k < i → (w i).1 ≠ e ∧ (w i).2 ≠ e ∧ (w i).1 ≠ finRotate M.c e ∧
      (w i).2 ≠ finRotate M.c e
  · right
    refine ReducedSpace.of_eq_zero_of_hasIsolatedChord ℂ
      (hasIsolatedChord_wordDiagram_of_tip M.up w e k halt hk (fun i hi => hfree i ?_) hw)
    rwa [hup] at hi
  · left
    push Not at hfree
    obtain ⟨i, hik, hi⟩ := hfree
    have hlt : (i : ℕ) - (k + 1) < m - (k + 1) := by
      have h1 : (k : ℕ) < i := hik
      have h2 := i.is_lt
      omega
    have hzero : ((M.trunc fun _ => η).clipAbove (M.lo e + η)).wordIntegral (wordAfter w k)
        = 0 := by
      refine Picture.wordIntegral_eq_zero_of_forall_not_alive _ _ ⟨(i : ℕ) - (k + 1), hlt⟩
        (fun t ht => ?_)
      have hwi : wordAfter w k ⟨(i : ℕ) - (k + 1), hlt⟩ = w i := by
        unfold wordAfter
        congr 1
        apply Fin.ext
        have h1 : (k : ℕ) < i := hik
        show (k : ℕ) + 1 + ((i : ℕ) - (k + 1)) = i
        omega
      rw [hwi] at ht
      have hsucc := M.not_alive_clipAbove_trunc η (finRotate M.c e) t
      rw [hlo] at hsucc
      by_cases h1 : (w i).1 = e
      · exact M.not_alive_clipAbove_trunc η e t (h1 ▸ ht.1)
      by_cases h2 : (w i).2 = e
      · exact M.not_alive_clipAbove_trunc η e t (h2 ▸ ht.2)
      by_cases h3 : (w i).1 = finRotate M.c e
      · exact hsucc (h3 ▸ ht.1)
      · exact hsucc (hi h1 h2 h3 ▸ ht.2)
    exact mul_eq_zero_of_right _ hzero

/-! ### The bound of the other terms -/

/-- At a height at distance at least `η` from the two ends of the interval of heights of an
edge, the weight of the edge is at most `2 / √η`. -/
theorem Picture.edgeWeight_le (M : Picture) (e : Fin M.c) {t η : ℝ} (hη : 0 < η)
    (h1 : M.lo e + η ≤ t) (h2 : t ≤ M.hi e - η) : M.edgeWeight e t ≤ 2 / Real.sqrt η := by
  have hs : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
  have ha : (Real.sqrt (t - M.lo e))⁻¹ ≤ (Real.sqrt η)⁻¹ :=
    inv_anti₀ hs (Real.sqrt_le_sqrt (by linarith))
  have hb : (Real.sqrt (M.hi e - t))⁻¹ ≤ (Real.sqrt η)⁻¹ :=
    inv_anti₀ hs (Real.sqrt_le_sqrt (by linarith))
  unfold Picture.edgeWeight
  rw [div_eq_mul_inv]
  linarith

/-- The form of a pair of edges is at most `C (4 / √η + 4 / δ ^ 2)` at a height at distance at
least `η` from the ends of the two edges and at distance at least `δ ^ 2 / 2` from the level of
every critical point that the two edges share, when the forms are bounded by the weights of
the edges and the inverse distances to the shared critical points. -/
theorem Picture.norm_form_le_of_margin (M : Picture) {C δ η : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hη : 0 < η)
    (hB : ∀ (e f : Fin M.c) (t : ℝ), e ≠ f → M.Alive e t → M.Alive f t →
      ‖M.form (e, f) t‖ ≤ C * (M.edgeWeight e t + M.edgeWeight f t)
        + (if f = finRotate M.c e then C / |t - M.tipLevel e| else 0)
        + (if e = finRotate M.c f then C / |t - M.tipLevel f| else 0))
    (q : Fin M.c × Fin M.c) (hq : q.1 ≠ q.2) {t : ℝ} (h1 : M.lo q.1 + η ≤ t)
    (h1' : t ≤ M.hi q.1 - η) (h2 : M.lo q.2 + η ≤ t) (h2' : t ≤ M.hi q.2 - η)
    (hd1 : q.2 = finRotate M.c q.1 → δ ^ 2 / 2 ≤ |t - M.tipLevel q.1|)
    (hd2 : q.1 = finRotate M.c q.2 → δ ^ 2 / 2 ≤ |t - M.tipLevel q.2|) :
    ‖M.form q t‖ ≤ C * (4 / Real.sqrt η + 4 / δ ^ 2) := by
  have hb := hB q.1 q.2 t hq ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have hw1 := M.edgeWeight_le q.1 hη h1 h1'
  have hw2 := M.edgeWeight_le q.2 hη h2 h2'
  have hδ2 : 0 < δ ^ 2 / 2 := by positivity
  have ht1 : (if q.2 = finRotate M.c q.1 then C / |t - M.tipLevel q.1| else 0) ≤
      C * (2 / δ ^ 2) := by
    split_ifs with hs
    · calc C / |t - M.tipLevel q.1| ≤ C / (δ ^ 2 / 2) :=
          div_le_div_of_nonneg_left hC hδ2 (hd1 hs)
        _ = C * (2 / δ ^ 2) := by field_simp
    · positivity
  have ht2 : (if q.1 = finRotate M.c q.2 then C / |t - M.tipLevel q.2| else 0) ≤
      C * (2 / δ ^ 2) := by
    split_ifs with hs
    · calc C / |t - M.tipLevel q.2| ≤ C / (δ ^ 2 / 2) :=
          div_le_div_of_nonneg_left hC hδ2 (hd2 hs)
        _ = C * (2 / δ ^ 2) := by field_simp
    · positivity
  have hw : C * (M.edgeWeight q.1 t + M.edgeWeight q.2 t) ≤
      C * (2 / Real.sqrt η + 2 / Real.sqrt η) :=
    mul_le_mul_of_nonneg_left (add_le_add hw1 hw2) hC
  calc ‖M.form q t‖ ≤ C * (2 / Real.sqrt η + 2 / Real.sqrt η) + C * (2 / δ ^ 2)
        + C * (2 / δ ^ 2) := hb.trans (add_le_add (add_le_add hw ht1) ht2)
    _ = C * (4 / Real.sqrt η + 4 / δ ^ 2) := by ring

/-- The bound of the form of a pair of edges at the cut-off upper end of their common heights,
unless the two edges are the edges at a maximum. -/
theorem Picture.norm_form_pairHi_le (M : Picture) {C δ η : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hη : 0 < η)
    (hlo : ∀ e, M.up e = false → M.lo (finRotate M.c e) = M.lo e)
    (hgap : ∀ e, δ ^ 2 < M.hi e - M.lo e)
    (hB : ∀ (e f : Fin M.c) (t : ℝ), e ≠ f → M.Alive e t → M.Alive f t →
      ‖M.form (e, f) t‖ ≤ C * (M.edgeWeight e t + M.edgeWeight f t)
        + (if f = finRotate M.c e then C / |t - M.tipLevel e| else 0)
        + (if e = finRotate M.c f then C / |t - M.tipLevel f| else 0))
    (q : Fin M.c × Fin M.c) (hq : q.1 ≠ q.2)
    (hlt : max (M.lo q.1) (M.lo q.2) + η < min (M.hi q.1) (M.hi q.2) - η)
    (hn1 : ¬ (q.2 = finRotate M.c q.1 ∧ M.up q.1 = true))
    (hn2 : ¬ (q.1 = finRotate M.c q.2 ∧ M.up q.2 = true)) :
    ‖M.form q (min (M.hi q.1) (M.hi q.2) - η)‖ ≤ C * (4 / Real.sqrt η + 4 / δ ^ 2) := by
  have hL1 := le_max_left (M.lo q.1) (M.lo q.2)
  have hL2 := le_max_right (M.lo q.1) (M.lo q.2)
  have hH1 := min_le_left (M.hi q.1) (M.hi q.2)
  have hH2 := min_le_right (M.hi q.1) (M.hi q.2)
  have g1 := hgap q.1
  have g2 := hgap q.2
  refine M.norm_form_le_of_margin hC hδ hη hB q hq (by linarith) (by linarith) (by linarith)
    (by linarith) (fun hs => ?_) (fun hs => ?_)
  · have hup : M.up q.1 = false := by
      cases h : M.up q.1 with
      | false => rfl
      | true => exact absurd ⟨hs, h⟩ hn1
    have hlo' : M.lo q.2 = M.lo q.1 := by rw [hs]; exact hlo q.1 hup
    have htip : M.tipLevel q.1 = M.lo q.1 := by simp [Picture.tipLevel, hup]
    have hH : M.lo q.1 + δ ^ 2 < min (M.hi q.1) (M.hi q.2) := lt_min (by linarith) (by linarith)
    rw [htip, abs_of_pos (by linarith)]
    linarith
  · have hup : M.up q.2 = false := by
      cases h : M.up q.2 with
      | false => rfl
      | true => exact absurd ⟨hs, h⟩ hn2
    have hlo' : M.lo q.1 = M.lo q.2 := by rw [hs]; exact hlo q.2 hup
    have htip : M.tipLevel q.2 = M.lo q.2 := by simp [Picture.tipLevel, hup]
    have hH : M.lo q.2 + δ ^ 2 < min (M.hi q.1) (M.hi q.2) := lt_min (by linarith) (by linarith)
    rw [htip, abs_of_pos (by linarith)]
    linarith

/-- The bound of the form of a pair of edges at the cut-off lower end of their common heights,
unless the two edges are the edges at a minimum. -/
theorem Picture.norm_form_pairLo_le (M : Picture) {C δ η : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hη : 0 < η)
    (hhi : ∀ e, M.up e = true → M.hi (finRotate M.c e) = M.hi e)
    (hgap : ∀ e, δ ^ 2 < M.hi e - M.lo e)
    (hB : ∀ (e f : Fin M.c) (t : ℝ), e ≠ f → M.Alive e t → M.Alive f t →
      ‖M.form (e, f) t‖ ≤ C * (M.edgeWeight e t + M.edgeWeight f t)
        + (if f = finRotate M.c e then C / |t - M.tipLevel e| else 0)
        + (if e = finRotate M.c f then C / |t - M.tipLevel f| else 0))
    (q : Fin M.c × Fin M.c) (hq : q.1 ≠ q.2)
    (hlt : max (M.lo q.1) (M.lo q.2) + η < min (M.hi q.1) (M.hi q.2) - η)
    (hn1 : ¬ (q.2 = finRotate M.c q.1 ∧ M.up q.1 = false))
    (hn2 : ¬ (q.1 = finRotate M.c q.2 ∧ M.up q.2 = false)) :
    ‖M.form q (max (M.lo q.1) (M.lo q.2) + η)‖ ≤ C * (4 / Real.sqrt η + 4 / δ ^ 2) := by
  have hL1 := le_max_left (M.lo q.1) (M.lo q.2)
  have hL2 := le_max_right (M.lo q.1) (M.lo q.2)
  have hH1 := min_le_left (M.hi q.1) (M.hi q.2)
  have hH2 := min_le_right (M.hi q.1) (M.hi q.2)
  have g1 := hgap q.1
  have g2 := hgap q.2
  refine M.norm_form_le_of_margin hC hδ hη hB q hq (by linarith) (by linarith) (by linarith)
    (by linarith) (fun hs => ?_) (fun hs => ?_)
  · have hup : M.up q.1 = true := by
      cases h : M.up q.1 with
      | true => rfl
      | false => exact absurd ⟨hs, h⟩ hn1
    have hhi' : M.hi q.2 = M.hi q.1 := by rw [hs]; exact hhi q.1 hup
    have htip : M.tipLevel q.1 = M.hi q.1 := by simp [Picture.tipLevel, hup]
    have hL : max (M.lo q.1) (M.lo q.2) + δ ^ 2 < M.hi q.1 := by
      rw [← max_add_add_right]
      exact max_lt (by linarith) (by linarith)
    rw [htip, abs_of_neg (by linarith)]
    linarith
  · have hup : M.up q.2 = true := by
      cases h : M.up q.2 with
      | true => rfl
      | false => exact absurd ⟨hs, h⟩ hn2
    have hhi' : M.hi q.1 = M.hi q.2 := by rw [hs]; exact hhi q.2 hup
    have htip : M.tipLevel q.2 = M.hi q.2 := by simp [Picture.tipLevel, hup]
    have hL : max (M.lo q.1) (M.lo q.2) + δ ^ 2 < M.hi q.2 := by
      rw [← max_add_add_right]
      exact max_lt (by linarith) (by linarith)
    rw [htip, abs_of_neg (by linarith)]
    linarith

/-- The integral of a word with the height of one letter fixed is bounded by the product of the
bounds of the integrals of the letters before it and of the letters after it. -/
theorem Picture.norm_cutIntegral_le (M : Picture) {X : ℝ}
    (hX : ∀ (n : ℕ) (v : Fin n → Fin M.c × Fin M.c) (x : ℝ),
      ‖(M.clipBelow x).wordIntegral v‖ ≤ X ^ n ∧ ‖(M.clipAbove x).wordIntegral v‖ ≤ X ^ n)
    {m : ℕ} (w : Fin m → Fin M.c × Fin M.c) (k : Fin m) (x : ℝ) :
    ‖M.cutIntegral w k x‖ ≤ X ^ (m - 1) := by
  have h1 := (hX k (wordBefore w k) x).1
  have h2 := (hX (m - (k + 1)) (wordAfter w k) x).2
  have hm : (k : ℕ) + (m - (k + 1)) = m - 1 := by
    have := k.is_lt
    omega
  unfold Picture.cutIntegral
  rw [norm_mul, ← hm, pow_add]
  exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)

/-! ### One boundary term -/

/-- **The term of the upper end.** In the family of the cut-offs of a picture, the boundary term
of a word in which the height of the letter number `k` is at the upper end of the common heights
of its two edges, times a number `z` that vanishes when the chord diagram of the word has class
zero, is at most `C (4 / √η + 4 / δ ^ 2) X ^ (m - 1) ‖z‖`. -/
theorem Picture.norm_endCoeff_pairHi_mul_le (M : Picture) {C δ X η : ℝ}
    (hC : 0 ≤ C) (hδ : 0 < δ) (hη : 0 < η) (hX0 : 0 ≤ X)
    (halt : ∀ e, M.up (finRotate M.c e) = !M.up e)
    (hhi : ∀ e, M.up e = true → M.hi (finRotate M.c e) = M.hi e)
    (hlo : ∀ e, M.up e = false → M.lo (finRotate M.c e) = M.lo e)
    (hdiff : ∀ e t, M.Alive e t → DifferentiableAt ℝ (M.pos e) t)
    (hgap : ∀ e, δ ^ 2 < M.hi e - M.lo e)
    (hB : ∀ (e f : Fin M.c) (t : ℝ), e ≠ f → M.Alive e t → M.Alive f t →
      ‖M.form (e, f) t‖ ≤ C * (M.edgeWeight e t + M.edgeWeight f t)
        + (if f = finRotate M.c e then C / |t - M.tipLevel e| else 0)
        + (if e = finRotate M.c f then C / |t - M.tipLevel f| else 0))
    (hX : ∀ (n : ℕ) (v : Fin n → Fin M.c × Fin M.c) (x : ℝ),
      ‖((M.trunc fun _ => η).clipBelow x).wordIntegral v‖ ≤ X ^ n ∧
        ‖((M.trunc fun _ => η).clipAbove x).wordIntegral v‖ ≤ X ^ n)
    {m : ℕ} (w : Fin m → Fin M.c × Fin M.c) (hw : ∀ i, (w i).1 ≠ (w i).2) (k : Fin m)
    (hlt : max (M.lo (w k).1) (M.lo (w k).2) + η < min (M.hi (w k).1) (M.hi (w k).2) - η)
    (z : ℂ) (hz : ReducedSpace.of ℂ (wordDiagram M.up w) = 0 → z = 0) :
    ‖M.truncFamily.endCoeff (w k) (M.truncFamily.pairHi (w k)) η *
        (M.trunc fun _ => η).cutIntegral w k (min (M.hi (w k).1) (M.hi (w k).2) - η) * z‖ ≤
      C * (4 / Real.sqrt η + 4 / δ ^ 2) * X ^ (m - 1) * ‖z‖ := by
  have hL1 := le_max_left (M.lo (w k).1) (M.lo (w k).2)
  have hL2 := le_max_right (M.lo (w k).1) (M.lo (w k).2)
  have hH1 := min_le_left (M.hi (w k).1) (M.hi (w k).2)
  have hH2 := min_le_right (M.hi (w k).1) (M.hi (w k).2)
  have a1 : M.Alive (w k).1 (min (M.hi (w k).1) (M.hi (w k).2) - η) :=
    ⟨by linarith, by linarith⟩
  have a2 : M.Alive (w k).2 (min (M.hi (w k).1) (M.hi (w k).2) - η) :=
    ⟨by linarith, by linarith⟩
  have hnn : 0 ≤ C * (4 / Real.sqrt η + 4 / δ ^ 2) * X ^ (m - 1) * ‖z‖ := by positivity
  rw [M.endCoeff_pairHi_truncFamily (w k) η (hdiff _ _ a1) (hdiff _ _ a2)]
  by_cases hc1 : (w k).2 = finRotate M.c (w k).1 ∧ M.up (w k).1 = true
  · obtain ⟨hs, hup⟩ := hc1
    have hH : min (M.hi (w k).1) (M.hi (w k).2) = M.hi (w k).1 := by
      rw [hs, hhi _ hup, min_self]
    rcases M.cutIntegral_eq_zero_or_of_max η w hw k (w k).1 hup (halt _) (hhi _ hup)
      (Or.inl (Prod.ext rfl hs)) with h0 | h0
    · rw [hH, h0, mul_zero, zero_mul, norm_zero]
      exact hnn
    · rw [hz h0, mul_zero, norm_zero, mul_zero]
  by_cases hc2 : (w k).1 = finRotate M.c (w k).2 ∧ M.up (w k).2 = true
  · obtain ⟨hs, hup⟩ := hc2
    have hH : min (M.hi (w k).1) (M.hi (w k).2) = M.hi (w k).2 := by
      rw [hs, hhi _ hup, min_self]
    rcases M.cutIntegral_eq_zero_or_of_max η w hw k (w k).2 hup (halt _) (hhi _ hup)
      (Or.inr (Prod.ext hs rfl)) with h0 | h0
    · rw [hH, h0, mul_zero, zero_mul, norm_zero]
      exact hnn
    · rw [hz h0, mul_zero, norm_zero, mul_zero]
  · have hf := M.norm_form_pairHi_le hC hδ hη hlo hgap hB (w k) (hw k) hlt hc1 hc2
    have hI := (M.trunc fun _ => η).norm_cutIntegral_le hX w k
      (min (M.hi (w k).1) (M.hi (w k).2) - η)
    rw [norm_mul, norm_mul, norm_neg]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hf hI (norm_nonneg _) (by positivity)) (norm_nonneg _)

/-- **The term of the lower end.** In the family of the cut-offs of a picture, the boundary term
of a word in which the height of the letter number `k` is at the lower end of the common heights
of its two edges, times a number `z` that vanishes when the chord diagram of the word has class
zero, is at most `C (4 / √η + 4 / δ ^ 2) X ^ (m - 1) ‖z‖`. -/
theorem Picture.norm_endCoeff_pairLo_mul_le (M : Picture) {C δ X η : ℝ}
    (hC : 0 ≤ C) (hδ : 0 < δ) (hη : 0 < η) (hX0 : 0 ≤ X)
    (halt : ∀ e, M.up (finRotate M.c e) = !M.up e)
    (hhi : ∀ e, M.up e = true → M.hi (finRotate M.c e) = M.hi e)
    (hlo : ∀ e, M.up e = false → M.lo (finRotate M.c e) = M.lo e)
    (hdiff : ∀ e t, M.Alive e t → DifferentiableAt ℝ (M.pos e) t)
    (hgap : ∀ e, δ ^ 2 < M.hi e - M.lo e)
    (hB : ∀ (e f : Fin M.c) (t : ℝ), e ≠ f → M.Alive e t → M.Alive f t →
      ‖M.form (e, f) t‖ ≤ C * (M.edgeWeight e t + M.edgeWeight f t)
        + (if f = finRotate M.c e then C / |t - M.tipLevel e| else 0)
        + (if e = finRotate M.c f then C / |t - M.tipLevel f| else 0))
    (hX : ∀ (n : ℕ) (v : Fin n → Fin M.c × Fin M.c) (x : ℝ),
      ‖((M.trunc fun _ => η).clipBelow x).wordIntegral v‖ ≤ X ^ n ∧
        ‖((M.trunc fun _ => η).clipAbove x).wordIntegral v‖ ≤ X ^ n)
    {m : ℕ} (w : Fin m → Fin M.c × Fin M.c) (hw : ∀ i, (w i).1 ≠ (w i).2) (k : Fin m)
    (hlt : max (M.lo (w k).1) (M.lo (w k).2) + η < min (M.hi (w k).1) (M.hi (w k).2) - η)
    (z : ℂ) (hz : ReducedSpace.of ℂ (wordDiagram M.up w) = 0 → z = 0) :
    ‖M.truncFamily.endCoeff (w k) (M.truncFamily.pairLo (w k)) η *
        (M.trunc fun _ => η).cutIntegral w k (max (M.lo (w k).1) (M.lo (w k).2) + η) * z‖ ≤
      C * (4 / Real.sqrt η + 4 / δ ^ 2) * X ^ (m - 1) * ‖z‖ := by
  have hL1 := le_max_left (M.lo (w k).1) (M.lo (w k).2)
  have hL2 := le_max_right (M.lo (w k).1) (M.lo (w k).2)
  have hH1 := min_le_left (M.hi (w k).1) (M.hi (w k).2)
  have hH2 := min_le_right (M.hi (w k).1) (M.hi (w k).2)
  have a1 : M.Alive (w k).1 (max (M.lo (w k).1) (M.lo (w k).2) + η) :=
    ⟨by linarith, by linarith⟩
  have a2 : M.Alive (w k).2 (max (M.lo (w k).1) (M.lo (w k).2) + η) :=
    ⟨by linarith, by linarith⟩
  have hnn : 0 ≤ C * (4 / Real.sqrt η + 4 / δ ^ 2) * X ^ (m - 1) * ‖z‖ := by positivity
  rw [M.endCoeff_pairLo_truncFamily (w k) η (hdiff _ _ a1) (hdiff _ _ a2)]
  by_cases hc1 : (w k).2 = finRotate M.c (w k).1 ∧ M.up (w k).1 = false
  · obtain ⟨hs, hup⟩ := hc1
    have hL : max (M.lo (w k).1) (M.lo (w k).2) = M.lo (w k).1 := by
      rw [hs, hlo _ hup, max_self]
    rcases M.cutIntegral_eq_zero_or_of_min η w hw k (w k).1 hup (halt _) (hlo _ hup)
      (Or.inl (Prod.ext rfl hs)) with h0 | h0
    · rw [hL, h0, mul_zero, zero_mul, norm_zero]
      exact hnn
    · rw [hz h0, mul_zero, norm_zero, mul_zero]
  by_cases hc2 : (w k).1 = finRotate M.c (w k).2 ∧ M.up (w k).2 = false
  · obtain ⟨hs, hup⟩ := hc2
    have hL : max (M.lo (w k).1) (M.lo (w k).2) = M.lo (w k).2 := by
      rw [hs, hlo _ hup, max_self]
    rcases M.cutIntegral_eq_zero_or_of_min η w hw k (w k).2 hup (halt _) (hlo _ hup)
      (Or.inr (Prod.ext hs rfl)) with h0 | h0
    · rw [hL, h0, mul_zero, zero_mul, norm_zero]
      exact hnn
    · rw [hz h0, mul_zero, norm_zero, mul_zero]
  · have hf := M.norm_form_pairLo_le hC hδ hη hhi hgap hB (w k) (hw k) hlt hc1 hc2
    have hI := (M.trunc fun _ => η).norm_cutIntegral_le hX w k
      (max (M.lo (w k).1) (M.lo (w k).2) + η)
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hf hI (norm_nonneg _) (by positivity)) (norm_nonneg _)

/-! ### The boundary terms of a word -/

/-- **The boundary terms of a word.** In the family of the cut-offs of a picture, the boundary
terms of a word of `m` pairs of different edges, times a number `z` that vanishes when the chord
diagram of the word has class zero, are at most `2 m C (4 / √η + 4 / δ ^ 2) X ^ (m - 1) ‖z‖`. -/
theorem Picture.norm_wordVariation_truncFamily_mul_le (M : Picture) {C δ X η : ℝ}
    (hC : 0 ≤ C) (hδ : 0 < δ) (hη : 0 < η) (hX0 : 0 ≤ X)
    (halt : ∀ e, M.up (finRotate M.c e) = !M.up e)
    (hhi : ∀ e, M.up e = true → M.hi (finRotate M.c e) = M.hi e)
    (hlo : ∀ e, M.up e = false → M.lo (finRotate M.c e) = M.lo e)
    (hdiff : ∀ e t, M.Alive e t → DifferentiableAt ℝ (M.pos e) t)
    (hgap : ∀ e, δ ^ 2 < M.hi e - M.lo e)
    (hB : ∀ (e f : Fin M.c) (t : ℝ), e ≠ f → M.Alive e t → M.Alive f t →
      ‖M.form (e, f) t‖ ≤ C * (M.edgeWeight e t + M.edgeWeight f t)
        + (if f = finRotate M.c e then C / |t - M.tipLevel e| else 0)
        + (if e = finRotate M.c f then C / |t - M.tipLevel f| else 0))
    (hX : ∀ (n : ℕ) (v : Fin n → Fin M.c × Fin M.c) (x : ℝ),
      ‖((M.trunc fun _ => η).clipBelow x).wordIntegral v‖ ≤ X ^ n ∧
        ‖((M.trunc fun _ => η).clipAbove x).wordIntegral v‖ ≤ X ^ n)
    {m : ℕ} (w : Fin m → Fin M.c × Fin M.c) (hw : ∀ i, (w i).1 ≠ (w i).2)
    (z : ℂ) (hz : ReducedSpace.of ℂ (wordDiagram M.up w) = 0 → z = 0) :
    ‖M.truncFamily.wordVariation w η * z‖ ≤
      m * (2 * (C * (4 / Real.sqrt η + 4 / δ ^ 2) * X ^ (m - 1) * ‖z‖)) := by
  have hterm : ∀ k : Fin m,
      ‖(if M.truncFamily.pairLo (w k) η < M.truncFamily.pairHi (w k) η then
          M.truncFamily.endCoeff (w k) (M.truncFamily.pairHi (w k)) η *
              (M.truncFamily.pic η).cutIntegral w k (M.truncFamily.pairHi (w k) η) -
            M.truncFamily.endCoeff (w k) (M.truncFamily.pairLo (w k)) η *
              (M.truncFamily.pic η).cutIntegral w k (M.truncFamily.pairLo (w k) η)
        else 0) * z‖ ≤ 2 * (C * (4 / Real.sqrt η + 4 / δ ^ 2) * X ^ (m - 1) * ‖z‖) := by
    intro k
    split_ifs with hlt
    · rw [Picture.pairLo_truncFamily, Picture.pairHi_truncFamily] at hlt
      have hU := M.norm_endCoeff_pairHi_mul_le hC hδ hη hX0 halt hhi hlo hdiff hgap hB hX w hw k
        hlt z hz
      have hV := M.norm_endCoeff_pairLo_mul_le hC hδ hη hX0 halt hhi hlo hdiff hgap hB hX w hw k
        hlt z hz
      have e1 : (M.truncFamily.pic η).cutIntegral w k (M.truncFamily.pairHi (w k) η) =
          (M.trunc fun _ => η).cutIntegral w k (min (M.hi (w k).1) (M.hi (w k).2) - η) := by
        rw [Picture.pairHi_truncFamily]
        rfl
      have e2 : (M.truncFamily.pic η).cutIntegral w k (M.truncFamily.pairLo (w k) η) =
          (M.trunc fun _ => η).cutIntegral w k (max (M.lo (w k).1) (M.lo (w k).2) + η) := by
        rw [Picture.pairLo_truncFamily]
        rfl
      rw [e1, e2, sub_mul, two_mul]
      exact (norm_sub_le _ _).trans (add_le_add hU hV)
    · rw [zero_mul, norm_zero]
      positivity
  unfold PictureFamily.wordVariation
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => hterm k).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### The sum over the words -/

/-- The sign of a word has norm one. -/
theorem norm_wordSign {c m : ℕ} (up : Fin c → Bool) (w : Fin m → Fin c × Fin c) :
    ‖((wordSign up w : ℤ) : ℂ)‖ = 1 := by
  unfold wordSign
  rw [Int.cast_prod, norm_prod]
  refine Finset.prod_eq_one fun j _ => ?_
  cases up (w j).1 <;> cases up (w j).2 <;> simp

/-- A power of `1 + |log η|` is at most a constant times `η ^ (-1/4)` for `0 < η < 1`. -/
theorem exists_one_add_abs_log_pow_le (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η ∈ Ioo (0 : ℝ) 1,
      (1 + |Real.log η|) ^ n ≤ C * η ^ (-(1 / 4) : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, zero_le_one, fun η hη => ?_⟩
    rw [pow_zero, one_mul]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hη.1 hη.2.le (by norm_num)
  · have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hεpos : (0 : ℝ) < 1 / (4 * n) := by positivity
    refine ⟨(1 + 1 / (1 / (4 * n) : ℝ)) ^ n, by positivity, fun η hη => ?_⟩
    have hinv : (0 : ℝ) ≤ η⁻¹ := inv_nonneg.mpr hη.1.le
    have hlog : |Real.log η| = Real.log η⁻¹ := by
      rw [abs_of_neg (Real.log_neg hη.1 hη.2), Real.log_inv]
    have h1 : Real.log η⁻¹ ≤ η⁻¹ ^ (1 / (4 * n) : ℝ) / (1 / (4 * n)) :=
      Real.log_le_rpow_div hinv hεpos
    have h2 : 1 ≤ η⁻¹ ^ (1 / (4 * n) : ℝ) :=
      Real.one_le_rpow ((one_le_inv₀ hη.1).mpr hη.2.le) hεpos.le
    have h3 : 1 + |Real.log η| ≤ (1 + 1 / (1 / (4 * n) : ℝ)) * η⁻¹ ^ (1 / (4 * n) : ℝ) := by
      rw [hlog]
      calc 1 + Real.log η⁻¹ ≤ η⁻¹ ^ (1 / (4 * n) : ℝ) +
            η⁻¹ ^ (1 / (4 * n) : ℝ) / (1 / (4 * n)) := add_le_add h2 h1
        _ = (1 + 1 / (1 / (4 * n) : ℝ)) * η⁻¹ ^ (1 / (4 * n) : ℝ) := by ring
    have h4 : (η⁻¹ ^ (1 / (4 * n) : ℝ)) ^ n = η ^ (-(1 / 4) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hinv, Real.inv_rpow hη.1.le,
        ← Real.rpow_neg hη.1.le]
      congr 1
      field_simp
    calc (1 + |Real.log η|) ^ n ≤
          ((1 + 1 / (1 / (4 * n) : ℝ)) * η⁻¹ ^ (1 / (4 * n) : ℝ)) ^ n :=
          pow_le_pow_left₀ (by positivity) h3 n
      _ = (1 + 1 / (1 / (4 * n) : ℝ)) ^ n * η ^ (-(1 / 4) : ℝ) := by rw [mul_pow, h4]

/-- Along a family of pictures of Morse knots, the position of an edge at a time of the family
is differentiable in the height at the heights of the edge. -/
theorem PictureFamily.IsMorseLikeOn.differentiableAt_pos {F : PictureFamily} {Λ : Set ℝ}
    (h : F.IsMorseLikeOn Λ) {u : ℝ} (hu : u ∈ Λ) (e : Fin F.c) (t : ℝ)
    (ht : (F.pic u).Alive e t) : DifferentiableAt ℝ ((F.pic u).pos e) t := by
  have h1 : ContDiffOn ℝ ∞ (fun t => F.pos e u t) (Ioo (F.lo e u) (F.hi e u)) :=
    (h.smooth e).comp (contDiff_prodMk_right u).contDiffOn (fun t ht => ⟨hu, ht.1, ht.2⟩)
  exact (h1.differentiableOn (by simp)).differentiableAt (Ioo_mem_nhds ht.1 ht.2)

/-! ### The estimate -/

/-- **The boundary terms of the variation in the size of the cut.** Along a family of pictures
of Morse knots over a compact interval of times, the boundary terms of the derivative, in the
size `η` of the cut, of the part of degree `m` of the integral of the cut-off picture are at
most `C η ^ (-3/4)`, with a constant that does not depend on the time. -/
theorem PictureFamily.IsMorseLikeOn.exists_norm_termVariation_truncFamily_le {F : PictureFamily}
    {Λ : Set ℝ} (hΛ : IsOpen Λ) (h : F.IsMorseLikeOn Λ) {a b : ℝ} (hΛab : Icc a b ⊆ Λ) (m : ℕ)
    (ℓ : ReducedSpace ℂ 1 →ₗ[ℂ] ℂ) :
    ∃ C η₀ : ℝ, 0 < η₀ ∧ ∀ u ∈ Icc a b, ∀ η ∈ Ioo 0 η₀,
      ‖ℓ ((F.pic u).truncFamily.termVariation m η)‖ ≤ C * η ^ (-(3 / 4) : ℝ) := by
  obtain ⟨C₁, hC₁, hB⟩ := h.exists_form_bound hΛ hΛab
  obtain ⟨C₂, η₂, hC₂, hη₂, hL⟩ := h.exists_log_bound hΛ hΛab
  obtain ⟨f, δ, hδ, hf, -, -⟩ := h.tips
  obtain ⟨C₃, hC₃, hlog⟩ := exists_one_add_abs_log_pow_le (m - 1)
  refine ⟨‖((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m‖ *
      (m * (2 * (C₁ * (4 + 4 / δ ^ 2) * (C₂ ^ (m - 1) * C₃) *
        ∑ w : Fin m → Fin F.c × Fin F.c, ‖ℓ (ReducedSpace.of ℂ (wordDiagram F.up w))‖))),
    min η₂ 1, lt_min hη₂ one_pos, fun u hu η hη => ?_⟩
  have hη0 : 0 < η := hη.1
  have hη2 : η < η₂ := hη.2.trans_le (min_le_left _ _)
  have hη1 : η < 1 := hη.2.trans_le (min_le_right _ _)
  have huΛ : u ∈ Λ := hΛab hu
  have hX0 : 0 ≤ C₂ * (1 + |Real.log η|) := by positivity
  -- the boundary terms of one word
  have key : ∀ w : Fin m → Fin F.c × Fin F.c, (∀ j, (w j).1 < (w j).2) →
      ‖(F.pic u).truncFamily.wordVariation w η *
          ℓ (ReducedSpace.of ℂ (wordDiagram F.up w))‖ ≤
        m * (2 * (C₁ * (4 / Real.sqrt η + 4 / δ ^ 2) *
          (C₂ * (1 + |Real.log η|)) ^ (m - 1) *
            ‖ℓ (ReducedSpace.of ℂ (wordDiagram F.up w))‖)) := fun w hw =>
    (F.pic u).norm_wordVariation_truncFamily_mul_le hC₁.le hδ hη0 hX0 h.up_succ
      (h.hi_succ u huΛ) (h.lo_succ u huΛ) (h.differentiableAt_pos huΛ)
      (fun e => ((hf e).2 u huΛ).2.1) (hB u hu)
      (fun n v x => ⟨(hL u hu η ⟨hη0, hη2⟩ n v x).2.1, (hL u hu η ⟨hη0, hη2⟩ n v x).2.2⟩) w
      (fun i => (hw i).ne) _ (fun h0 => (congrArg ℓ h0).trans (map_zero ℓ))
  -- the powers of the size of the cut
  have hpow : C₁ * (4 / Real.sqrt η + 4 / δ ^ 2) * (C₂ * (1 + |Real.log η|)) ^ (m - 1) ≤
      C₁ * (4 + 4 / δ ^ 2) * (C₂ ^ (m - 1) * C₃) * η ^ (-(3 / 4) : ℝ) := by
    have h1 : 1 ≤ η ^ (-(1 / 2) : ℝ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hη0 hη1.le (by norm_num)
    have h2 : 4 / Real.sqrt η + 4 / δ ^ 2 ≤ (4 + 4 / δ ^ 2) * η ^ (-(1 / 2) : ℝ) := by
      have h3 : 4 / Real.sqrt η = 4 * η ^ (-(1 / 2) : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_neg hη0.le, div_eq_mul_inv]
      have h4 : 4 / δ ^ 2 ≤ 4 / δ ^ 2 * η ^ (-(1 / 2) : ℝ) :=
        le_mul_of_one_le_right (by positivity) h1
      rw [h3, add_mul]
      exact add_le_add le_rfl h4
    have h5 : (C₂ * (1 + |Real.log η|)) ^ (m - 1) ≤
        C₂ ^ (m - 1) * C₃ * η ^ (-(1 / 4) : ℝ) := by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hlog η ⟨hη0, hη1⟩) (by positivity)
    have h6 : η ^ (-(1 / 2) : ℝ) * η ^ (-(1 / 4) : ℝ) = η ^ (-(3 / 4) : ℝ) := by
      rw [← Real.rpow_add hη0]
      norm_num
    calc C₁ * (4 / Real.sqrt η + 4 / δ ^ 2) * (C₂ * (1 + |Real.log η|)) ^ (m - 1)
        ≤ C₁ * ((4 + 4 / δ ^ 2) * η ^ (-(1 / 2) : ℝ)) *
            (C₂ ^ (m - 1) * C₃ * η ^ (-(1 / 4) : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 hC₁.le) h5 (by positivity) (by positivity)
      _ = C₁ * (4 + 4 / δ ^ 2) * (C₂ ^ (m - 1) * C₃) * η ^ (-(3 / 4) : ℝ) := by
          rw [← h6]
          ring
  -- the sum over the words
  have hsum : ‖ℓ (∑ w : Fin m → Fin F.c × Fin F.c, if ∀ j, (w j).1 < (w j).2 then
        (((wordSign F.up w : ℤ) : ℂ) * (F.pic u).truncFamily.wordVariation w η) •
          ReducedSpace.of ℂ (wordDiagram F.up w)
      else 0)‖ ≤
      m * (2 * (C₁ * (4 / Real.sqrt η + 4 / δ ^ 2) * (C₂ * (1 + |Real.log η|)) ^ (m - 1) *
        ∑ w : Fin m → Fin F.c × Fin F.c, ‖ℓ (ReducedSpace.of ℂ (wordDiagram F.up w))‖)) := by
    rw [map_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
    split_ifs with hw
    · rw [map_smul, smul_eq_mul, mul_assoc, norm_mul, norm_wordSign, one_mul]
      exact key w hw
    · rw [map_zero, norm_zero]
      positivity
  have hS : 0 ≤ ∑ w : Fin m → Fin F.c × Fin F.c,
      ‖ℓ (ReducedSpace.of ℂ (wordDiagram F.up w))‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  show ‖ℓ (((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m •
      ∑ w : Fin m → Fin F.c × Fin F.c, if ∀ j, (w j).1 < (w j).2 then
        (((wordSign F.up w : ℤ) : ℂ) * (F.pic u).truncFamily.wordVariation w η) •
          ReducedSpace.of ℂ (wordDiagram F.up w)
      else 0)‖ ≤ _
  rw [map_smul, smul_eq_mul, norm_mul]
  refine (mul_le_mul_of_nonneg_left (hsum.trans ?_) (norm_nonneg _)).trans_eq
    (mul_assoc _ _ _).symm
  calc (m : ℝ) * (2 * (C₁ * (4 / Real.sqrt η + 4 / δ ^ 2) *
          (C₂ * (1 + |Real.log η|)) ^ (m - 1) *
        ∑ w : Fin m → Fin F.c × Fin F.c, ‖ℓ (ReducedSpace.of ℂ (wordDiagram F.up w))‖))
      ≤ m * (2 * (C₁ * (4 + 4 / δ ^ 2) * (C₂ ^ (m - 1) * C₃) * η ^ (-(3 / 4) : ℝ) *
        ∑ w : Fin m → Fin F.c × Fin F.c, ‖ℓ (ReducedSpace.of ℂ (wordDiagram F.up w))‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpow hS) zero_le_two) (Nat.cast_nonneg m)
    _ = m * (2 * (C₁ * (4 + 4 / δ ^ 2) * (C₂ ^ (m - 1) * C₃) *
        ∑ w : Fin m → Fin F.c × Fin F.c, ‖ℓ (ReducedSpace.of ℂ (wordDiagram F.up w))‖)) *
          η ^ (-(3 / 4) : ℝ) := by ring

end Invariance

end Kontsevich

end
