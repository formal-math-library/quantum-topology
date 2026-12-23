/-
The points of the push-off of a string link along a horizontal framing, in terms of the edges of a
string picture.
-/
import Canon.Lemmas.Kontsevich.Milnor.BridgeChords
import Canon.Lemmas.Kontsevich.PushOff.Feet
import Canon.Lemmas.Kontsevich.PushOff.Forms

/-!
# The points of a string link and of its push-off

Let the string picture `M` present a framed string link with a horizontal framing. The push-off
has the same heights as the string link, so at a regular level its points are the push-offs of the
points of the edges. This file gives the signs, the slopes and the forms of the chords between the
string link and its push-off, and the diagram of such chords.

## Main results

* `Kontsevich.PushOff.isPairLevel_iff`: the regular levels of the pair.
* `Kontsevich.PushOff.sign_mul_sign_mul_pairForm`: the signed form of a chord of the pair.
* `Kontsevich.PushOff.isPairFeetOf_iff`: the diagram of the chords of a word of pairs of edges.
-/

noncomputable section

namespace Kontsevich.PushOff

open Milnor Milnor.StringPicture Set stringLinkIntegral Invariance
open scoped ContDiff

variable {m d : ℕ} {F : FramedTangleB m 0} {M : StringPicture m} {a b : Fin M.c → ℝ} {ε : ℝ}

/-! ### Heights and derivatives -/

/-- The push-off along a horizontal framing has the heights of the string link. -/
theorem height_pushed (hF : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (F.arcFrame i s).2.2 = 0) (ε : ℝ) (i : Fin m)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : height (pushed F ε) i s = F.toTangleB.arcHeight i s := by
  change F.toTangleB.arcHeight i s + ε * (F.arcFrame i s).2.2 = _
  rw [hF i s hs, mul_zero, add_zero]

theorem deriv_height_pushed (hF : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (F.arcFrame i s).2.2 = 0) (ε : ℝ)
    (i : Fin m) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    deriv (height (pushed F ε) i) s = deriv (F.toTangleB.arcHeight i) s := by
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with x hx
  exact height_pushed hF ε i (Ioo_subset_Icc_self hx)

/-- A level is regular for a string link and its push-off along a horizontal framing if it is
regular for the string link. -/
theorem isPairLevel_iff (hF : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (F.arcFrame i s).2.2 = 0) (ε τ : ℝ) :
    IsPairLevel F.height F.arc (pushed F ε) τ ↔ IsRegularLevel F.toTangleB τ := by
  constructor
  · rintro ⟨h0, h1, h⟩
    exact ⟨h0, h1, fun i s hs => (h i s hs).1⟩
  · rintro ⟨h0, h1, h⟩
    refine ⟨h0, h1, fun i s hs => ⟨h i s hs, fun hh => ?_⟩⟩
    rw [height_pushed hF ε i hs] at hh
    rw [deriv_height_pushed hF ε i
      (F.toTangleB.mem_Ioo_of_arcHeight_mem_Ioo i hs (by rw [hh]; exact ⟨h0, h1⟩))]
    exact h i s hs hh

/-- The complex coordinate of the framing vectors is a smooth function of the parameter. -/
theorem contDiff_planar_arcFrame (F : FramedTangleB m 0) (i : Fin m) :
    ContDiff ℝ ∞ (planar F.arcFrame i) := by
  have h := F.arcFrame_contDiff i
  exact Complex.equivRealProdCLM.symm.contDiff.comp
    ((contDiff_fst.comp h).prodMk (contDiff_fst.comp (contDiff_snd.comp h)))

theorem planar_pushed (F : FramedTangleB m 0) (ε : ℝ) (i : Fin m) (s : ℝ) :
    planar (pushed F ε) i s = planar F.arc i s + ε * planar F.arcFrame i s := by
  refine Complex.ext ?_ ?_ <;> simp [planar, pushed]

/-- The derivative of the parameter of the point of an edge with respect to the height. -/
theorem hasDerivAt_edgeParam {T : TangleB m 0} (hP : M.PresentsBy T a b) {e : Fin M.c} {t : ℝ}
    (ht : M.Alive e t) :
    HasDerivAt (edgeParam M T a b e)
      (deriv (T.arcHeight (M.strand e)) (edgeParam M T a b e t))⁻¹ t := by
  have h0 := hP.deriv_ne e _ (hP.edgeParam_mem ht)
  have h1 : HasDerivAt (edgeParam M T a b e) (deriv (edgeParam M T a b e) t) t :=
    ((hP.contDiffAt_edgeParam ht).differentiableAt (by simp)).hasDerivAt
  have h2 : HasDerivAt (T.arcHeight (M.strand e))
      (deriv (T.arcHeight (M.strand e)) (edgeParam M T a b e t)) (edgeParam M T a b e t) :=
    (((TangleB.contDiff_arcHeight T (M.strand e)).differentiable (by simp)) _).hasDerivAt
  have h3 : HasDerivAt (fun x : ℝ => x) (deriv (T.arcHeight (M.strand e)) (edgeParam M T a b e t) *
      deriv (edgeParam M T a b e) t) t := by
    refine (h2.comp t h1).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    exact (hP.arcHeight_edgeParam ⟨hx.1, hx.2⟩).symm
  rwa [← eq_inv_of_mul_eq_one_right (h3.unique (hasDerivAt_id t))]

/-- The derivative of the framing vector at the point of an edge with respect to the height. -/
theorem hasDerivAt_edgeFrame (hP : M.PresentsBy F.toTangleB a b) {e : Fin M.c} {t : ℝ}
    (ht : M.Alive e t) :
    HasDerivAt (edgeFrame F M a b e)
      (deriv (planar F.arcFrame (M.strand e)) (edgeParam M F.toTangleB a b e t) /
        deriv (F.toTangleB.arcHeight (M.strand e)) (edgeParam M F.toTangleB a b e t)) t := by
  have h1 := (((contDiff_planar_arcFrame F (M.strand e)).differentiable (by simp))
    (edgeParam M F.toTangleB a b e t)).hasDerivAt
  have h := HasDerivAt.scomp t h1 (hasDerivAt_edgeParam hP ht)
  rw [Complex.real_smul, Complex.ofReal_inv, ← div_eq_inv_mul] at h
  exact h

/-- The slope of the push-off at the point of an edge. -/
theorem slope_pushed (hF : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (F.arcFrame i s).2.2 = 0)
    (hP : M.PresentsBy F.toTangleB a b) (ε : ℝ) {e : Fin M.c} {t : ℝ} (ht : M.Alive e t) :
    slope (pushed F ε) (edgePoint M F.toTangleB a b e t) =
      deriv (M.pos e) t + ε * deriv (edgeFrame F M a b e) t := by
  have hx := hP.edgeParam_mem ht
  have hx' : edgeParam M F.toTangleB a b e t ∈ Ioo (0 : ℝ) 1 :=
    ⟨(hP.mem e).1.trans_lt hx.1, hx.2.trans_le (hP.mem e).2.2⟩
  have h1 : HasDerivAt (planar F.arc (M.strand e)) (deriv (planar F.arc (M.strand e))
      (edgeParam M F.toTangleB a b e t)) (edgeParam M F.toTangleB a b e t) :=
    (((TangleB.contDiff_planar F.toTangleB (M.strand e)).differentiable (by simp)) _).hasDerivAt
  have h2 := (((contDiff_planar_arcFrame F (M.strand e)).differentiable (by simp))
    (edgeParam M F.toTangleB a b e t)).hasDerivAt
  have h3 : deriv (planar (pushed F ε) (M.strand e)) (edgeParam M F.toTangleB a b e t) =
      deriv (planar F.arc (M.strand e)) (edgeParam M F.toTangleB a b e t) +
        ε * deriv (planar F.arcFrame (M.strand e)) (edgeParam M F.toTangleB a b e t) := by
    rw [funext (planar_pushed F ε (M.strand e))]
    exact (h1.add (h2.const_mul (ε : ℂ))).deriv
  rw [(hasDerivAt_edgeFrame hP ht).deriv, ← hP.slope_edgePoint ht]
  change deriv (planar (pushed F ε) (M.strand e)) (edgeParam M F.toTangleB a b e t) /
      deriv (height (pushed F ε) (M.strand e)) (edgeParam M F.toTangleB a b e t) =
    deriv (planar F.arc (M.strand e)) (edgeParam M F.toTangleB a b e t) /
      deriv (F.toTangleB.arcHeight (M.strand e)) (edgeParam M F.toTangleB a b e t) + _
  rw [deriv_height_pushed hF ε _ hx', h3]
  ring

/-- The signed form of a chord from the point of an edge to the push-off of the point of an edge. -/
theorem sign_mul_sign_mul_pairForm (hF : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (F.arcFrame i s).2.2 = 0)
    (hP : M.PresentsBy F.toTangleB a b) (ε : ℝ) {e f : Fin M.c} {t : ℝ} (he : M.Alive e t)
    (hf : M.Alive f t) :
    sign F.arc (edgePoint M F.toTangleB a b e t) *
        sign (pushed F ε) (edgePoint M F.toTangleB a b f t) *
        pairForm F.arc (pushed F ε)
          (edgePoint M F.toTangleB a b e t, edgePoint M F.toTangleB a b f t) =
      M.dir e * M.dir f * pushForm F M a b ε (e, f) t := by
  have hx := hP.edgeParam_mem hf
  have hx' : edgeParam M F.toTangleB a b f t ∈ Ioo (0 : ℝ) 1 :=
    ⟨(hP.mem f).1.trans_lt hx.1, hx.2.trans_le (hP.mem f).2.2⟩
  have h1 : sign F.arc (edgePoint M F.toTangleB a b e t) = M.dir e := hP.sign_edgePoint he
  have h2 : sign (pushed F ε) (edgePoint M F.toTangleB a b f t) = M.dir f := by
    rw [← hP.sign_edgePoint hf]
    change (if deriv (height (pushed F ε) (M.strand f)) (edgeParam M F.toTangleB a b f t) < 0
      then (-1 : ℂ) else 1) = _
    rw [deriv_height_pushed hF ε _ hx']
    rfl
  have h3 : slope F.arc (edgePoint M F.toTangleB a b e t) = deriv (M.pos e) t :=
    hP.slope_edgePoint he
  have h4 : planar F.arc (edgePoint M F.toTangleB a b e t).1 (edgePoint M F.toTangleB a b e t).2 =
      M.pos e t := hP.planar_edgePoint he
  have h5 : planar (pushed F ε) (edgePoint M F.toTangleB a b f t).1
      (edgePoint M F.toTangleB a b f t).2 = M.pos f t + ε * edgeFrame F M a b f t := by
    rw [planar_pushed, ← hP.planar_edgePoint hf]
    rfl
  rw [h1, h2, pairForm, h3, slope_pushed hF hP ε hf, h4, h5, pushForm, sub_add_eq_sub_sub,
    sub_add_eq_sub_sub]

/-! ### The diagram of the chords of a word -/

/-- The lists of the feet of a word of pairs of edges, where the second foot of a chord that joins
an edge to itself comes right behind the first one. -/
def pairFeet (M : StringPicture m) (w : Fin d → Fin M.c × Fin M.c) :
    Fin m → List (Fin d × Bool) := fun i =>
  (M.wordFeet w i).map (flipChords fun j => decide ((w j).1 = (w j).2) && M.up (w j).1)

theorem ofFeet_pairFeet (w : Fin d → Fin M.c × Fin M.c) :
    ofFeet (pairFeet M w) = ofFeet (M.wordFeet w) :=
  ofFeet_flipChords _ _

/-- Renaming the feet of the chords that join an edge to itself does not change the edge of a
foot. -/
theorem footEdge_flipChords (w : Fin d → Fin M.c × Fin M.c) (f : Fin d × Bool) :
    M.footEdge w (flipChords (fun j => decide ((w j).1 = (w j).2) && M.up (w j).1) f) =
      M.footEdge w f := by
  obtain ⟨j, c⟩ := f
  by_cases h : (w j).1 = (w j).2
  · have hc : ∀ c, M.footEdge w (j, c) = (w j).1 := fun c => by
      cases c
      · exact footEdge_false w j
      · exact (footEdge_true w j).trans h.symm
    rw [flipChords_apply, hc, hc]
  · simp [flipChords_apply, h]

/-- The order of the feet of the chords of a word along the strings, at decreasing heights: feet at
the same point are listed in their order in the chord. -/
theorem toLex_foot_lt_iff (hP : M.PresentsBy F.toTangleB a b) (hmono : Monotone M.strand)
    {τ : Fin d → ℝ} (hτ : StrictAnti τ) {w : Fin d → Fin M.c × Fin M.c}
    (ha : ∀ j, M.Alive (w j).1 (τ j) ∧ M.Alive (w j).2 (τ j)) {f g : Fin d × Bool}
    (hfg : M.strand (M.footEdge w f) = M.strand (M.footEdge w g)) :
    toLex ((foot (fun j => (edgePoint M F.toTangleB a b (w j).1 (τ j),
        edgePoint M F.toTangleB a b (w j).2 (τ j))) f).2, f.2) <
      toLex ((foot (fun j => (edgePoint M F.toTangleB a b (w j).1 (τ j),
        edgePoint M F.toTangleB a b (w j).2 (τ j))) g).2, g.2) ↔
      FootLT M w (flipChords (fun j => decide ((w j).1 = (w j).2) && M.up (w j).1) f)
        (flipChords (fun j => decide ((w j).1 = (w j).2) && M.up (w j).1) g) := by
  have h1 := hP.toLex_edgePoint_lt_iff hmono (PresentsBy.alive_footEdge ha f)
    (PresentsBy.alive_footEdge ha g)
  have h2 := hP.toLex_edgePoint_lt_iff hmono (PresentsBy.alive_footEdge ha g)
    (PresentsBy.alive_footEdge ha f)
  rw [Prod.Lex.toLex_lt_toLex, hτ.lt_iff_gt, hτ.lt_iff_gt] at h1 h2
  rw [PresentsBy.foot_edgePoint, PresentsBy.foot_edgePoint, Prod.Lex.toLex_lt_toLex]
  unfold FootLT
  rw [footEdge_flipChords, footEdge_flipChords]
  set p := edgePoint M F.toTangleB a b (M.footEdge w f) (τ f.1) with hp
  set q := edgePoint M F.toTangleB a b (M.footEdge w g) (τ g.1) with hq
  have hpq : p.1 = q.1 := hfg
  simp only [hpq, lt_irrefl, true_and, false_or] at h1 h2
  rcases lt_trichotomy (M.footEdge w f) (M.footEdge w g) with h | h | h
  · simp only [h, h1.2 (Or.inl h), true_or]
  · rw [h] at h1 h2
    simp only [h, lt_irrefl, true_and, false_or] at h1 h2 ⊢
    rcases eq_or_ne f.1 g.1 with he | he
    · have h3 : p.2 = q.2 := by rw [hp, hq, h, he]
      rw [h3]
      simp only [lt_irrefl, true_and, false_or]
      obtain ⟨j, c⟩ := f
      obtain ⟨j', c'⟩ := g
      obtain rfl : j = j' := he
      rcases eq_or_ne c c' with hc | hc
      · subst hc
        simp
      · have h4 : (w j).1 = (w j).2 := by
          cases c <;> cases c'
          · exact absurd rfl hc
          · exact h
          · exact h.symm
          · exact absurd rfl hc
        have h5 : M.footEdge w (j, c') = (w j).1 := by
          cases c'
          · rfl
          · exact h4.symm
        have h6 : (decide ((w j).1 = (w j).2) && M.up (w j).1) = M.up (w j).1 := by
          rw [decide_eq_true h4, Bool.true_and]
        simp only [h5, flipChords_apply, h6, Prod.Lex.toLex_lt_toLex, lt_irrefl, true_and, false_or]
        cases M.up (w j).1 <;> cases c <;> cases c' <;> decide
    · have h3 : p.2 ≠ q.2 := fun h3 => by
        rw [h3] at h1 h2
        simp only [lt_irrefl, false_iff] at h1 h2
        rcases lt_or_gt_of_ne he with h4 | h4
        · split_ifs at h1 h2
          · exact h2 h4
          · exact h1 h4
        · split_ifs at h1 h2
          · exact h1 h4
          · exact h2 h4
      simp only [h1, h3, false_and, or_false, Prod.Lex.toLex_lt_toLex, flipChords_apply, he,
        he.symm]
  · have h3 := h2.2 (Or.inl h)
    simp only [h3.not_gt, h3.ne', h.not_gt, h.ne', false_and, or_self]

/-- The diagram of the chords of a word at decreasing heights. -/
theorem isPairFeetOf_iff (hP : M.PresentsBy F.toTangleB a b) (hmono : Monotone M.strand)
    {τ : Fin d → ℝ} (hτ : StrictAnti τ) {w : Fin d → Fin M.c × Fin M.c}
    (ha : ∀ j, M.Alive (w j).1 (τ j) ∧ M.Alive (w j).2 (τ j)) (W : Fin m → List (Fin d × Bool)) :
    IsPairFeetOf (fun j => (edgePoint M F.toTangleB a b (w j).1 (τ j),
        edgePoint M F.toTangleB a b (w j).2 (τ j))) W ↔ pairFeet M w = W := by
  set σ := flipChords fun j => decide ((w j).1 = (w j).2) && M.up (w j).1 with hσ
  have hstr : ∀ f : Fin d × Bool, (foot (fun j => (edgePoint M F.toTangleB a b (w j).1 (τ j),
      edgePoint M F.toTangleB a b (w j).2 (τ j))) f).1 = M.strand (M.footEdge w f) := fun f => by
    rw [PresentsBy.foot_edgePoint]
    rfl
  constructor
  · intro hW
    have hmem : ∀ i f, f ∈ W i ↔ M.strand (M.footEdge w f) = i := fun i f => by
      rw [(hW i).2 f, hstr]
    have h : (fun i => (W i).map σ) = M.wordFeet w := by
      refine eq_wordFeet (fun i f => ?_) fun i => ?_
      · rw [List.mem_map]
        constructor
        · rintro ⟨g, hg, rfl⟩
          rw [hσ, footEdge_flipChords]
          exact (hmem i g).1 hg
        · intro hf
          refine ⟨σ f, (hmem i _).2 ?_, flipChords_flipChords _ f⟩
          rw [hσ, footEdge_flipChords]
          exact hf
      · rw [List.pairwise_map]
        exact (hW i).1.imp_of_mem fun {f g} hf hg h => (toLex_foot_lt_iff hP hmono hτ ha
          (((hmem i f).1 hf).trans ((hmem i g).1 hg).symm)).1 h
    funext i
    rw [pairFeet, ← h, List.map_map, ← hσ]
    exact (List.map_congr_left fun f _ => flipChords_flipChords _ f).trans (List.map_id _)
  · rintro rfl i
    have hmem : ∀ f, f ∈ pairFeet M w i ↔ M.strand (M.footEdge w f) = i := fun f => by
      rw [pairFeet, List.mem_map]
      constructor
      · rintro ⟨g, hg, rfl⟩
        rw [footEdge_flipChords]
        exact mem_wordFeet.1 hg
      · intro hf
        refine ⟨σ f, mem_wordFeet.2 ?_, flipChords_flipChords _ f⟩
        rw [hσ, footEdge_flipChords]
        exact hf
    refine ⟨?_, fun f => by rw [hmem, hstr]⟩
    refine List.Pairwise.imp_of_mem (fun {f g} hf hg h => (toLex_foot_lt_iff hP hmono hτ ha
      (((hmem f).1 hf).trans ((hmem g).1 hg).symm)).2 h) ?_
    rw [pairFeet, List.pairwise_map]
    refine (pairwise_wordFeet w i).imp fun {f g} h => ?_
    rwa [flipChords_flipChords, flipChords_flipChords]

end Kontsevich.PushOff

end
