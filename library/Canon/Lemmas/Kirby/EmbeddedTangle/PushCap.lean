/-
A maximum is pushed through the disk of a dotted unknot.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.PushedArc
import Canon.Lemmas.Kirby.EmbeddedTangle.RingCrossing
import Canon.Lemmas.Kirby.EmbeddedTangle.RingTurn

/-!
# Pushing a maximum through a disk

A maximum between vertical strands crosses a flat round disk twice.  In a piece of a surface to
which the framing is normal it is the graph of a function, so it is pulled down under the disk by
an isotopy when the disk is left out, and by a push when the disk is there.  Then the disk, which
only vertical strands pierce, is moved up.

## Main definitions

* `Kirby.CubeTangle.capPiece`: the piece of a surface in which the maximum moves.

## Main results

* `Kirby.CubeTangle.isIsotopic_of_column`: a flat round disk is moved along vertical strands.
* `Kirby.CubeTangle.exists_isPush_of_maximum`: a maximum is pulled down under a disk.
* `Kirby.CubeTangle.exists_isPush_of_isRow`: a maximum is pushed through the disk of a dotted unknot
  round a row of strands.
-/

open CategoryTheory MonoidalCategory Function Set TangleB Curve
open FurtherNotions.KirbyHandles FurtherNotions.KirbyHandles.Undotted FurtherNotions.KirbySteps
open scoped ContDiff

noncomputable section

namespace Kirby.CubeTangle

variable {X Y Z : Finset ℝ}

/-- **A flat round disk is moved to another height** along vertical strands. -/
theorem isIsotopic_of_column {K K' : CubeTangle X Y} {I : Set ℝ} (hI : IsOpen I)
    (hI' : I.OrdConnected) (hI01 : I ⊆ Ioo 0 1)
    (hK : ∀ x y, ∀ z ∈ I, (x, y, z) ∈ K.undotted ↔ x ∈ Z ∧ y = 0) {x r s t : ℝ}
    (hr : 0 < r ∧ r < 1) (hx : 0 < x - r ∧ x + r < 1) (hs : s ∈ I) (ht : t ∈ I)
    (hu : K'.undotted = K.undotted) (hd : K.disks = {flatDisk x r s})
    (hd' : K'.disks = {flatDisk x r t}) : K.IsIsotopic K' := by
  let L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (.snd ℝ ℝ (ℝ × ℝ))).prod
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (.snd ℝ ℝ (ℝ × ℝ))).prod (.fst ℝ ℝ (ℝ × ℝ)))
  have hLi : Injective L := fun p q e => by
    obtain ⟨h1, h2, h3⟩ := (Prod.mk.inj e).imp_right Prod.mk.inj
    exact Prod.ext h3 (Prod.ext h1 h2)
  have hT : IsTube K.undotted L (I ×ˢ (Ioo 0 1 ×ˢ Ioo (-1) 1))
      ((fun e => (e, 0)) '' (Z : Set ℝ)) := by
    refine ⟨hI.prod (isOpen_Ioo.prod isOpen_Ioo), L.contDiff.contDiffOn, hLi.injOn, fun q _ => ?_,
      Z.finite_toSet.image _, fun q hq => ?_, fun q _ _ => ?_⟩
    · rw [L.fderiv]
      exact ⟨hLi, LinearMap.injective_iff_surjective.1 hLi⟩
    · refine (hK _ _ _ hq.1).trans ⟨fun h => ⟨_, h.1, Prod.ext rfl h.2.symm⟩, ?_⟩
      rintro ⟨e, he, h⟩
      have h1 : e = q.2.1 := congrArg Prod.fst h
      exact ⟨h1.subst (motive := (· ∈ Z)) he, (congrArg Prod.snd h).symm⟩
    · rw [L.fderiv]
      rfl
  let D : Set (ℝ × ℝ) := {w | (w.1 - x) ^ 2 + w.2 ^ 2 ≤ r ^ 2}
  have hDQ : D ⊆ Ioo 0 1 ×ˢ Ioo (-1) 1 := fun w hw => by
    have h1 := abs_le.1 (abs_le_of_sq_le_sq (a := w.1 - x) (b := r)
      (by linarith [sq_nonneg w.2, hw.out]) hr.1.le)
    have h2 := abs_le.1 (abs_le_of_sq_le_sq (a := w.2) (b := r)
      (by linarith [sq_nonneg (w.1 - x), hw.out]) hr.1.le)
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, by linarith [h2.1], by linarith [h2.2]⟩
  have hD : IsCompact D := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_le (by fun_prop) continuous_const) ?_
    exact ((Metric.isBounded_Ioo 0 1).prod (Metric.isBounded_Ioo (-1) 1)).subset hDQ
  have hLD : ∀ u, L '' ({u} ×ˢ D) = flatDisk x r u := fun u => by
    ext ⟨a, b, c⟩
    constructor
    · rintro ⟨⟨t, w⟩, ⟨rfl, h⟩, e⟩
      obtain ⟨rfl, rfl, rfl⟩ := (Prod.mk.inj e).imp_right Prod.mk.inj
      exact ⟨h, rfl⟩
    · rintro ⟨h, rfl⟩
      exact ⟨(c, a, b), ⟨rfl, h⟩, rfl⟩
  refine hT.isIsotopic (fun q hq => ?_) hD (s := s) (t := t)
    (prod_mono (hI'.uIcc_subset hs ht) hDQ) (𝒟 := ∅) (by simp) hu ?_ ?_
  · exact ⟨hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2, hI01 hq.1⟩
  · rw [hLD, hd, insert_empty_eq]
  · rw [hLD, hd', insert_empty_eq]

/-- The points of a maximum in a bent strip. -/
theorem bentStrip_mem (t : ℝ) : |(bentStrip (t, 7 / 16, 0)).1 - 1 / 2| ≤ 1 / 16 ∧
    1 / 2 + min t (1 - t) / 4 ≤ (bentStrip (t, 7 / 16, 0)).2.2 ∧
      (bentStrip (t, 7 / 16, 0)).2.2 ≤ 41 / 64 := by
  have h1 := bend_abscissa_mem (C := 1 / 2) (p := (7 / 16, t)) (by norm_num)
  have h2 := smoothHump_le_bendMap_snd id (C := 1 / 2) (p := (7 / 16, t)) (by norm_num)
  have h3 := bendMap_snd_le id (C := 1 / 2) (p := (7 / 16, t)) (by norm_num)
  have h4 := (min_le_smoothHump t).trans h2
  norm_num at h1 h3
  refine ⟨abs_le.2 ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [bentStrip, bendMap, id] at * <;> linarith

/-- The abscissa, at the height `h`, of a point over the parameter `t` of a maximum. -/
def capShear (t h : ℝ) : ℝ :=
  1 / 2 + ((bentStrip (t, 7 / 16, 0)).1 - 1 / 2) * (1 + h - (bentStrip (t, 7 / 16, 0)).2.2)

theorem exists_hasDerivAt_capShear (t : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    ∃ d > 0, HasDerivAt (capShear · h) d t := by
  set S := smoothStep t
  set S' := deriv smoothStep t
  set c := Real.cos (Real.pi * S) with hc
  set s := Real.sin (Real.pi * S) with hs
  have h1 : HasDerivAt (fun t => bendMap id (1 / 2) (7 / 16, t)) (1 / 16 * s * (Real.pi * S'),
      1 - 2 * S + (1 - 2 * t) * S' + 1 / 16 * c * (Real.pi * S')) t := by
    refine (hasDerivAt_bendMap isIncrDiffeo_id (1 / 2) (7 / 16) t).congr_deriv ?_
    rw [fderiv_bendMap_snd isIncrDiffeo_id, deriv_id'']
    refine Prod.ext ?_ ?_ <;> simp only <;> ring
  have h2 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h1
  have h3 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h1
  refine ⟨_, ?_, ((h2.sub_const (1 / 2)).mul
    (((h3.div_const 4).const_add (1 / 2)).const_sub (1 + h))).const_add (1 / 2)⟩
  have h4 : 0 < 1 + h - (1 / 2 + (bendMap id (1 / 2) (7 / 16, t)).2 / 4) := by
    have h := bendMap_snd_le id (C := 1 / 2) (p := (7 / 16, t)) (by norm_num)
    norm_num at h
    linarith
  have h5 : (bendMap id (1 / 2) (7 / 16, t)).1 - 1 / 2 = -(1 / 16 * c) := by
    simp only [bendMap, id, hc]
    ring
  have h6 : 0 ≤ Real.pi * S' := mul_nonneg Real.pi_pos.le (deriv_smoothStep_nonneg t)
  have h7 : 0 ≤ s := sin_bendAngle_nonneg t
  change 0 < 1 / 16 * s * (Real.pi * S') *
    (1 + h - (1 / 2 + (bendMap id (1 / 2) (7 / 16, t)).2 / 4)) +
      ((bendMap id (1 / 2) (7 / 16, t)).1 - 1 / 2) *
        -((1 - 2 * S + (1 - 2 * t) * S' + 1 / 16 * c * (Real.pi * S')) / 4)
  rw [h5]
  set F := 1 + h - (1 / 2 + (bendMap id (1 / 2) (7 / 16, t)).2 / 4)
  have h8 : 0 ≤ 1 / 16 * s * (Real.pi * S') * F :=
    mul_nonneg (mul_nonneg (by positivity) h6) h4.le
  obtain ht | rfl | ht := lt_trichotomy t (1 / 2)
  · have h9 : 0 < c := cos_bendAngle_pos ht
    have h10 : 0 < 1 - 2 * S := by linarith [smoothStep_lt_half ht]
    have h11 : 0 ≤ (1 - 2 * t) * S' := mul_nonneg (by linarith) (deriv_smoothStep_nonneg t)
    have h12 : 0 ≤ 1 / 16 * c * (Real.pi * S') := mul_nonneg (by positivity) h6
    have h13 := mul_pos h9 (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg h10 h11) h12)
    linarith
  · have h9 : c = 0 := cos_bendAngle_half
    have h10 : s = 1 := by
      rw [hs, show S = 1 / 2 from smoothStep_eq_half_iff.2 rfl, mul_one_div, Real.sin_pi_div_two]
    have h11 : 0 < S' := by
      rw [show S' = _ from smoothStep_hasDerivAt_half.deriv]
      norm_num
    rw [h9, h10]
    have h12 := mul_pos (mul_pos Real.pi_pos h11) h4
    linarith
  · have h9 : c < 0 := cos_bendAngle_neg ht
    have h10 : 1 - 2 * S < 0 := by linarith [half_lt_smoothStep ht]
    have h11 : (1 - 2 * t) * S' ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (deriv_smoothStep_nonneg t)
    have h12 : 1 / 16 * c * (Real.pi * S') ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) h6
    have h13 := mul_pos_of_neg_of_neg h9 (add_neg_of_neg_of_nonpos
      (add_neg_of_neg_of_nonpos h10 h11) h12)
    linarith

theorem strictMono_capShear {h : ℝ} (hh : 0 ≤ h) : StrictMono (capShear · h) :=
  strictMono_of_deriv_pos fun t => by
    obtain ⟨d, hd, h⟩ := exists_hasDerivAt_capShear t hh
    rwa [h.deriv]

/-- A flat piece in which a maximum is the graph of a function. -/
def capPiece (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (capShear (1 / 2 + 2 * q.1) (7 / 16 + 3 / 8 * q.2), 0, 7 / 16 + 3 / 8 * q.2)

/-- The piece lies near the middle of the cube. -/
theorem capPiece_mem {q : ℝ × ℝ} (hq : q ∈ Icc (-1) 1) :
    |(capPiece q).1 - 1 / 2| < 1 / 8 ∧ (capPiece q).2.2 ∈ Ioo 0 1 := by
  obtain ⟨⟨hq1, hq2⟩, hq3, hq4⟩ : (-1 ≤ q.1 ∧ -1 ≤ q.2) ∧ q.1 ≤ 1 ∧ q.2 ≤ 1 := hq
  obtain ⟨h1, h2, h3⟩ := bentStrip_mem (1 / 2 + 2 * q.1)
  have h4 : -3 / 2 ≤ min (1 / 2 + 2 * q.1) (1 - (1 / 2 + 2 * q.1)) :=
    le_min (by linarith) (by linarith)
  have h5 : |1 + (7 / 16 + 3 / 8 * q.2) - (bentStrip (1 / 2 + 2 * q.1, 7 / 16, 0)).2.2| < 2 :=
    abs_lt.2 ⟨by linarith, by linarith⟩
  refine ⟨?_, by simp only [capPiece]; linarith, by simp only [capPiece]; linarith⟩
  rw [capPiece, capShear, add_sub_cancel_left, abs_mul]
  calc _ ≤ 1 / 16 * |_| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ < 1 / 16 * 2 := mul_lt_mul_of_pos_left h5 (by norm_num)
    _ = 1 / 8 := by norm_num

theorem isFlatPiece_capPiece : IsFlatPiece capPiece (Icc (-1) 1) := by
  let G : ℝ × ℝ → ℝ := fun q => capShear (1 / 2 + 2 * q.1) (7 / 16 + 3 / 8 * q.2)
  have hb : ContDiff ℝ ∞ fun q : ℝ × ℝ => bentStrip (1 / 2 + 2 * q.1, 7 / 16, 0) :=
    contDiff_bentStrip.comp (by fun_prop)
  have hG : ContDiff ℝ ∞ G := contDiff_const.add ((hb.fst.sub contDiff_const).mul
    ((by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ => 1 + (7 / 16 + 3 / 8 * q.2)).sub hb.snd.snd))
  have hz : ∀ q ∈ Icc (-1 : ℝ × ℝ) 1, 0 ≤ 7 / 16 + 3 / 8 * q.2 := fun q hq =>
    (capPiece_mem hq).2.1.le
  refine ⟨hG.prodMk (contDiff_const.prodMk (by fun_prop)), fun q hq q' _ e => ?_, fun q hq => ?_,
    fun q hq => ?_⟩
  · have h1 : q.2 = q'.2 := by
      have h := congrArg (fun p => p.2.2) e
      simp only [capPiece] at h
      linarith
    have h2 := congrArg Prod.fst e
    simp only [capPiece, ← h1] at h2
    have h3 := (strictMono_capShear (hz q hq)).injective h2
    exact Prod.ext (by linarith) h1
  · obtain ⟨h1, h2⟩ := capPiece_mem hq
    obtain ⟨h3, h4⟩ := abs_lt.1 h1
    exact ⟨by linarith, by linarith, by simp [capPiece], by simp [capPiece], h2⟩
  · have hGq := (hG.differentiable (by simp) q).hasFDerivAt
    have h1 : HasFDerivAt (proj ∘ capPiece)
        ((fderiv ℝ G q).prod ((3 / 8 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
      hGq.prodMk ((hasFDerivAt_snd.const_mul _).const_add _)
    obtain ⟨d, hd, h2⟩ := exists_hasDerivAt_capShear (1 / 2 + 2 * q.1) (hz q hq)
    have h3 : fderiv ℝ G q (1, 0) = d * (2 * 1) :=
      (HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, q.2)) q.1 hGq
        ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).unique
        (HasDerivAt.comp (h₂ := (capShear · (7 / 16 + 3 / 8 * q.2))) q.1 h2
          (((hasDerivAt_id q.1).const_mul 2).const_add (1 / 2)))
    rw [h1.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨h4, h5⟩ := Prod.ext_iff.1 hv
    have h6 : v.2 = 0 := by simpa using h5
    have h7 : v = v.1 • ((1 : ℝ), (0 : ℝ)) := Prod.ext (by simp) (by simp [h6])
    have h8 : v.1 * (d * (2 * 1)) = 0 := by
      rw [← h3, ← smul_eq_mul, ← map_smul, ← h7]
      exact h4
    exact Prod.ext ((mul_eq_zero.1 h8).resolve_right (by positivity)) h6

/-- In the flat piece a maximum that crosses the level `0` twice is the graph of `g`, and it is
pulled down to the graph of `f`. -/
theorem exists_capPiece_graphs : ∃ f g : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧
    (∀ x, capPiece (x, g x) = bentStrip (1 / 2 + 2 * x, 7 / 16, 0)) ∧
    (∀ x, 1 / 2 ≤ |x| → f x = g x) ∧
    (∀ x ∈ Icc (-1 : ℝ) 1, f x ∈ Ioc (-1) (-1 / 12) ∧ g x ∈ Ioo (-1) 1) ∧
      {x ∈ Icc (-1 : ℝ) 1 | g x = 0}.ncard = 2 := by
  let g : ℝ → ℝ := fun x => ((bentStrip (1 / 2 + 2 * x, 7 / 16, 0)).2.2 - 7 / 16) * (8 / 3)
  let f : ℝ → ℝ := fun x => g x - smoothStep (4 * g x + 1) * (g x + 1 / 12)
  have hb : ContDiff ℝ ∞ fun x : ℝ => bentStrip (1 / 2 + 2 * x, 7 / 16, 0) :=
    contDiff_bentStrip.comp (by fun_prop)
  have hg : ContDiff ℝ ∞ g := (hb.snd.snd.sub contDiff_const).mul contDiff_const
  have h1 : ∀ x, 1 / 2 - 4 / 3 * |x| ≤ g x ∧ g x < 1 := fun x => by
    obtain ⟨-, h2, h3⟩ := bentStrip_mem (1 / 2 + 2 * x)
    have h4 : 1 / 2 - 2 * |x| ≤ min (1 / 2 + 2 * x) (1 - (1 / 2 + 2 * x)) :=
      le_min (by linarith [neg_abs_le x]) (by linarith [le_abs_self x])
    exact ⟨by simp only [g]; linarith, by simp only [g]; linarith⟩
  have h2 : ∀ x, 1 / 12 ≤ |x| → g x = 1 / 2 - 4 / 3 * |x| := fun x hx => by
    rcases le_abs'.1 hx with h | h
    · rw [abs_of_nonpos (by linarith)]
      simp only [g, bentStrip]
      rw [bendMap_half_of_le (by linarith)]
      ring
    · rw [abs_of_nonneg (by linarith)]
      simp only [g, bentStrip]
      rw [bendMap_half_of_ge (by linarith)]
      ring
  refine ⟨f, g, hg.sub ((smoothStep_contDiff.comp ((contDiff_const.mul hg).add
    contDiff_const)).mul (hg.add contDiff_const)), hg, fun x => ?_, fun x hx => ?_, fun x hx => ?_,
    ?_⟩
  · have h3 : 7 / 16 + 3 / 8 * g x = (bentStrip (1 / 2 + 2 * x, 7 / 16, 0)).2.2 := by
      simp only [g]
      ring
    simp [capPiece, capShear, h3, bentStrip]
  · simp only [f]
    rw [smoothStep_of_le (by linarith [h2 x (by linarith)]), zero_mul, sub_zero]
  · have h3 : |x| ≤ 1 := abs_le.2 hx
    obtain ⟨h4, h5⟩ := h1 x
    refine ⟨?_, by linarith, h5⟩
    rcases le_total (g x) (-1 / 12) with h | h
    · have h6 := smoothStep_nonneg (4 * g x + 1)
      have h7 := smoothStep_le_one (4 * g x + 1)
      exact ⟨by simp only [f]; nlinarith, by simp only [f]; nlinarith⟩
    · have h6 : f x = -1 / 12 := by
        simp only [f]
        rw [smoothStep_of_ge (by linarith)]
        ring
      rw [h6]
      norm_num
  · have h3 : {x ∈ Icc (-1 : ℝ) 1 | g x = 0} = {-3 / 8, 3 / 8} := by
      have h4 : ∀ {x}, |x| = 3 / 8 → x ∈ Icc (-1 : ℝ) 1 ∧ g x = 0 := fun {x} hx =>
        ⟨abs_le.1 (hx.trans_le (by norm_num)), by rw [h2 x (by linarith), hx]; norm_num⟩
      ext x
      constructor
      · rintro ⟨-, hx⟩
        have h5 := h2 x (by linarith [(h1 x).1])
        obtain h6 | h6 := eq_or_eq_neg_of_abs_eq (a := x) (b := 3 / 8) (by linarith)
        · exact Or.inr h6
        · exact Or.inl (h6.trans (neg_div _ _).symm)
      · rintro (rfl | rfl)
        · exact h4 (by norm_num)
        · exact h4 (by norm_num)
    rw [h3, ncard_pair (by norm_num)]

/-- **A maximum is pulled down** under a disk that it crosses twice. -/
theorem exists_isPush_of_maximum {P : CubeTangle X Y} (hPd : P.disks = ∅)
    (hY : ∀ e ∈ Y, 1 / 8 ≤ |e - 1 / 2| ∧ |e - 1 / 2| < 1 / 3)
    (hP : ∀ q, q ∈ P.undotted ↔ (q.1 ∈ Y ∧ q.2.1 = 0 ∧ q.2.2 ∈ Icc 0 1) ∨
      ∃ t ∈ Icc (-2 : ℝ) 3, q = bentStrip (t, 7 / 16, 0)) :
    ∃ P' L : CubeTangle X Y, P.IsIsotopic P' ∧ P'.disks = ∅ ∧ L.undotted = P'.undotted ∧
      L.disks = {flatDisk (1 / 2) (1 / 3) (7 / 16)} ∧
      (∀ x y, ∀ z ∈ Ioo (13 / 32 : ℝ) 1, (x, y, z) ∈ L.undotted ↔ x ∈ Y ∧ y = 0) ∧
      ∀ K : CubeTangle X Y, K.undotted = P.undotted → K.disks = L.disks → L.IsPush K := by
  obtain ⟨f, g, hf, hg, hpg, hfg, hI, hcard⟩ := exists_capPiece_graphs
  have hmem : ∀ {u : ℝ → ℝ} {x : ℝ}, x ∈ Icc (-1 : ℝ) 1 → u x ∈ Icc (-1 : ℝ) 1 →
      capPiece (x, u x) ∈ capPiece '' Icc (-1) 1 := fun hx hu =>
    mem_image_of_mem _ ⟨⟨hx.1, hu.1⟩, hx.2, hu.2⟩
  have hfar : ∀ {q : ℝ × ℝ × ℝ}, q.1 ∈ Y → q ∉ capPiece '' Icc (-1) 1 := by
    rintro _ hq ⟨ξ, hξ, rfl⟩
    exact (capPiece_mem hξ).1.not_ge (hY _ hq).1
  have hfI : ∀ x ∈ Icc (-1 : ℝ) 1, g x ∈ Icc (-1) 1 ∧ f x ∈ Icc (-1) 1 := fun x hx => by
    obtain ⟨h1, h2⟩ := hI x hx
    exact ⟨Ioo_subset_Icc_self h2, h1.1.le, by linarith [h1.2]⟩
  have hPg : P.undotted ∩ capPiece '' Icc (-1) 1 = capPiece '' graphOver 1 g := by
    ext q
    constructor
    · rintro ⟨hq, ξ, hξ, rfl⟩
      obtain h | ⟨t, -, h⟩ := (hP _).1 hq
      · exact absurd (mem_image_of_mem _ hξ) (hfar h.1)
      · have h1 : capShear (1 / 2 + 2 * ξ.1) (capPiece ξ).2.2 = capShear t (capPiece ξ).2.2 := by
          change (capPiece ξ).1 = _
          rw [h]
          simp [capShear]
        have h2 := (strictMono_capShear (capPiece_mem hξ).2.1.le).injective h1
        exact ⟨_, ⟨ξ.1, ⟨hξ.1.1, hξ.2.1⟩, rfl⟩, by rw [hpg, h2, h]⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨(hP _).2 (Or.inr ⟨_, ⟨by linarith [hx.1], by linarith [hx.2]⟩, hpg x⟩),
        hmem hx (hfI x hx).1⟩
  obtain ⟨P', hPP', hPd', hPa⟩ := exists_agreeOutside isFlatPiece_capPiece hg hf hfI
    (fun x hx => (hfg x hx).symm) hPg hPd
  -- above the maximum there are only vertical strands
  have hPm' : ∀ x y, ∀ z ∈ Ioo (13 / 32 : ℝ) 1, (x, y, z) ∈ P'.undotted ↔ x ∈ Y ∧ y = 0 := by
    intro x y z hz
    constructor
    · intro h
      by_cases h1 : (x, y, z) ∈ capPiece '' Icc (-1) 1
      · obtain ⟨_, ⟨ξ, hξ, rfl⟩, e⟩ := hPa.2.2.subset ⟨h, h1⟩
        have h2 : 7 / 16 + 3 / 8 * f ξ = z := congrArg (fun p => p.2.2) e
        linarith [hz.1, (hI ξ hξ).1.2]
      · obtain h2 | ⟨t, -, e⟩ := (hP _).1 (hPa.1.superset ⟨h, h1⟩).1
        · exact ⟨h2.1, h2.2.1⟩
        · have h2 : z = (bentStrip (t, 7 / 16, 0)).2.2 := congrArg (fun p => p.2.2) e
          by_cases ht : (t - 1 / 2) / 2 ∈ Icc (-1 : ℝ) 1
          · have h3 := hmem ht (hfI _ ht).1
            rw [hpg, show 1 / 2 + 2 * ((t - 1 / 2) / 2) = t by ring, ← e] at h3
            exact absurd h3 h1
          rcases lt_or_ge ((t - 1 / 2) / 2) (-1) with h3 | h3
          · simp only [bentStrip] at h2
            rw [bendMap_half_of_le (by linarith)] at h2
            linarith [hz.1]
          · have h4 : 1 < (t - 1 / 2) / 2 := not_le.1 fun h => ht ⟨h3, h⟩
            simp only [bentStrip] at h2
            rw [bendMap_half_of_ge (by linarith)] at h2
            linarith [hz.1]
    · rintro ⟨hx, rfl⟩
      exact (hPa.1.subset ⟨(hP _).2 (Or.inl ⟨hx, rfl, by linarith [hz.1], hz.2.le⟩), hfar hx⟩).1
  have hv : P'.toKirbyTangle.IsVerticalAt (7 / 16) := P'.toKirbyTangle.isVerticalAt_of_lines
    (ζ₀ := 13 / 32) (ζ₁ := 1) (by norm_num) (by norm_num) fun q hq h0 h1 => by
      have h2 := (hPm' q.1 q.2.1 q.2.2 ⟨h0, h1⟩).1 hq
      exact ⟨h2.2, fun z h3 h4 _ _ => (hPm' _ _ z ⟨h3, h4⟩).2 ⟨h2.1, rfl⟩⟩
  obtain ⟨L, hL, hLd, hLr⟩ := P'.exists_disks_eq_flatDisk (x := 1 / 2) (r := 1 / 3) (z := 7 / 16)
    (by norm_num) (by norm_num) (by norm_num) hv fun p hp hz =>
      (hY _ ((hPm' p.1 p.2.1 p.2.2 (by rw [hz]; norm_num)).1 hp).1).2.ne
  have hdisk : ∀ ξ ∈ Icc (-1 : ℝ × ℝ) 1, ((capPiece ξ).1 - 1 / 2) ^ 2 + (capPiece ξ).2.1 ^ 2 <
      (1 / 3) ^ 2 := fun ξ hξ => by
    have h1 := sq_lt_sq' (by linarith [(abs_lt.1 (capPiece_mem hξ).1).1])
      ((abs_lt.1 (capPiece_mem hξ).1).2.trans (by norm_num : (1 / 8 : ℝ) < 1 / 3))
    exact (add_eq_left.2 (zero_pow two_ne_zero)).trans_lt h1
  refine ⟨P', L, hPP', hPd', hL, hLd, hL ▸ hPm', fun K hK hKd => ⟨capPiece, f, g,
    flatDisk (1 / 2) (1 / 3) (7 / 16), hLd ▸ mem_singleton _, isFlatPiece_capPiece, hKd, ?_, ?_,
    fun Δ hΔ hne => absurd (hLd.subset hΔ) hne, hf, hg, hfg, fun x hx => ?_, hcard, ?_⟩⟩
  · rw [hLr, disjoint_left]
    rintro _ ⟨h1, -⟩ ⟨ξ, hξ, rfl⟩
    exact (hdisk ξ hξ).ne h1
  · ext q
    constructor
    · rintro ⟨⟨ξ, hξ, rfl⟩, -, h1⟩
      have h2 : 7 / 16 + 3 / 8 * ξ.2 = 7 / 16 := h1
      exact ⟨ξ, ⟨hξ, by linarith⟩, rfl⟩
    · rintro ⟨ξ, ⟨hξ, h1⟩, rfl⟩
      exact ⟨mem_image_of_mem _ hξ, (hdisk ξ hξ).le, by simp [capPiece, h1]⟩
  · obtain ⟨h1, h2⟩ := hI x hx
    exact ⟨⟨h1.1, by linarith [h1.2]⟩, h2⟩
  · rw [AgreeOutside, hL, hK]
    exact ⟨hPa.1.symm, hPa.2.2, hPa.2.1⟩

/-- **A maximum is pushed through the disk of a dotted unknot** round a row of strands. -/
theorem exists_isPush_of_isRow {C K K' : CubeTangle X Y} {R : CubeTangle X X} {R' : CubeTangle Y Y}
    (hX : ∀ e ∈ X, e ∈ Ioo (0 : ℝ) 1) (hXY : ∀ e, e ∈ X ↔ e ∈ Y ∨ e = 7 / 16 ∨ 1 - e = 7 / 16)
    (hY : ∀ e ∈ Y, 1 / 8 ≤ |e - 1 / 2| ∧ |e - 1 / 2| < 1 / 3) (hC : C.disks = ∅)
    (hCu : C.undotted = {p | p.1 ∈ Y ∧ p.2.1 = 0 ∧ p.2.2 ∈ Icc 0 1} ∪ bentLine (7 / 16))
    (hR : R.IsRow (1 / 2) (1 / 3) (7 / 8)) (hR' : R'.IsRow (1 / 2) (1 / 3) (7 / 8))
    (hK : R.IsStack C K) (hK' : C.IsStack R' K') : ∃ L, K'.IsIsotopic L ∧ L.IsPush K := by
  obtain ⟨V, hV, hVu⟩ := exists_isPlain_strands hX rfl
  obtain ⟨V', hV', hVu'⟩ := exists_isPlain_strands (fun e he => hX e ((hXY e).2 (Or.inl he))) rfl
  obtain ⟨P, hP⟩ := exists_isStack V C
  have hPm : ∀ q, q ∈ P.undotted ↔ (q.1 ∈ Y ∧ q.2.1 = 0 ∧ q.2.2 ∈ Icc 0 1) ∨
      ∃ t ∈ Icc (-2 : ℝ) 3, q = bentStrip (t, 7 / 16, 0) := fun ⟨x, y, z⟩ => by
    have h1 : z ∈ Icc (0 : ℝ) 1 ↔ 2 * z ∈ Icc (0 : ℝ) 1 ∨ 2 * z - 1 ∈ Icc (0 : ℝ) 1 := by
      constructor
      · intro h
        rcases le_total z (1 / 2) with h1 | h1
        · exact Or.inl ⟨by linarith [h.1], by linarith⟩
        · exact Or.inr ⟨by linarith, by linarith [h.2]⟩
      · rintro (h | h) <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [hP.mem_undotted_iff, hVu, hCu, exists_eq_bentStrip_iff, h1]
    simp only [mem_ofPred_eq, mem_union, hXY]
    rw [or_and_right, or_or_or_comm, ← and_or_left, ← and_or_left]
  obtain ⟨P', L, hPP', hPd', hL, hLd, hLm, hpush⟩ := exists_isPush_of_maximum
    (by rw [hP.2, hV.1, hC, image_empty, image_empty, union_empty]) hY hPm
  have hKL := hpush K (by rw [hK.1, hP.1, hR.1, hVu]) (by
    rw [hK.2, hR.2, hC, hLd, image_singleton, image_empty, union_empty, image_lower_flatDisk]
    norm_num)
  -- the disk is moved up
  obtain ⟨L₁, hL₁⟩ := exists_isStack L V'
  obtain ⟨L₂, hL₂⟩ := exists_isStack P' R'
  have h12 : L₁.IsIsotopic L₂ := by
    refine isIsotopic_of_column (Z := Y) (I := Ioo (13 / 64) 1) (x := 1 / 2) (r := 1 / 3)
      (s := 7 / 32) (t := 15 / 16) isOpen_Ioo ordConnected_Ioo
      (Ioo_subset_Ioo_left (by norm_num)) (fun x y z hz => ?_) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ ?_ ?_
    · rw [hL₁.mem_undotted_iff, hVu']
      constructor
      · rintro (h | h)
        · obtain h1 | h1 := (mem_Icc_of_mem_undotted h).2.lt_or_eq
          · exact (hLm x y _ ⟨by linarith [hz.1], h1⟩).1 h
          · simp only at h1
            rwa [h1, mem_undotted_one_iff] at h
        · exact ⟨h.1, h.2.1⟩
      · intro h
        rcases lt_or_ge (2 * z) 1 with h1 | h1
        · exact Or.inl ((hLm x y _ ⟨by linarith [hz.1], h1⟩).2 h)
        · exact Or.inr ⟨h.1, h.2, by linarith, by linarith [hz.2]⟩
    · rw [hL₂.1, hL₁.1, hL, hR'.1, hVu']
    · rw [hL₁.2, hLd, hV'.1, image_singleton, image_empty, union_empty, image_lower_flatDisk]
      norm_num
    · rw [hL₂.2, hPd', hR'.2, image_singleton, image_empty, empty_union, image_upper_flatDisk]
      norm_num
  exact ⟨L, (hK'.isIsotopic_of_lower hL₂ ((hP.isIsotopic_of_strands_below hVu hV.1).trans
    hPP')).trans (h12.symm.trans (hL₁.isIsotopic_of_strands_above hVu' hV'.1).symm), hKL⟩

end Kirby.CubeTangle

end
