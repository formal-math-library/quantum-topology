/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Garside.PermBraid
import Canon.Lemmas.FurtherTheorems.SLnInjective.BottomLayer
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositiveBraids
import Canon.Lemmas.FurtherTheorems.SLnInjective.VerticesCups

/-!
# The framed tangles of a sink next to a source

A sink next to a source is a combination of pictures: the braid of a permutation, laid into one arm
of a tube that is bent like a cup.  For two and for three strands each of them is the picture of a
framed tangle, a positive braid on the left ends of nested cups.

## Main definitions

* `FurtherTheorems.SLnInjective.armPerm`: the permutation of the braid in the left arm, in the order of
  the abscissas.

## Main results

* `FurtherTheorems.SLnInjective.image_cupPicture_arms`: the picture above the turn of the tube.
* `FurtherTheorems.SLnInjective.cupPicture_inter_turn`: the picture in the turn of the tube.
* `FurtherTheorems.SLnInjective.exists_braidSlab`: the framed tangle above the turn.
* `FurtherTheorems.SLnInjective.exists_cupBraid`: the whole framed tangle.
* `FurtherTheorems.SLnInjective.invCount_armPerm`: the number of crossings.
-/

open scoped Manifold ContDiff
open Set Skein WebPicture TangleB CategoryTheory MonoidalCategory Real

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {n : ℕ}

/-- The function whose graph is the `i`-th strand of the braid of `σ`. -/
def braidGraph (σ : Equiv.Perm (Fin n)) (i : Fin n) (t : ℝ) : ℝ :=
  strandPos n i + (strandPos n (σ i) - strandPos n i) * smoothTransition ((t + 1) / 2)

/-- The height of the `i`-th strand of a braid. -/
def braidHeight (i : Fin n) (t : ℝ) : ℝ :=
  ((i : ℝ) + 1) / n * hill t

/-- The `i`-th strand of the braid of `σ` in an arm of the tube, as a curve over the height above
the turn. -/
def armCurve (b c : Bool) (σ : Equiv.Perm (Fin n)) (i : Fin n) (z : ℝ) : ℝ × ℝ :=
  (2 - dirSign c * (dirSign b +
      braidGraph σ i (dirSign c * (16 * z + 2) - 4 * dirSign b) / 4),
    -braidHeight i (dirSign c * (16 * z + 2) - 4 * dirSign b) / 4)

/-- The arms of the tube are straight. -/
theorem tubeMap_arm (b c : Bool) {s : ℝ} (hs : 1 / 2 ≤ s) (y h : ℝ) :
    tubeMap b !₂[dirSign c * s, y, h] =
      boxCoord (2 - dirSign c * (dirSign b + y / 4), -h / 4, s / 16 - 1 / 8) + !₂[5 / 8, 2, 0] := by
  have h1 : tubeSide (dirSign c * s) = dirSign c := by
    cases c
    · rw [tubeSide_of_le_neg (by simp [dirSign]; linarith)]
      rfl
    · rw [tubeSide_of_le (by simpa [dirSign] using hs)]
      rfl
  have h2 : dirSign c * dirSign c = 1 := by cases c <;> norm_num [dirSign]
  ext i
  fin_cases i
  · simp [tubeMap, boxCoord_apply, h1]
    linear_combination ((s + dirSign b * y / 4 + 1) / 16) * h2
  · simp [tubeMap, boxCoord_apply, h1]
    ring
  · simp [tubeMap, boxCoord_apply]
    ring

/-- The `i`-th strand of the braid of `σ` in the tube. -/
def tubeCurve (b : Bool) (σ : Equiv.Perm (Fin n)) (i : Fin n) (t : ℝ) : Space :=
  tubeMap b !₂[t, braidGraph σ i (t - 4 * dirSign b), braidHeight i (t - 4 * dirSign b)]

/-- The strands of a braid are smooth. -/
theorem contDiff_braidGraph (σ : Equiv.Perm (Fin n)) (i : Fin n) : ContDiff ℝ ∞ (braidGraph σ i) :=
  contDiff_const.add (contDiff_const.mul
    (smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)))

/-- The heights of the strands of a braid are smooth. -/
theorem contDiff_braidHeight (i : Fin n) : ContDiff ℝ ∞ (braidHeight i) :=
  contDiff_const.mul contDiff_hill

/-- The velocity of a strand over the first coordinate. -/
theorem hasDerivAt_strand {y h : ℝ → ℝ} (hy : ContDiff ℝ ∞ y) (hh : ContDiff ℝ ∞ h) (t : ℝ) :
    HasDerivAt (fun t => (!₂[t, y t, h t] : Space)) !₂[1, deriv y t, deriv h t] t :=
  EuclideanSurface.hasDerivAt_vec3 (hasDerivAt_id t) (hy.differentiable (by simp) t).hasDerivAt
    (hh.differentiable (by simp) t).hasDerivAt

/-- A strand over the first coordinate consists of rays. -/
theorem framedPoints_strand {y h : ℝ → ℝ} (hy : ContDiff ℝ ∞ y) (hh : ContDiff ℝ ∞ h) :
    framedPoints (spaceCurve fun t => !₂[t, y t, h t]) univ =
      ⋃ t : ℝ, upRay !₂[t, y t, h t] !₂[1, deriv y t, deriv h t] := by
  rw [framedPoints_spaceCurve uniqueDiffOn_univ fun t _ =>
    (hasDerivAt_strand hy hh t).differentiableAt]
  ext x
  simp only [mem_iUnion, Subtype.exists, mem_univ, exists_true_left]
  exact exists_congr fun t => by rw [(hasDerivAt_strand hy hh t).deriv]

/-- Strands in the tube consist of rays. -/
theorem image_tubeMap_framedPoints (b : Bool) {y h : ℝ → ℝ} (hy : ContDiff ℝ ∞ y)
    (hh : ContDiff ℝ ∞ h) : tangentPairMap (J' := 𝓡 3) (tubeMap b) ''
      framedPoints (spaceCurve fun t => !₂[t, y t, h t]) univ =
        ⋃ t, upRay (tubeMap b !₂[t, y t, h t]) (deriv (fun t => tubeMap b !₂[t, y t, h t]) t) := by
  rw [framedPoints_strand hy hh, image_iUnion]
  refine iUnion_congr fun t => ?_
  have h1 := ((contDiff_tubeMap b).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_strand hy hh t)
  rw [tangentPairMap_image_upRay (b := 1 / 4) (c := 0) (by norm_num)
    (by rw [fderiv_tubeMap_upVector, zero_smul, add_zero])]
  exact congrArg (upRay _) h1.deriv.symm

/-- Strands moved in their direction. -/
theorem image_stretch_framedPoints (r : ℝ) {y h : ℝ → ℝ} (hy : ContDiff ℝ ∞ y)
    (hh : ContDiff ℝ ∞ h) : tangentPairMap (J' := 𝓡 3) (stretch fun t => t + r) ''
      framedPoints (spaceCurve fun t => !₂[t, y t, h t]) univ =
        framedPoints (spaceCurve fun t => !₂[t, y (t - r), h (t - r)]) univ := by
  have hr : ContDiff ℝ ∞ fun t : ℝ => t + r := contDiff_id.add contDiff_const
  have hs : ContDiff ℝ ∞ fun t : ℝ => t - r := contDiff_id.sub contDiff_const
  have hf (q v : Space) : fderiv ℝ (stretch fun t => t + r) q v = v := by
    rw [fderiv_stretch hr]
    ext i
    fin_cases i <;> simp
  rw [framedPoints_strand hy hh, framedPoints_strand (y := fun t => y (t - r))
    (h := fun t => h (t - r)) (hy.comp hs) (hh.comp hs), image_iUnion]
  refine (iUnion_congr fun t => ?_).trans ((Equiv.addRight r).surjective.iUnion_comp _)
  rw [tangentPairMap_image_upRay (b := 1) (c := 0) one_pos
    (by rw [hf, one_smul, zero_smul, add_zero]), hf]
  simp only [stretch, Equiv.coe_addRight, deriv_comp_sub_const, add_sub_cancel_right]
  rfl

/-- The strands in the tube are smooth. -/
theorem contDiff_tubeCurve (b : Bool) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ContDiff ℝ ∞ (tubeCurve b σ i) := by
  have h : ContDiff ℝ ∞ fun t : ℝ => t - 4 * dirSign b := contDiff_id.sub contDiff_const
  refine (contDiff_tubeMap b).comp (contDiff_euclidean.2 fun j => ?_)
  fin_cases j
  exacts [contDiff_id, (contDiff_braidGraph σ i).comp h, (contDiff_braidHeight i).comp h]

/-- The picture of the braid in the tube consists of rays. -/
theorem cupPicture_eq (b : Bool) (σ : Equiv.Perm (Fin n)) : cupPicture n b σ =
    ⋃ p : Fin n × ℝ, upRay (tubeCurve b σ p.1 p.2) (deriv (tubeCurve b σ p.1) p.2) := by
  have h : ContDiff ℝ ∞ fun t : ℝ => t - 4 * dirSign b := contDiff_id.sub contDiff_const
  have hb : braid σ = ⋃ i, framedPoints
    (spaceCurve fun t => !₂[t, braidGraph σ i t, braidHeight i t]) univ := rfl
  rw [cupPicture, hb, image_iUnion, image_iUnion, iUnion_prod']
  refine iUnion_congr fun i => ?_
  rw [image_stretch_framedPoints _ (contDiff_braidGraph σ i) (contDiff_braidHeight i)]
  exact image_tubeMap_framedPoints b ((contDiff_braidGraph σ i).comp h)
    ((contDiff_braidHeight i).comp h)

/-- In the arms of the tube the strands are graphs over the height. -/
theorem tubeCurve_arm (b c : Bool) (σ : Equiv.Perm (Fin n)) (i : Fin n) {z : ℝ} (hz : -3 / 32 ≤ z) :
    tubeCurve b σ i (dirSign c * (16 * z + 2)) =
      boxCoord ((armCurve b c σ i z).1, (armCurve b c σ i z).2, z) + !₂[5 / 8, 2, 0] := by
  rw [tubeCurve, tubeMap_arm b c (by linarith)]
  congr 3
  simp only [armCurve]
  congr 1
  ring

/-- The strands in the arms of the tube are smooth. -/
theorem contDiff_armCurve (b c : Bool) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ContDiff ℝ ∞ (armCurve b c σ i) := by
  have h : ContDiff ℝ ∞ fun z : ℝ => dirSign c * (16 * z + 2) - 4 * dirSign b :=
    (contDiff_const.mul ((contDiff_const.mul contDiff_id).add contDiff_const)).sub contDiff_const
  exact (contDiff_const.sub (contDiff_const.mul (contDiff_const.add
    (((contDiff_braidGraph σ i).comp h).div_const 4)))).prodMk
      (((contDiff_braidHeight i).comp h).neg.div_const 4)

/-- The velocity of a strand in an arm of the tube. -/
theorem deriv_tubeCurve_arm (b c : Bool) (σ : Equiv.Perm (Fin n)) (i : Fin n) {z : ℝ}
    (hz : -3 / 32 < z) : dirSign c • boxCoord ((deriv (armCurve b c σ i) z).1,
      (deriv (armCurve b c σ i) z).2, 1) =
        (16 : ℝ) • deriv (tubeCurve b σ i) (dirSign c * (16 * z + 2)) := by
  have h1 : HasDerivAt (fun z : ℝ => dirSign c * (16 * z + 2)) (dirSign c * 16) z := by
    simpa using (((hasDerivAt_id z).const_mul 16).add_const 2).const_mul (dirSign c)
  have h2 := ((contDiff_tubeCurve b σ i).differentiable (by simp) _).hasDerivAt.scomp z h1
  have h3 := ((contDiff_armCurve b c σ i).differentiable (by simp) z).hasDerivAt
  have h4 : HasDerivAt (fun z => ((armCurve b c σ i z).1, (armCurve b c σ i z).2, z))
      ((deriv (armCurve b c σ i) z).1, (deriv (armCurve b c σ i) z).2, 1) z :=
    h3.fst.prodMk (h3.snd.prodMk (hasDerivAt_id z))
  have h5 := (boxCoord.hasFDerivAt.comp_hasDerivAt z h4).add_const !₂[5 / 8, 2, 0]
  have h6 := h2.unique (h5.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds hz] with w hw using tubeCurve_arm b c σ i (le_of_lt hw)))
  have h7 : dirSign c * dirSign c = 1 := by cases c <;> norm_num [dirSign]
  refine (congrArg (dirSign c • ·) h6.symm).trans ?_
  rw [smul_smul, ← mul_assoc, h7, one_mul]

/-- Moved oriented framed points. -/
theorem tangentPairMap_sub (s : Space) :
    tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) (fun q : Space => q - s) = shiftPair (-s) := by
  funext x
  have hf : mfderiv (𝓡 3) (𝓡 3) (fun q : Space => q - s) x.1 = .id ℝ Space := by
    rw [mfderiv_eq_fderiv, fderiv_sub_const]
    exact fderiv_fun_id
  exact tangentPair_ext (sub_eq_add_neg _ _) (DFunLike.congr_fun hf x.2.1)
    (DFunLike.congr_fun hf x.2.2)

/-- The strands of a braid stay between its sides. -/
theorem abs_braidGraph_lt_one (σ : Equiv.Perm (Fin n)) (i : Fin n) (t : ℝ) :
    |braidGraph σ i t| < 1 := by
  have h := (convex_Ioo (-1 : ℝ) 1).add_smul_sub_mem (abs_lt.1 (abs_strandPos_lt_one i))
    (abs_lt.1 (abs_strandPos_lt_one (σ i)))
    ⟨smoothTransition.nonneg ((t + 1) / 2), smoothTransition.le_one ((t + 1) / 2)⟩
  rw [smul_eq_mul, mul_comm] at h
  exact abs_lt.2 h

/-- The turn of the tube is below `5/8`. -/
theorem tubeMap_zero_lt (b : Bool) {t y : ℝ} (ht : |t| < 2) (hy : |y| < 1) (h : ℝ) :
    tubeMap b !₂[t, y, h] 0 < 5 / 8 := by
  have h1 : t * tubeSide t ≤ |t| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg t) (abs_tubeSide_le_one t)
  have h2 : tubeSide t ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (abs_tubeSide_le_one t)
  have h3 : |dirSign b * y| < 1 := by rwa [abs_mul, abs_dirSign, one_mul]
  have h4 : 0 ≤ (1 + dirSign b * y / 4) * (1 - tubeSide t ^ 2) :=
    mul_nonneg (by linarith [(abs_lt.1 h3).1]) (sub_nonneg.2 h2)
  show 1 / 2 + (t * tubeSide t - (1 + dirSign b * y / 4) * (1 - tubeSide t ^ 2)) / 16 < 5 / 8
  linarith

/-- Every number has a sign. -/
theorem exists_eq_dirSign_mul_abs (t : ℝ) : ∃ c, t = dirSign c * |t| := by
  obtain h | h := abs_choice t
  · exact ⟨true, by rw [h]; simp [dirSign]⟩
  · exact ⟨false, by rw [h]; simp [dirSign]⟩

/-- **The braid in the arms of the tube** above the turn. -/
theorem image_cupPicture_arms (b : Bool) (σ : Equiv.Perm (Fin n)) :
    tangentPairMap (J' := 𝓡 3) (fun q => q - !₂[5 / 8, 2, 0]) ''
      (cupPicture n b σ ∩ pairsOver {q | 5 / 8 ≤ q 0 ∧ q 0 ≤ 1}) =
    ⋃ c, ⋃ i, ⋃ z : Icc (0 : ℝ) (3 / 8),
      upRay (boxCoord ((armCurve b c σ i z).1, (armCurve b c σ i z).2, z))
        (dirSign c • boxCoord ((deriv (armCurve b c σ i) z).1, (deriv (armCurve b c σ i) z).2, 1))
          := by
  have hray (c : Bool) (i : Fin n) {z : ℝ} (hz : 0 ≤ z) :
      upRay (boxCoord ((armCurve b c σ i z).1, (armCurve b c σ i z).2, z)) (dirSign c •
        boxCoord ((deriv (armCurve b c σ i) z).1, (deriv (armCurve b c σ i) z).2, 1)) =
      upRay (tubeCurve b σ i (dirSign c * (16 * z + 2)) + -!₂[5 / 8, 2, 0])
        (deriv (tubeCurve b σ i) (dirSign c * (16 * z + 2))) := by
    rw [deriv_tubeCurve_arm b c σ i (by linarith), upRay_smul _ _ (by norm_num),
      tubeCurve_arm b c σ i (by linarith), add_neg_cancel_right]
  have hbox (c : Bool) (i : Fin n) {z : ℝ} (hz : 0 ≤ z) :
      tubeCurve b σ i (dirSign c * (16 * z + 2)) 0 = 5 / 8 + z := by
    rw [tubeCurve_arm b c σ i (by linarith)]
    simp [boxCoord_apply, add_comm]
  rw [tangentPairMap_sub, cupPicture_eq, iUnion_upRay_inter_pairsOver, image_iUnion]
  simp only [shiftPair_image_upRay]
  ext x
  simp only [mem_iUnion, Subtype.exists, Prod.exists]
  constructor
  · rintro ⟨i, t, ht, hx⟩
    have h1 : 2 ≤ |t| := by
      by_contra h1
      exact ht.1.not_gt (tubeMap_zero_lt b (not_le.1 h1) (abs_braidGraph_lt_one σ i _) _)
    obtain ⟨c, hc⟩ := exists_eq_dirSign_mul_abs t
    obtain ⟨z, hz⟩ : ∃ z, |t| = 16 * z + 2 := ⟨(|t| - 2) / 16, by ring⟩
    have hz0 : 0 ≤ z := by linarith
    rw [hz] at hc
    subst hc
    refine ⟨c, i, z, ⟨hz0, ?_⟩, (hray c i hz0).symm ▸ hx⟩
    have h3 := ht.2
    rw [hbox c i hz0] at h3
    linarith
  · rintro ⟨c, i, z, hz, hx⟩
    refine ⟨i, _, ?_, hray c i hz.1 ▸ hx⟩
    show 5 / 8 ≤ tubeCurve b σ i _ 0 ∧ tubeCurve b σ i _ 0 ≤ 1
    rw [hbox c i hz.1]
    constructor <;> linarith [hz.1, hz.2]

/-! ### The framed tangles in the two arms -/

/-- Before the crossings a strand is at its first place, after them at its last place. -/
theorem braid_of_one_le_abs (σ : Equiv.Perm (Fin n)) (i : Fin n) {t : ℝ} :
    (t ≤ -1 → braidGraph σ i t = strandPos n i ∧ braidHeight i t = 0) ∧
      (1 ≤ t → braidGraph σ i t = strandPos n (σ i) ∧ braidHeight i t = 0) := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩
  · simp [braidGraph, smoothTransition.zero_of_nonpos (show (t + 1) / 2 ≤ 0 by linarith)]
  · rw [braidHeight, hill_of_one_le (le_abs.2 (Or.inr (by linarith))), mul_zero]
  · simp [braidGraph, smoothTransition.one_of_one_le (show 1 ≤ (t + 1) / 2 by linarith)]
  · rw [braidHeight, hill_of_one_le (le_abs.2 (Or.inl h)), mul_zero]

/-- Where two strands cross, their order changes, and the later one is higher. -/
theorem braid_crossing (σ : Equiv.Perm (Fin n)) {i k : Fin n} (hik : i < k) {t : ℝ}
    (h : braidGraph σ i t = braidGraph σ k t) :
    σ k < σ i ∧ braidHeight i t < braidHeight k t := by
  have h0 := strandPos_lt hik
  have h1 : |t| < 1 := by
    by_contra h1
    obtain h1 | h1 := le_abs.1 (not_lt.1 h1)
    · rw [((braid_of_one_le_abs σ i).2 h1).1, ((braid_of_one_le_abs σ k).2 h1).1] at h
      exact hik.ne (σ.injective (strandPos_injective n h))
    · rw [((braid_of_one_le_abs σ i).1 (by linarith)).1,
        ((braid_of_one_le_abs σ k).1 (by linarith)).1] at h
      exact h0.ne h
  refine ⟨lt_of_not_ge fun h2 => ?_, ?_⟩
  · have h3 := convex_lt ⟨smoothTransition.nonneg ((t + 1) / 2), smoothTransition.le_one _⟩ h0
      (strandPos_lt (h2.lt_of_ne (σ.injective.ne hik.ne)))
    simp only [braidGraph] at h
    linarith
  · have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Fin.pos i)
    have h3 : (i : ℝ) < k := Nat.cast_lt.2 hik
    exact mul_lt_mul_of_pos_right ((div_lt_div_iff_of_pos_right hn).2 (by linarith))
      (hill_pos_iff.2 h1)

/-- The order in which the strands of the braid of `σ` enter the left arm at its bottom. -/
def armBottom (b : Bool) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  bif b then Fin.revPerm else σ

/-- The permutation, from the bottom to the top of the left arm and in the order of the abscissas,
of the braid of `σ`. -/
def armPerm (n : ℕ) (b : Bool) : Equiv.Perm (Equiv.Perm (Fin n)) :=
  bif b then (MulAut.conj Fin.revPerm).toEquiv else Equiv.inv (Equiv.Perm (Fin n))

/-- The braid in the left arm has as many crossings as the braid of `σ`. -/
theorem invCount_armPerm (b : Bool) (σ : Equiv.Perm (Fin n)) :
    Garside.Perm.invCount (armPerm n b σ) = Garside.Perm.invCount σ := by
  cases b
  · exact Garside.Perm.invCount_inv σ
  · obtain _ | m := n
    · exact congrArg _ (Subsingleton.elim _ _)
    · have h1 := Garside.Perm.invCount_revPerm_mul σ
      have h2 := Garside.Perm.invCount_mul_revPerm (Fin.revPerm * σ)
      show Garside.Perm.invCount (Fin.revPerm * σ * Fin.revPerm) = _
      omega

/-- The strands in the left arm near its ends. -/
theorem armCurve_left (b : Bool) (σ : Equiv.Perm (Fin n)) (i : Fin n) {z : ℝ} :
    (z ≤ 1 / 16 → armCurve b b σ i z = (cupRadius n (armBottom b σ i), 0)) ∧
      (3 / 16 ≤ z → armCurve b b σ i z = (cupRadius n ((armPerm n b σ * armBottom b σ) i), 0)) := by
  cases b
  · have e : dirSign false * (16 * z + 2) - 4 * dirSign false = 2 - 16 * z := by
      simp [dirSign]
      ring
    refine ⟨fun hz => ?_, fun hz => ?_⟩
    · obtain ⟨h1, h2⟩ := (braid_of_one_le_abs σ i (t := 2 - 16 * z)).2 (by linarith)
      rw [armCurve, e, h1, h2]
      simp [dirSign, armBottom, cupRadius]
      ring
    · obtain ⟨h1, h2⟩ := (braid_of_one_le_abs σ i (t := 2 - 16 * z)).1 (by linarith)
      rw [armCurve, e, h1, h2]
      simp [dirSign, armBottom, armPerm, cupRadius]
      ring
  · have e : dirSign true * (16 * z + 2) - 4 * dirSign true = 16 * z - 2 := by
      simp [dirSign]
      ring
    refine ⟨fun hz => ?_, fun hz => ?_⟩
    · obtain ⟨h1, h2⟩ := (braid_of_one_le_abs σ i (t := 16 * z - 2)).1 (by linarith)
      rw [armCurve, e, h1, h2]
      simp [dirSign, armBottom, cupRadius, strandPos_rev]
      ring
    · obtain ⟨h1, h2⟩ := (braid_of_one_le_abs σ i (t := 16 * z - 2)).2 (by linarith)
      rw [armCurve, e, h1, h2]
      simp [dirSign, armBottom, armPerm, cupRadius, strandPos_rev]
      ring

/-- The braid in the left arm is positive. -/
theorem isPositiveBraid_armCurve (b : Bool) (σ : Equiv.Perm (Fin n)) :
    IsPositiveBraid 2 (3 / 8) (cupRadius n) (armBottom b σ) (armPerm n b σ * armBottom b σ)
      (armCurve b b σ) where
  width_pos := two_pos
  height_pos := by norm_num
  strictMono := strictMono_cupRadius n
  contDiff := contDiff_armCurve b b σ
  mem i z _ := by
    have h1 : |dirSign b * braidGraph σ i (dirSign b * (16 * z + 2) - 4 * dirSign b)| < 1 := by
      rw [abs_mul, abs_dirSign, one_mul]
      exact abs_braidGraph_lt_one σ i _
    rw [abs_lt] at h1
    have h2 : dirSign b * dirSign b = 1 := by cases b <;> norm_num [dirSign]
    have h3 : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.2
    have h4 := div_le_one_of_le₀ h3 (Nat.cast_nonneg n)
    have h5 := hill_nonneg (dirSign b * (16 * z + 2) - 4 * dirSign b)
    have h6 := hill_le_one (dirSign b * (16 * z + 2) - 4 * dirSign b)
    have h7 : 0 ≤ ((i : ℝ) + 1) / n := by positivity
    have h8 := mul_nonneg h7 h5
    have h9 := mul_le_one₀ h4 h5 h6
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [armCurve, braidHeight] <;> linarith
  bot i := (armCurve_left b σ i).1 (by norm_num)
  top i := (armCurve_left b σ i).2 (by norm_num)
  front i k hik z _ e := by
    have h1 : braidGraph σ i (dirSign b * (16 * z + 2) - 4 * dirSign b) =
        braidGraph σ k (dirSign b * (16 * z + 2) - 4 * dirSign b) := by
      have := mul_left_cancel₀ (dirSign_ne_zero b) (sub_right_injective e)
      linarith
    have h2 : k < i := by
      cases b
      · obtain h3 | rfl | h3 := lt_trichotomy i k
        · exact absurd hik (braid_crossing σ h3 h1).1.not_gt
        · exact absurd hik (lt_irrefl _)
        · exact h3
      · exact Fin.rev_lt_rev.1 hik
    have h3 := (braid_crossing σ h2 h1.symm).2
    simp only [armCurve]
    linarith

/-- The strands in the right arm are vertical. -/
theorem armCurve_right (b : Bool) (σ : Equiv.Perm (Fin n)) : ∃ ρ : Equiv.Perm (Fin n),
    ∀ i z, -5 / 16 ≤ z → armCurve b (!b) σ i z = (2 + cupRadius n (ρ i), 0) := by
  cases b
  · refine ⟨Fin.revPerm * σ, fun i z hz => ?_⟩
    have e : dirSign (!false) * (16 * z + 2) - 4 * dirSign false = 16 * z + 6 := by
      simp [dirSign]
      ring
    obtain ⟨h1, h2⟩ := (braid_of_one_le_abs σ i (t := 16 * z + 6)).2 (by linarith)
    rw [armCurve, e, h1, h2]
    simp [dirSign, cupRadius, strandPos_rev]
    ring
  · refine ⟨1, fun i z hz => ?_⟩
    have e : dirSign (!true) * (16 * z + 2) - 4 * dirSign true = -(16 * z + 6) := by
      simp [dirSign]
      ring
    obtain ⟨h1, h2⟩ := (braid_of_one_le_abs σ i (t := -(16 * z + 6))).1 (by linarith)
    rw [armCurve, e, h1, h2]
    simp [dirSign, cupRadius]
    ring

/-- Vertical strands are a positive braid. -/
theorem isPositiveBraid_const (ρ : Equiv.Perm (Fin n)) :
    IsPositiveBraid 2 (3 / 8) (cupRadius n) ρ ρ fun i _ => (cupRadius n (ρ i), 0) where
  width_pos := two_pos
  height_pos := by norm_num
  strictMono := strictMono_cupRadius n
  contDiff _ := contDiff_const
  mem i _ _ := ⟨⟨cupRadius_pos _, (cupRadius_mem (ρ i)).2.trans (by norm_num)⟩, by norm_num,
    by norm_num⟩
  bot _ := rfl
  top _ := rfl
  front _ _ hik _ _ e := absurd e (strictMono_cupRadius n hik).ne

/-- **Braids beside strands in a tube**: the part of the braid of `σ` between the heights `5/8` and
`1` is the picture of a framed tangle in the class of a positive braid beside vertical strands. -/
theorem exists_braidSlab (hn : n = 2 ∨ n = 3) (b : Bool) (σ : Equiv.Perm (Fin n)) :
    ∃ (a c : ℕ) (B : FramedTangleB a c), B.width = 4 ∧ B.height = 3 / 8 ∧ IsPlain B ∧
      FT.IsMember (permBraid (!b) (armPerm n b σ) ▷ FT.of (List.replicate n (!!b))) B ∧
      tanglePicture B = tangentPairMap (J' := 𝓡 3) (fun q => q - !₂[5 / 8, 2, 0]) ''
        (cupPicture n b σ ∩ pairsOver {q | 5 / 8 ≤ q 0 ∧ q 0 ≤ 1}) := by
  obtain ⟨ρ, hρ⟩ := armCurve_right b σ
  have hL := isPositiveBraid_armCurve b σ
  have hR := isPositiveBraid_const ρ
  have hLp := isPlain_graphBraid hL.isGraphBraid (fun _ => !b) (ε := 1 / 16) (by norm_num)
    (fun i z hz => ((armCurve_left b σ i).1 hz.le).trans (hL.bot i).symm)
    fun i z hz => ((armCurve_left b σ i).2 (by linarith)).trans (hL.top i).symm
  have hRp := isPlain_graphBraid hR.isGraphBraid (fun _ => !!b) one_pos (fun _ _ _ => rfl)
    fun _ _ _ => rfl
  have hT := FramedTangleB.isTensor_tensor
    (FramedTangleB.graphBraid hL.isGraphBraid (isGraphFraming_zero _) fun _ => !b)
    (FramedTangleB.graphBraid hR.isGraphBraid (isGraphFraming_zero _) fun _ => !!b) rfl
  refine ⟨_, _, FramedTangleB.tensor _ _ _, ?_, rfl, hLp.tensor hRp rfl, ?_, ?_⟩
  · show (2 : ℝ) + 2 = 4
    norm_num
  · have h := isMember_tensor (isPositiveClass_permBraid hn _ _ (!b) _ _ hL)
      (isPositiveClass_id _ _ (!!b) _ hR) hT
    rwa [tensorHom_id] at h
  · rw [tanglePicture_of_isTensor hT, image_cupPicture_arms, tanglePicture_graphBraid,
      tanglePicture_graphBraid]
    have hbool (f : Bool → Set (TangentPair (𝓡 3) Space)) : ⋃ c, f c = f b ∪ f (!b) := by
      ext x
      rw [mem_iUnion, Bool.exists_bool]
      cases b
      · exact Iff.rfl
      · exact or_comm
    rw [hbool, Bool.not_not]
    refine congrArg _ ?_
    simp only [image_iUnion, shiftPair_image_upRay]
    refine iUnion_congr fun i => iUnion_congr fun z => ?_
    have hz : -5 / 16 < (z : ℝ) := lt_of_lt_of_le (by norm_num) z.2.1
    have hd : deriv (armCurve b (!b) σ i) z = 0 := by
      have h1 : armCurve b (!b) σ i =ᶠ[nhds (z : ℝ)] fun _ => (2 + cupRadius n (ρ i), 0) := by
        filter_upwards [Ioi_mem_nhds hz] with w hw using hρ i w (le_of_lt hw)
      rw [h1.deriv_eq, deriv_const]
    rw [hd, hρ i z hz.le, deriv_const, ← map_add]
    congr 2
    simp [add_comm]

/-! ### The braid above the nested cups -/

/-- **The braid in the turn of the tube** consists of the nested cups. -/
theorem cupPicture_inter_turn (b : Bool) (σ : Equiv.Perm (Fin n)) :
    cupPicture n b σ ∩ pairsOver {q | q 0 ≤ 5 / 8} = tangentPairMap (J' := 𝓡 3) (tubeMap b) ''
      (⋃ i, framedPoints (spaceCurve fun t => !₂[t, strandPos n i, 0]) univ) ∩
        pairsOver {q | q 0 ≤ 5 / 8} := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Equiv.Perm (Fin n), ∀ i t, |t| < 3 →
      tubeCurve b σ i t = tubeMap b !₂[t, strandPos n (ρ i), 0] := by
    cases b
    · refine ⟨σ, fun i t ht => ?_⟩
      obtain ⟨h1, h2⟩ := (braid_of_one_le_abs σ i (t := t - 4 * dirSign false)).2 (by
        simp only [dirSign, cond_false]; linarith [(abs_lt.1 ht).1])
      rw [tubeCurve, h1, h2]
    · refine ⟨1, fun i t ht => ?_⟩
      obtain ⟨h1, h2⟩ := (braid_of_one_le_abs σ i (t := t - 4 * dirSign true)).1 (by
        simp only [dirSign, cond_true]; linarith [(abs_lt.1 ht).2])
      rw [tubeCurve, h1, h2]
      rfl
  have hray (i : Fin n) {t : ℝ} (ht : |t| ≤ 2) : upRay (tubeCurve b σ i t)
      (deriv (tubeCurve b σ i) t) = upRay (tubeMap b !₂[t, strandPos n (ρ i), 0])
        (deriv (fun t => tubeMap b !₂[t, strandPos n (ρ i), 0]) t) := by
    have h1 : tubeCurve b σ i =ᶠ[nhds t] fun t => tubeMap b !₂[t, strandPos n (ρ i), 0] := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds
        (show |t| < 3 by linarith)] with s hs using hρ i s hs
    rw [h1.deriv_eq, h1.eq_of_nhds]
  have hhigh {t y h : ℝ} (ht : tubeMap b !₂[t, y, h] 0 ≤ 5 / 8) : |t| ≤ 2 := by
    by_contra h1
    obtain ⟨c, hc⟩ := exists_eq_dirSign_mul_abs t
    rw [hc, tubeMap_arm b c (by linarith)] at ht
    have h2 : |t| / 16 - 1 / 8 + 5 / 8 ≤ 5 / 8 := ht
    linarith
  have hlines : tangentPairMap (J' := 𝓡 3) (tubeMap b) ''
      (⋃ i : Fin n, framedPoints (spaceCurve fun t => !₂[t, strandPos n i, 0]) univ) =
        ⋃ p : Fin n × ℝ, upRay (tubeMap b !₂[p.2, strandPos n p.1, 0])
          (deriv (fun t => tubeMap b !₂[t, strandPos n p.1, 0]) p.2) := by
    rw [image_iUnion, iUnion_prod']
    exact iUnion_congr fun i => image_tubeMap_framedPoints b contDiff_const contDiff_const
  rw [cupPicture_eq, hlines, iUnion_upRay_inter_pairsOver, iUnion_upRay_inter_pairsOver]
  ext x
  simp only [mem_iUnion, Subtype.exists, Prod.exists]
  constructor
  · rintro ⟨i, t, ht, hx⟩
    have h1 : |t| ≤ 2 := hhigh ht
    rw [hray i h1] at hx
    exact ⟨ρ i, t, (hρ i t (by linarith)) ▸ ht, hx⟩
  · rintro ⟨i, t, ht, hx⟩
    have h1 : |t| ≤ 2 := hhigh ht
    obtain ⟨i, rfl⟩ := ρ.surjective i
    rw [← hray i h1] at hx
    exact ⟨i, t, (hρ i t (by linarith)).symm ▸ ht, hx⟩

/-- Points moved back. -/
theorem mem_shiftPair_neg_image {s : Space} {A : Set (TangentPair (𝓡 3) Space)}
    {x : TangentPair (𝓡 3) Space} : x ∈ shiftPair (-s) '' A ↔ shiftPair s x ∈ A := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [show shiftPair s (shiftPair (-s) y) = y from
      tangentPair_ext (neg_add_cancel_right y.1 s) rfl rfl]
  · exact fun h => ⟨_, h, tangentPair_ext (add_neg_cancel_right x.1 s) rfl rfl⟩

/-- The oriented points of a framed tangle are those of its picture. -/
theorem mem_orientedCarrier_iff {a c : ℕ} {T : FramedTangleB a c} {p v : ℝ × ℝ × ℝ} :
    (p, v) ∈ T.orientedCarrier ↔
      ∃ w : Space, (⟨boxCoord p, boxCoord v, w⟩ : TangentPair (𝓡 3) Space) ∈ tanglePicture T := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := exists_mem_framing (mem_carrier_of_mem_orientedCarrier h)
    exact ⟨_, p, v, f, h, hf, 1, 0, one_pos, rfl⟩
  · rintro ⟨w, p', v', f, hv, -, b, r, -, e⟩
    obtain ⟨h1, h2⟩ := Sigma.mk.inj e
    obtain rfl := boxCoord.injective h1
    obtain rfl := boxCoord.injective (Prod.mk.inj (eq_of_heq h2)).1
    exact hv

/-- **A braid above nested cups in a tube**: the part of the braid of `σ` up to the height `1` is
the picture of a framed tangle in the class of a positive braid on the left ends of nested cups. -/
theorem exists_cupBraid (hn : n = 2 ∨ n = 3) (b : Bool) (σ : Equiv.Perm (Fin n)) :
    ∃ (a c : ℕ) (C : FramedTangleB a c), C.width = 4 ∧ C.height = 1 ∧ IsPlain C ∧
      FT.IsMember (nestedCups (!b) n ≫
        permBraid (!b) (armPerm n b σ) ▷ FT.of (List.replicate n (!!b))) C ∧
      tanglePicture C = tangentPairMap (J' := 𝓡 3) (fun q => q - !₂[0, 2, 0]) ''
        (cupPicture n b σ ∩ pairsOver {q | q 0 ≤ 1}) := by
  obtain ⟨_, _, B, hBw, hBh, hB, hBm, hBp⟩ := exists_braidSlab hn b σ
  obtain ⟨_, _, N, hNw, hNh, hN, hNm, hNp⟩ := exists_nestedCups (n := n) b
  rw [← cupPicture_inter_turn b σ] at hNp
  rw [tangentPairMap_sub] at hBp hNp ⊢
  have hends (x : ℝ) (v : ℝ × ℝ × ℝ) : ((x, 0, 0), v) ∈ B.orientedCarrier ↔
      ((x, 0, N.height), v) ∈ N.orientedCarrier := by
    rw [mem_orientedCarrier_iff, mem_orientedCarrier_iff, hBp, hNp, hNh]
    have h1 : boxCoord (x, 0, 0) + !₂[5 / 8, 2, 0] = boxCoord (x, 0, 5 / 8) + !₂[0, 2, 0] := by
      ext i
      fin_cases i <;> simp [boxCoord_apply]
    have h2 : (boxCoord (x, 0, 5 / 8) + !₂[0, 2, 0] : Space) 0 = 5 / 8 := by simp [boxCoord_apply]
    refine exists_congr fun w => ?_
    rw [mem_shiftPair_neg_image, mem_shiftPair_neg_image,
      show shiftPair !₂[5 / 8, 2, 0] ⟨boxCoord (x, 0, 0), boxCoord v, w⟩ =
        shiftPair !₂[0, 2, 0] ⟨boxCoord (x, 0, 5 / 8), boxCoord v, w⟩ from
      tangentPair_ext h1 rfl rfl]
    exact and_congr_right fun _ => iff_of_true ⟨h2.ge, h2.le.trans (by norm_num)⟩ h2.le
  obtain ⟨_, _, C, hCs, hCb, hC⟩ := FramedTangleB.exists_isProduct (hBw.trans hNw.symm) hends
    hB.straight hN.straight hB.blackboard hN.blackboard
  refine ⟨_, _, C, hC.1.width_right.trans hNw, ?_, hB.of_isProduct hN hC hCs hCb,
    isMember_comp hNm hBm hC, ?_⟩
  · rw [hC.1.height_eq, hBh, hNh]
    norm_num
  · have h1 : shiftPair (boxCoord (0, 0, 5 / 8)) ∘ shiftPair (-!₂[5 / 8, 2, 0]) =
        shiftPair (-!₂[0, 2, 0]) := by
      funext x
      have h2 : (-!₂[5 / 8, 2, 0] + boxCoord (0, 0, 5 / 8) : Space) = -!₂[0, 2, 0] := by
        ext i
        fin_cases i <;> simp [boxCoord_apply]
      exact tangentPair_ext ((add_assoc _ _ _).trans (congrArg (x.1 + ·) h2)) rfl rfl
    rw [tanglePicture_of_isProduct hB hN hC, hBp, hNp, hNh, ← image_comp, h1, ← image_union,
      ← inter_union_distrib_left]
    congr 2
    ext x
    show x.1 0 ≤ 5 / 8 ∨ 5 / 8 ≤ x.1 0 ∧ x.1 0 ≤ 1 ↔ x.1 0 ≤ 1
    constructor
    · rintro (h | h)
      · linarith
      · exact h.2
    · exact fun h => (le_total (x.1 0) (5 / 8)).imp id fun h' => ⟨h', h⟩

end FurtherTheorems.SLnInjective
