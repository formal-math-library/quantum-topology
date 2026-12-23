/-
Pushing the punctured torus off a square about the puncture.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.X.Torus
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Pushing out a square

In the sup distance to the lattice a radial map carries the plane off the lattice onto the points
further than `1/4` from it and fixes those further than `13/50`.

## Main definitions

* `FloerTheory.BorderedUniqueness.latticeDist`, `FloerTheory.BorderedUniqueness.pushOut`: the distance
  and the map.

## Main results

* `FloerTheory.BorderedUniqueness.continuousOn_pushOut`, `latticeDist_pushOut`,
  `exists_pushOut_eq`, `isTranslate_of_pushOut`: it is a homeomorphism onto those points.
-/

open Set Topology

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- The sup distance to the lattice. -/
def latticeDist (x : ℝ × ℝ) : ℝ :=
  max |x.1 - round x.1| |x.2 - round x.2|

/-- The translate nearest to the origin. -/
def nearZero (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.1 - round x.1, x.2 - round x.2)

/-- The factor by which a distance grows. -/
def pushFactor (s : ℝ) : ℝ :=
  max 0 ((1 / 4 + s / 26) / s - 1)

/-- The push out. -/
def pushOut (x : ℝ × ℝ) : ℝ × ℝ :=
  x + pushFactor (latticeDist x) • nearZero x

theorem latticeDist_eq (x : ℝ × ℝ) :
    latticeDist x = max |(nearZero x).1| |(nearZero x).2| := rfl

theorem isTranslate_nearZero (x : ℝ × ℝ) : IsTranslate x (nearZero x) :=
  ⟨round x.1, round x.2, by simp [nearZero]⟩

theorem nearZero_add (x : ℝ × ℝ) (i j : ℤ) :
    nearZero (x + ((i : ℝ), (j : ℝ))) = nearZero x := by
  simp [nearZero, round_add_intCast, add_sub_add_right_eq_sub]

theorem nearZero_eq {x y : ℝ × ℝ} (h : IsTranslate x y) : nearZero x = nearZero y := by
  obtain ⟨i, j, rfl⟩ := h
  exact nearZero_add y i j

theorem latticeDist_nonneg (x : ℝ × ℝ) : 0 ≤ latticeDist x :=
  (abs_nonneg _).trans (le_max_left _ _)

theorem continuous_latticeDist : Continuous latticeDist := by
  have h : Continuous fun a : ℝ => |a - round a| := by
    have e : (fun a : ℝ => |a - round a|) = fun a : ℝ => ‖(a : UnitAddCircle)‖ :=
      funext fun a => UnitAddCircle.norm_eq.symm
    rw [e]
    exact continuous_norm.comp (AddCircle.continuous_mk' 1)
  exact (h.comp continuous_fst).max (h.comp continuous_snd)

/-- The distance is positive off the lattice. -/
theorem latticeDist_pos_iff (x : ℝ × ℝ) : 0 < latticeDist x ↔ ¬IsTranslate x 0 := by
  constructor
  · intro h e
    rw [latticeDist_eq, nearZero_eq e] at h
    simp [nearZero] at h
  · intro h
    by_contra hle
    have h0 := le_antisymm (not_lt.1 hle) (latticeDist_nonneg x)
    obtain ⟨h1, h2⟩ : x.1 - round x.1 = 0 ∧ x.2 - round x.2 = 0 :=
      ⟨abs_eq_zero.1 (le_antisymm ((le_max_left _ _).trans h0.le) (abs_nonneg _)),
        abs_eq_zero.1 (le_antisymm ((le_max_right _ _).trans h0.le) (abs_nonneg _))⟩
    exact h ⟨round x.1, round x.2, Prod.ext (by simpa [sub_eq_zero] using h1)
      (by simpa [sub_eq_zero] using h2)⟩

/-- Far from the lattice the map fixes every point. -/
theorem pushFactor_eq_zero {s : ℝ} (h : 13 / 50 ≤ s) : pushFactor s = 0 :=
  max_eq_left (by rw [sub_nonpos, div_le_one (by linarith)]; linarith)

theorem pushOut_eq_self {x : ℝ × ℝ} (h : 13 / 50 ≤ latticeDist x) : pushOut x = x := by
  rw [pushOut, pushFactor_eq_zero h, zero_smul, add_zero]

/-- Near the lattice the distance goes to `1/4 + s/26`. -/
theorem pushFactor_eq {s : ℝ} (h0 : 0 < s) (h : s ≤ 13 / 50) :
    pushFactor s = (1 / 4 + s / 26) / s - 1 :=
  max_eq_right (by rw [sub_nonneg, one_le_div h0]; linarith)

/-- The push out in coordinates about the nearest lattice point. -/
theorem pushOut_eq {x : ℝ × ℝ} (h0 : 0 < latticeDist x) (h : latticeDist x ≤ 13 / 50) :
    IsTranslate (pushOut x) (((1 / 4 + latticeDist x / 26) / latticeDist x) • nearZero x) := by
  refine ⟨round x.1, round x.2, ?_⟩
  rw [pushOut, pushFactor_eq h0 h]
  ext <;>
    · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, nearZero, smul_eq_mul]
      ring

/-- The push out commutes with the translations. -/
theorem isTranslate_pushOut {x y : ℝ × ℝ} (h : IsTranslate x y) :
    IsTranslate (pushOut x) (pushOut y) := by
  have hn := nearZero_eq h
  obtain ⟨i, j, rfl⟩ := h
  refine ⟨i, j, ?_⟩
  rw [pushOut, pushOut, latticeDist_eq, latticeDist_eq, hn, add_right_comm]

/-- The push out is continuous off the lattice. -/
theorem continuousOn_pushOut : ContinuousOn pushOut {x | ¬IsTranslate x 0} := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  have h0 := (latticeDist_pos_iff x).2 hx
  rcases lt_or_ge (13 / 50) (latticeDist x) with h | h
  · refine continuousAt_id.congr_of_eventuallyEq ?_
    filter_upwards [continuous_latticeDist.continuousAt.eventually_const_lt h] with y hy
    exact pushOut_eq_self hy.le
  · set i := round x.1
    set j := round x.2
    have hi : |x.1 - i| < 1 / 2 := ((le_max_left _ _).trans h).trans_lt (by norm_num)
    have hj : |x.2 - j| < 1 / 2 := ((le_max_right _ _).trans h).trans_lt (by norm_num)
    have hf : ContinuousAt (fun y : ℝ × ℝ => y + pushFactor (latticeDist y) •
        (y.1 - (i : ℝ), y.2 - (j : ℝ))) x := by
      have hd := continuous_latticeDist.continuousAt (x := x)
      have hp : ContinuousAt (fun y => pushFactor (latticeDist y)) x := by
        unfold pushFactor
        exact continuousAt_const.max (((continuousAt_const.add (hd.div_const _)).div hd h0.ne').sub
          continuousAt_const)
      exact continuousAt_id.add (hp.smul
        ((continuous_fst.sub continuous_const).prodMk (continuous_snd.sub continuous_const)).continuousAt)
    refine hf.congr_of_eventuallyEq ?_
    have e1 : ∀ᶠ y : ℝ × ℝ in 𝓝 x, |y.1 - i| < 1 / 2 :=
      ((continuous_fst.sub continuous_const).abs.continuousAt).eventually_lt continuousAt_const hi
    have e2 : ∀ᶠ y : ℝ × ℝ in 𝓝 x, |y.2 - j| < 1 / 2 :=
      ((continuous_snd.sub continuous_const).abs.continuousAt).eventually_lt continuousAt_const hj
    filter_upwards [e1, e2] with y h1 h2
    have key : ∀ {a : ℝ} {n : ℤ}, |a - n| < 1 / 2 → round a = n := fun {a n} ha => by
      rw [round_eq, Int.floor_eq_iff]
      constructor <;> linarith [(abs_lt.1 ha).1, (abs_lt.1 ha).2]
    simp [pushOut, nearZero, key h1, key h2]

/-- The distance of the image. -/
theorem latticeDist_smul {x : ℝ × ℝ} {a : ℝ} (ha : 0 ≤ a) (h : a * latticeDist x < 1 / 2) :
    latticeDist (a • nearZero x) = a * latticeDist x ∧
      nearZero (a • nearZero x) = a • nearZero x := by
  have key : ∀ {c : ℝ}, |c| < 1 / 2 → round c = 0 := fun {c} hc => by
    rw [round_eq, Int.floor_eq_iff]
    constructor <;> simp <;> linarith [(abs_lt.1 hc).1, (abs_lt.1 hc).2]
  have h1 : |a * (nearZero x).1| < 1 / 2 := by
    rw [abs_mul, abs_of_nonneg ha]
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) ha).trans_lt h
  have h2 : |a * (nearZero x).2| < 1 / 2 := by
    rw [abs_mul, abs_of_nonneg ha]
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) ha).trans_lt h
  have e : nearZero (a • nearZero x) = a • nearZero x :=
    Prod.ext (show _ - (round (a * (nearZero x).1) : ℝ) = a * (nearZero x).1 by
        rw [key h1, Int.cast_zero, sub_zero]; rfl)
      (show _ - (round (a * (nearZero x).2) : ℝ) = a * (nearZero x).2 by
        rw [key h2, Int.cast_zero, sub_zero]; rfl)
  refine ⟨?_, e⟩
  rw [latticeDist_eq, e, latticeDist_eq]
  simp [abs_mul, abs_of_nonneg ha, mul_max_of_nonneg _ _ ha]

/-- Close points go further than `1/4` and stay closer than `13/50`. -/
theorem pushOut_near {x : ℝ × ℝ} (h0 : 0 < latticeDist x) (h : latticeDist x ≤ 13 / 50) :
    latticeDist (pushOut x) = 1 / 4 + latticeDist x / 26 ∧
      nearZero (pushOut x) = ((1 / 4 + latticeDist x / 26) / latticeDist x) • nearZero x := by
  have hn := nearZero_eq (pushOut_eq h0 h)
  obtain ⟨h1, h2⟩ := latticeDist_smul (x := x)
    (a := (1 / 4 + latticeDist x / 26) / latticeDist x) (by positivity)
    (by rw [div_mul_cancel₀ _ h0.ne']; linarith)
  exact ⟨by rw [latticeDist_eq, hn, ← latticeDist_eq, h1, div_mul_cancel₀ _ h0.ne'], hn.trans h2⟩

/-- The image lies further than `1/4` from the lattice. -/
theorem latticeDist_pushOut {x : ℝ × ℝ} (hx : ¬IsTranslate x 0) :
    1 / 4 < latticeDist (pushOut x) := by
  have h0 := (latticeDist_pos_iff x).2 hx
  rcases le_total (13 / 50) (latticeDist x) with h | h
  · rw [pushOut_eq_self h]
    linarith
  · rw [(pushOut_near h0 h).1]
    linarith

/-- All these points are in the image. -/
theorem exists_pushOut_eq {y : ℝ × ℝ} (hy : 1 / 4 < latticeDist y) :
    ∃ x, ¬IsTranslate x 0 ∧ IsTranslate (pushOut x) y := by
  rcases le_total (13 / 50) (latticeDist y) with h | h
  · exact ⟨y, (latticeDist_pos_iff y).1 (by linarith), by
      rw [pushOut_eq_self h]; exact isTranslate_refl y⟩
  · set s := 26 * (latticeDist y - 1 / 4)
    have hs : 0 < s ∧ s ≤ 13 / 50 := ⟨by simp only [s]; linarith, by simp only [s]; linarith⟩
    obtain ⟨h1, h2⟩ := latticeDist_smul (x := y) (a := s / latticeDist y)
      (div_nonneg hs.1.le (by linarith))
      (by rw [div_mul_cancel₀ _ (by linarith)]; linarith)
    rw [div_mul_cancel₀ _ (show latticeDist y ≠ 0 by linarith)] at h1
    refine ⟨(s / latticeDist y) • nearZero y, (latticeDist_pos_iff _).1 (by rw [h1]; exact hs.1), ?_⟩
    have hp := pushOut_eq (x := (s / latticeDist y) • nearZero y) (by rw [h1]; exact hs.1)
      (by rw [h1]; exact hs.2)
    rw [h1, h2, smul_smul] at hp
    refine hp.trans ?_
    rw [show (1 / 4 + s / 26) / s * (s / latticeDist y) = 1 by
      rw [div_mul_div_cancel₀ hs.1.ne']
      rw [div_eq_one_iff_eq (by linarith)]
      simp only [s]
      ring, one_smul]
    exact (isTranslate_nearZero y).symm

/-- The push out is injective up to translations. -/
theorem isTranslate_of_pushOut {x y : ℝ × ℝ} (hx : ¬IsTranslate x 0) (hy : ¬IsTranslate y 0)
    (h : IsTranslate (pushOut x) (pushOut y)) : IsTranslate x y := by
  have hd : latticeDist (pushOut x) = latticeDist (pushOut y) := by
    rw [latticeDist_eq, latticeDist_eq, nearZero_eq h]
  have hx0 := (latticeDist_pos_iff x).2 hx
  have hy0 := (latticeDist_pos_iff y).2 hy
  rcases le_or_gt (13 / 50) (latticeDist x) with h1 | h1 <;>
    rcases le_or_gt (13 / 50) (latticeDist y) with h2 | h2
  · rwa [pushOut_eq_self h1, pushOut_eq_self h2] at h
  · rw [pushOut_eq_self h1, (pushOut_near hy0 h2.le).1] at hd
    linarith
  · rw [pushOut_eq_self h2, (pushOut_near hx0 h1.le).1] at hd
    linarith
  · obtain ⟨d1, n1⟩ := pushOut_near hx0 h1.le
    obtain ⟨d2, n2⟩ := pushOut_near hy0 h2.le
    have he : latticeDist x = latticeDist y := by linarith
    have hn : nearZero x = nearZero y :=
      smul_right_injective (ℝ × ℝ) (show (1 / 4 + latticeDist x / 26) / latticeDist x ≠ 0 by
        positivity) (show _ • nearZero x = _ • nearZero y by
          rw [← n1, nearZero_eq h, n2, he])
    exact (isTranslate_nearZero x).trans (hn ▸ (isTranslate_nearZero y).symm)

end FloerTheory.BorderedUniqueness
