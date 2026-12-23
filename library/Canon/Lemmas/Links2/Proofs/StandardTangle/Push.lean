/-
A horizontal push of the standard rectangles of a matching.
-/
import Canon.Lemmas.Skein.RelKauffman.StandardRectangles
import Mathlib.Order.Monotone.Union

/-!
# A horizontal push of the standard rectangles

The middle part of each standard rectangle of a matching stands upright on the axis of the cylinder,
in a slab of heights of its own.  The push moves the points of each slab horizontally, along the
chord between the two framed points of the rectangle of the slab, by an amount that grows with the
height.  After a small push the rectangle no longer stands upright.

## Main results

* `Published2.Links.StandardTangle.push_of_mem`: the push on the slab of a rectangle.
* `Published2.Links.StandardTangle.eventually_strictMono`: after a small push the core of a
  rectangle runs strictly monotonically along its chord.
-/

open Set Skein Skein.RelKauffmanCylinder
open scoped Manifold ContDiff Topology

namespace Published2.Links.StandardTangle

/-! ### The wave -/

/-- A smooth function which vanishes outside `[0, 1]` and is `τ - 1 / 2` on `[1 / 8, 7 / 8]`. -/
noncomputable def wave (τ : ℝ) : ℝ :=
  (τ - 1 / 2) * (Real.smoothTransition (8 * τ) * Real.smoothTransition (8 * (1 - τ)))

/-- The wave is smooth. -/
theorem contDiff_wave : ContDiff ℝ ∞ wave :=
  (contDiff_id.sub contDiff_const).mul
    ((Real.smoothTransition.contDiff.comp (by fun_prop)).mul
      (Real.smoothTransition.contDiff.comp (by fun_prop)))

/-- The wave vanishes up to `0`. -/
theorem wave_of_le {τ : ℝ} (h : τ ≤ 0) : wave τ = 0 := by
  rw [wave, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, mul_zero]

/-- The wave vanishes from `1` on. -/
theorem wave_of_ge {τ : ℝ} (h : 1 ≤ τ) : wave τ = 0 := by
  rw [wave, Real.smoothTransition.zero_of_nonpos (x := 8 * (1 - τ)) (by linarith), mul_zero,
    mul_zero]

/-- In the middle the wave is linear. -/
theorem wave_of_mem {τ : ℝ} (h0 : 1 / 8 ≤ τ) (h1 : τ ≤ 7 / 8) : wave τ = τ - 1 / 2 := by
  rw [wave, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one, mul_one]

/-! ### The push -/

variable {n : ℕ} (θ : Fin (2 * n) → ℝ) (m : Matching n)

/-- The horizontal vector from the `g`-th framed point to the one with which it is paired. -/
noncomputable def chord (g : Fin (2 * n)) : E3 :=
  !₂[Real.cos (θ (m.1 g)) - Real.cos (θ g), Real.sin (θ (m.1 g)) - Real.sin (θ g), 0]

/-- The push of the points at the height `z`. -/
noncomputable def push (z : ℝ) : E3 :=
  ∑ g : Fin (2 * n), wave ((z - slabLevel n g) / slabStep n) • chord θ m g

/-- The push is smooth. -/
theorem contDiff_push : ContDiff ℝ ∞ (push θ m) :=
  ContDiff.sum fun _ _ => (contDiff_wave.comp (by fun_prop)).smul contDiff_const

/-- The push is horizontal. -/
theorem push_apply_two (z : ℝ) : push θ m z 2 = 0 := by
  simp [push, chord]

/-- The push vanishes at mid-height. -/
theorem push_half : push θ m (1 / 2) = 0 := by
  refine Finset.sum_eq_zero fun g _ => ?_
  rw [wave_of_le (div_nonpos_of_nonpos_of_nonneg (by linarith [half_lt_slabLevel n g])
    (slabStep_pos n).le), zero_smul]

/-- On the slab of a rectangle the push is the wave along its chord. -/
theorem push_of_mem (g : Fin (2 * n)) {τ : ℝ} (h0 : -(1 / 32) ≤ τ) (h1 : τ ≤ 33 / 32) :
    push θ m (canonHeight n g τ) = wave τ • chord θ m g := by
  have hs := slabStep_pos n
  rw [canonHeight_of_mem n g h0 h1]
  refine (Finset.sum_eq_single_of_mem g (Finset.mem_univ g) fun g' _ hg' => ?_).trans ?_
  · rcases lt_or_gt_of_ne hg' with h | h
    · have h2 := slabLevel_add_le n h
      rw [wave_of_ge ((one_le_div hs).2 (by nlinarith)), zero_smul]
    · have h2 := slabLevel_add_le n h
      rw [wave_of_le (div_nonpos_of_nonpos_of_nonneg (by nlinarith) hs.le), zero_smul]
  · rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hs.ne']

/-! ### The cores run along their chords -/

/-- The radius near the smaller framed point does not grow. -/
theorem antitone_radLow : Antitone radLow := by
  intro τ τ' h
  rcases le_total (3 / 8) τ' with h' | h'
  · rw [radLow_of_ge h']
    exact radLow_nonneg τ
  · have hS := Real.smoothTransition.monotone (by linarith : 8 * τ - 2 ≤ 8 * τ' - 2)
    exact mul_le_mul (by linarith) (by linarith)
      (sub_nonneg.2 (Real.smoothTransition.le_one _)) (by linarith)

/-- The component of a point in the direction of a chord, up to a factor. -/
noncomputable def along (g : Fin (2 * n)) (p : E3) : ℝ :=
  p 0 * chord θ m g 0 + p 1 * chord θ m g 1

/-- The component of a core. -/
theorem along_core (g : Fin (2 * n)) (w : ℝ) (γ : ℝ → ℝ) (τ : ℝ) :
    along θ m g (canonBand (θ g) (θ (m.1 g)) w n g γ (τ, 0)) =
      (1 - Real.cos (θ (m.1 g) - θ g)) * (radLow (1 - τ) - radLow τ) := by
  rw [canonBand_core, Real.cos_sub]
  simp only [along, chord, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination radLow (1 - τ) * Real.cos_sq_add_sin_sq (θ (m.1 g)) -
    radLow τ * Real.cos_sq_add_sin_sq (θ g)

/-- The component of the chord itself. -/
theorem along_chord (g : Fin (2 * n)) :
    along θ m g (chord θ m g) = 2 * (1 - Real.cos (θ (m.1 g) - θ g)) := by
  rw [Real.cos_sub]
  simp only [along, chord, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination Real.cos_sq_add_sin_sq (θ (m.1 g)) + Real.cos_sq_add_sin_sq (θ g)

variable {θ} in
/-- The chords have positive length. -/
theorem chord_pos {w : ℝ} (hθ : IsStdAngles θ w) {g : Fin (2 * n)} (hg : g < m.1 g) :
    0 < 1 - Real.cos (θ (m.1 g) - θ g) := by
  have h1 := hθ.gap _ _ hg
  have h2 := hθ.wrap g (m.1 g)
  have h3 := hθ.pos
  refine sub_pos.2 (lt_of_le_of_ne (Real.cos_le_one _) fun h => ?_)
  rw [Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) (by linarith)] at h
  linarith

variable {θ} in
/-- After a small push the core of a standard rectangle runs strictly monotonically along its
chord. -/
theorem eventually_strictMono {w : ℝ} (hθ : IsStdAngles θ w) {g : Fin (2 * n)} (hg : g < m.1 g)
    (γ : ℝ → ℝ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), StrictMono fun τ => along θ m g
      (canonBand (θ g) (θ (m.1 g)) w n g γ (τ, 0) + ε • push θ m (canonHeight n g τ)) := by
  set κ := 1 - Real.cos (θ (m.1 g) - θ g) with hκ
  have hκ0 : 0 < κ := chord_pos m hθ hg
  let P : ℝ → ℝ := fun τ => along θ m g (push θ m (canonHeight n g τ))
  have hP : ContDiff ℝ ∞ P := by
    have h1 : ContDiff ℝ ∞ fun τ => push θ m (canonHeight n g τ) :=
      (contDiff_push θ m).comp (contDiff_canonHeight n g)
    exact ((contDiff_euclidean.1 h1 0).mul contDiff_const).add
      ((contDiff_euclidean.1 h1 1).mul contDiff_const)
  have hsupp : HasCompactSupport P := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -(1 / 16)) (b := (17 / 16 : ℝ)))
      fun τ hτ => ?_
    have h : canonHeight n g τ = 1 / 2 := by
      rcases lt_or_ge τ (-(1 / 16)) with h | h
      · exact canonHeight_of_le n g h.le
      · exact canonHeight_of_ge n g (not_lt.1 fun h' => hτ ⟨h, h'.le⟩)
    simp only [P, h, push_half]
    simp [along]
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hsupp hP (by simp)
  have e (ε τ : ℝ) : along θ m g (canonBand (θ g) (θ (m.1 g)) w n g γ (τ, 0) +
      ε • push θ m (canonHeight n g τ)) = κ * (radLow (1 - τ) - radLow τ) + ε * P τ := by
    rw [hκ, ← along_core θ m g w γ τ]
    simp only [P, along, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * K < κ :=
    (((continuous_id.mul continuous_const).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds).eventually_lt_const hκ0
  filter_upwards [hev, self_mem_nhdsWithin] with ε hε hε0
  have hε0 : 0 < ε := hε0
  simp only [e]
  have hl {τ τ' : ℝ} (h : τ < τ') : -(κ * (τ' - τ)) < ε * (P τ' - P τ) := by
    have h1 := hK.dist_le_mul τ' τ
    rw [Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.2 h)] at h1
    nlinarith [(abs_le.1 h1).1, mul_lt_mul_of_pos_right hε (sub_pos.2 h)]
  have h1 : StrictMonoOn (fun τ => κ * (radLow (1 - τ) - radLow τ) + ε * P τ) (Iic (1 / 4)) := by
    intro τ hτ τ' hτ' h
    have hτ : τ ≤ 1 / 4 := hτ
    have hτ' : τ' ≤ 1 / 4 := hτ'
    simp only [radLow_of_le hτ, radLow_of_le hτ', radLow_of_ge (τ := 1 - τ) (by linarith),
      radLow_of_ge (τ := 1 - τ') (by linarith)]
    linarith [hl h]
  have h3 : StrictMonoOn (fun τ => κ * (radLow (1 - τ) - radLow τ) + ε * P τ) (Ici (3 / 4)) := by
    intro τ hτ τ' hτ' h
    have hτ : 3 / 4 ≤ τ := hτ
    have hτ' : 3 / 4 ≤ τ' := hτ'
    simp only [radLow_of_ge (τ := τ) (by linarith), radLow_of_ge (τ := τ') (by linarith),
      radLow_of_le (τ := 1 - τ) (by linarith), radLow_of_le (τ := 1 - τ') (by linarith)]
    linarith [hl h]
  have h2 : StrictMonoOn (fun τ => κ * (radLow (1 - τ) - radLow τ) + ε * P τ)
      (Icc (1 / 4) (3 / 4)) := by
    have hw {τ : ℝ} (hτ : τ ∈ Icc (1 / 4 : ℝ) (3 / 4)) : P τ = (τ - 1 / 2) * (2 * κ) := by
      have h := push_of_mem θ m g (τ := τ) (by linarith [hτ.1]) (by linarith [hτ.2])
      rw [hκ, ← along_chord θ m g, ← wave_of_mem (by linarith [hτ.1]) (by linarith [hτ.2])]
      simp only [P, h, along, PiLp.smul_apply, smul_eq_mul]
      ring
    intro τ hτ τ' hτ' h
    simp only [hw hτ, hw hτ']
    have h4 := antitone_radLow h.le
    have h5 := antitone_radLow (by linarith : 1 - τ' ≤ 1 - τ)
    have h6 : 0 < ε * κ * (τ' - τ) := mul_pos (mul_pos hε0 hκ0) (sub_pos.2 h)
    nlinarith [mul_nonneg hκ0.le (sub_nonneg.2 h4), mul_nonneg hκ0.le (sub_nonneg.2 h5)]
  have h12 := StrictMonoOn.union h1 h2 isGreatest_Iic (isLeast_Icc (by norm_num))
  rw [Iic_union_Icc_eq_Iic (by norm_num)] at h12
  exact StrictMonoOn.Iic_union_Ici h12 h3

end Published2.Links.StandardTangle
