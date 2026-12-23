/-
Corrections of a chart along the rim of a round disc.
-/
import Canon.Lemmas.FloerLinks.Adapted.Proofs.RimLift
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Corrections along a rim

An increasing angle on a circle that fixes finitely many points extends to a homeomorphism of the
plane that moves nothing off thin lenses over the arcs between them.  A set that approaches the
circle at these points only, and no faster than quadratically, is left fixed.

## Main definitions

* `FloerLinks.Adapted.lensWidth`, `lensHeight`, `lensAngle`, `lensRadius`: the correction in
  polar coordinates.

## Main results

* `FloerLinks.Adapted.exists_rimCorrection`: the homeomorphism.
-/

open Set Filter Topology FoamCat
open Canon (circlePlanePoint rayAngle)

noncomputable section

namespace FloerLinks.Adapted

variable {ι : Type*} [Fintype ι] (ε : ℝ) (a : ι → ℝ) (η : ℝ → ℝ)

/-- The width of the lenses at an angle: it vanishes at the angles `a` only. -/
def lensWidth (θ : ℝ) : ℝ := ε * ∏ l, (1 - Real.cos (θ - a l))

/-- The height in a lens of a point at distance `d` from the circle, outwards, between `-1` and
`1`. -/
def lensHeight (d θ : ℝ) : ℝ := max (-1) (min 1 (d / lensWidth ε a θ))

/-- The corrected angle. -/
def lensAngle (d θ : ℝ) : ℝ := θ + (1 - |lensHeight ε a d θ|) * (η θ - θ)

/-- The corrected distance from the circle. -/
def lensRadius (d θ : ℝ) : ℝ :=
  d + lensHeight ε a d θ * (lensWidth ε a (lensAngle ε a η d θ) - lensWidth ε a θ)

variable {ε a η}

/-- The height is between `-1` and `1`. -/
theorem abs_lensHeight_le (d θ : ℝ) : |lensHeight ε a d θ| ≤ 1 :=
  abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- The width is continuous. -/
theorem continuous_lensWidth : Continuous (lensWidth ε a) := by
  unfold lensWidth
  fun_prop

/-- The width has period a whole turn. -/
theorem lensWidth_add (θ : ℝ) (k : ℤ) :
    lensWidth ε a (θ + k * (2 * Real.pi)) = lensWidth ε a θ := by
  simp [lensWidth, add_sub_right_comm _ ((k : ℝ) * (2 * Real.pi)), Real.cos_add_int_mul_two_pi]

variable (ε a η) in
/-- The width is positive off the angles `a`, where the angle is fixed, and the angle increases by
whole turns. -/
structure IsLens : Prop where
  pos : 0 < ε
  continuous : Continuous η
  strictMono : StrictMono η
  turn : ∀ (θ : ℝ) (k : ℤ), η (θ + k * (2 * Real.pi)) = η θ + k * (2 * Real.pi)
  fixed : ∀ θ, lensWidth ε a θ = 0 → η θ = θ

variable (h : IsLens ε a η)
include h

/-- The width is not negative. -/
theorem IsLens.lensWidth_nonneg (θ : ℝ) : 0 ≤ lensWidth ε a θ :=
  mul_nonneg h.pos.le (Finset.prod_nonneg fun _ _ => sub_nonneg.2 (Real.cos_le_one _))

/-- An angle between one and its image has positive width. -/
theorem IsLens.lensWidth_pos {θ x : ℝ} (hθ : lensWidth ε a θ ≠ 0) (hx : x ∈ uIcc θ (η θ)) :
    0 < lensWidth ε a x := by
  refine (h.lensWidth_nonneg x).lt_of_ne fun h0 => ?_
  have hfx := h.fixed x h0.symm
  rcases lt_trichotomy x θ with hlt | rfl | hlt
  · exact (lt_min hlt (hfx ▸ h.strictMono hlt : x < η θ)).not_ge hx.1
  · exact hθ h0.symm
  · exact (max_lt hlt (hfx ▸ h.strictMono hlt : η θ < x)).not_ge hx.2

omit h in
/-- The corrected angle is between the angle and its image. -/
theorem lensAngle_mem (d θ : ℝ) : lensAngle ε a η d θ ∈ uIcc θ (η θ) := by
  have h1 := abs_lensHeight_le (ε := ε) (a := a) d θ
  have h2 := abs_nonneg (lensHeight ε a d θ)
  rcases le_total θ (η θ) with hle | hle
  · rw [uIcc_of_le hle]
    constructor <;> simp only [lensAngle] <;> nlinarith
  · rw [uIcc_of_ge hle]
    constructor <;> simp only [lensAngle] <;> nlinarith

/-- The corrected distance has the same height at the corrected angle. -/
theorem IsLens.lensHeight_eq (d θ : ℝ) :
    lensHeight ε a (lensRadius ε a η d θ) (lensAngle ε a η d θ) = lensHeight ε a d θ := by
  rcases eq_or_ne (lensWidth ε a θ) 0 with h0 | hne
  · have e : lensAngle ε a η d θ = θ := by simp [lensAngle, h.fixed θ h0]
    simp [lensRadius, e]
  rcases eq_or_ne |lensHeight ε a d θ| 1 with h1 | h1
  · have e : lensAngle ε a η d θ = θ := by simp [lensAngle, h1]
    simp [lensRadius, e]
  have hw : 0 < lensWidth ε a θ := (h.lensWidth_nonneg θ).lt_of_ne hne.symm
  have hw' := h.lensWidth_pos hne (lensAngle_mem (ε := ε) (a := a) d θ)
  have hlt : -1 < d / lensWidth ε a θ ∧ d / lensWidth ε a θ < 1 := by
    by_contra hn
    refine h1 ?_
    rcases not_and_or.1 hn with hh | hh
    · rw [lensHeight, min_eq_right (by linarith), max_eq_left (not_lt.1 hh), abs_neg, abs_one]
    · rw [lensHeight, min_eq_left (not_lt.1 hh), max_eq_right (by norm_num), abs_one]
  have hh : lensHeight ε a d θ = d / lensWidth ε a θ := by
    rw [lensHeight, min_eq_right hlt.2.le, max_eq_right hlt.1.le]
  have hr : lensRadius ε a η d θ =
      d / lensWidth ε a θ * lensWidth ε a (lensAngle ε a η d θ) := by
    rw [lensRadius, hh]
    field_simp
    ring
  rw [lensHeight, hr, mul_div_assoc, div_self hw'.ne', mul_one, ← lensHeight]

/-- At one height the correction is increasing. -/
theorem IsLens.strictMono_blend (v : ℝ) (hv : |v| ≤ 1) :
    StrictMono fun θ => θ + (1 - |v|) * (η θ - θ) := fun x y hxy => by
  have := h.strictMono hxy
  rcases (abs_nonneg v).eq_or_lt with h0 | h0
  · simp only [← h0]
    linarith
  · nlinarith [mul_pos h0 (sub_pos.2 hxy), mul_nonneg (sub_nonneg.2 hv) (sub_pos.2 this).le]

/-- The correction is injective. -/
theorem IsLens.lens_inj {d θ d' θ' : ℝ} (he : lensRadius ε a η d θ = lensRadius ε a η d' θ')
    (hθ : lensAngle ε a η d θ = lensAngle ε a η d' θ') : d = d' ∧ θ = θ' := by
  have hv : lensHeight ε a d θ = lensHeight ε a d' θ' := by
    rw [← h.lensHeight_eq, he, hθ, h.lensHeight_eq]
  have e : θ = θ' := (h.strictMono_blend _ (abs_lensHeight_le d θ)).injective (by
    simp only [lensAngle, ← hv] at hθ
    exact hθ)
  refine ⟨?_, e⟩
  subst e
  simp only [lensRadius, hθ, hv] at he
  linarith

/-- The correction is surjective. -/
theorem IsLens.lens_surj (d' θ' : ℝ) :
    ∃ d θ, lensRadius ε a η d θ = d' ∧ lensAngle ε a η d θ = θ' := by
  set v := lensHeight ε a d' θ'
  have hv := abs_lensHeight_le (ε := ε) (a := a) d' θ'
  obtain ⟨θ, hθ⟩ : ∃ θ, θ + (1 - |v|) * (η θ - θ) = θ' := by
    have hc : Continuous fun θ => θ + (1 - |v|) * (η θ - θ) := by
      have := h.continuous
      fun_prop
    have hval : ∀ k : ℤ, (k * (2 * Real.pi)) + (1 - |v|) * (η (k * (2 * Real.pi)) -
        k * (2 * Real.pi)) = k * (2 * Real.pi) + (1 - |v|) * η 0 := fun k => by
      have := h.turn 0 k
      rw [zero_add] at this
      rw [this, add_sub_cancel_right]
    obtain ⟨k, hk1, hk2⟩ : ∃ k : ℤ, k * (2 * Real.pi) ≤ θ' - (1 - |v|) * η 0 ∧
        θ' - (1 - |v|) * η 0 ≤ ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
      refine ⟨⌊(θ' - (1 - |v|) * η 0) / (2 * Real.pi)⌋, ?_, ?_⟩
      · exact (le_div_iff₀ Real.two_pi_pos).1 (Int.floor_le _)
      · push_cast
        exact ((div_lt_iff₀ Real.two_pi_pos).1 (Int.lt_floor_add_one _)).le
    obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc (hk1.trans hk2) hc.continuousOn
      (show θ' ∈ Icc _ _ from ⟨by simp only [hval]; linarith, by simp only [hval]; linarith⟩)
    exact ⟨θ, hθ⟩
  set d := d' - v * (lensWidth ε a θ' - lensWidth ε a θ)
  suffices e : lensHeight ε a d θ = v by
    have hA : lensAngle ε a η d θ = θ' := by rw [lensAngle, e, hθ]
    exact ⟨d, θ, by rw [lensRadius, e, hA]; simp only [d]; ring, hA⟩
  rcases eq_or_ne θ θ' with rfl | hne
  · simp [d, v]
  have hw : lensWidth ε a θ ≠ 0 := fun h0 => hne (by rw [← hθ, h.fixed θ h0]; ring)
  have hw0 : 0 < lensWidth ε a θ := (h.lensWidth_nonneg θ).lt_of_ne hw.symm
  have hw' : 0 < lensWidth ε a θ' := h.lensWidth_pos hw (by
    rw [← hθ]
    have h2 := abs_nonneg v
    rcases le_total θ (η θ) with hle | hle
    · rw [uIcc_of_le hle]
      constructor <;> nlinarith
    · rw [uIcc_of_ge hle]
      constructor <;> nlinarith)
  have hlt : -1 < d' / lensWidth ε a θ' ∧ d' / lensWidth ε a θ' < 1 := by
    by_contra hn
    refine hne ?_
    have h1 : |v| = 1 := by
      rcases not_and_or.1 hn with hh | hh
      · simp only [v, lensHeight]
        rw [min_eq_right (by linarith), max_eq_left (not_lt.1 hh), abs_neg, abs_one]
      · simp only [v, lensHeight]
        rw [min_eq_left (not_lt.1 hh), max_eq_right (by norm_num), abs_one]
    rw [← hθ, h1]
    ring
  have hv' : v = d' / lensWidth ε a θ' := by
    simp only [v, lensHeight]
    rw [min_eq_right hlt.2.le, max_eq_right hlt.1.le]
  have hd : d = v * lensWidth ε a θ := by
    simp only [d, hv']
    field_simp
    ring
  rw [lensHeight, hd, mul_div_assoc, div_self hw, mul_one, hv', min_eq_right hlt.2.le,
    max_eq_right hlt.1.le]

/-- The correction is continuous. -/
theorem IsLens.continuous_lens :
    Continuous fun p : ℝ × ℝ => (lensRadius ε a η p.1 p.2, lensAngle ε a η p.1 p.2) := by
  have hw := continuous_lensWidth (ε := ε) (a := a)
  have hη := h.continuous
  refine continuous_iff_continuousAt.2 fun ⟨d₀, θ₀⟩ => ?_
  rcases eq_or_ne (lensWidth ε a θ₀) 0 with h0 | hne
  · have hang : ContinuousAt (fun p : ℝ × ℝ => lensAngle ε a η p.1 p.2) (d₀, θ₀) := by
      have hsq : Tendsto (fun p : ℝ × ℝ => (1 - |lensHeight ε a p.1 p.2|) * (η p.2 - p.2))
          (𝓝 (d₀, θ₀)) (𝓝 0) := by
        refine squeeze_zero_norm (fun p => ?_) ((show Continuous fun p : ℝ × ℝ => ‖η p.2 - p.2‖ by
          fun_prop).tendsto' _ _ (by simp [h.fixed θ₀ h0]))
        rw [norm_mul]
        refine mul_le_of_le_one_left (norm_nonneg _) ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (abs_lensHeight_le _ _))]
        linarith [abs_nonneg (lensHeight ε a p.1 p.2)]
      have he : lensAngle ε a η d₀ θ₀ = θ₀ + 0 := by simp [lensAngle, h.fixed θ₀ h0]
      show Tendsto _ _ (𝓝 (lensAngle ε a η d₀ θ₀))
      rw [he]
      exact (continuous_snd.tendsto (d₀, θ₀)).add hsq
    refine ContinuousAt.prodMk ?_ hang
    have hzero : Tendsto (fun p : ℝ × ℝ => lensHeight ε a p.1 p.2 *
        (lensWidth ε a (lensAngle ε a η p.1 p.2) - lensWidth ε a p.2)) (𝓝 (d₀, θ₀)) (𝓝 0) := by
      have hz : Tendsto (fun p : ℝ × ℝ =>
          ‖lensWidth ε a (lensAngle ε a η p.1 p.2) - lensWidth ε a p.2‖) (𝓝 (d₀, θ₀)) (𝓝 0) := by
        have := ((hw.continuousAt.comp hang).sub
          (hw.comp continuous_snd).continuousAt).norm.tendsto
        simpa [lensAngle, h.fixed θ₀ h0] using this
      refine squeeze_zero_norm (fun p => ?_) hz
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_lensHeight_le _ _)
    have he : lensRadius ε a η d₀ θ₀ = d₀ + 0 := by
      simp [lensRadius, lensAngle, h.fixed θ₀ h0]
    show Tendsto _ _ (𝓝 (lensRadius ε a η d₀ θ₀))
    rw [he]
    exact (continuous_fst.tendsto (d₀, θ₀)).add hzero
  · have hv : ContinuousAt (fun p : ℝ × ℝ => lensHeight ε a p.1 p.2) (d₀, θ₀) :=
      continuousAt_const.max (continuousAt_const.min
        (continuousAt_fst.div (hw.comp continuous_snd).continuousAt hne))
    have hang : ContinuousAt (fun p : ℝ × ℝ => lensAngle ε a η p.1 p.2) (d₀, θ₀) :=
      continuousAt_snd.add ((continuousAt_const.sub hv.abs).mul
        ((hη.comp continuous_snd).continuousAt.sub continuousAt_snd))
    exact (continuousAt_fst.add (hv.mul ((hw.continuousAt.comp hang).sub
      (hw.comp continuous_snd).continuousAt))).prodMk hang

/-- The correction commutes with whole turns. -/
theorem IsLens.lens_add (d θ : ℝ) (k : ℤ) :
    lensRadius ε a η d (θ + k * (2 * Real.pi)) = lensRadius ε a η d θ ∧
      lensAngle ε a η d (θ + k * (2 * Real.pi)) =
        lensAngle ε a η d θ + k * (2 * Real.pi) := by
  have hv : lensHeight ε a d (θ + k * (2 * Real.pi)) = lensHeight ε a d θ := by
    rw [lensHeight, lensWidth_add, ← lensHeight]
  have hA : lensAngle ε a η d (θ + k * (2 * Real.pi)) =
      lensAngle ε a η d θ + k * (2 * Real.pi) := by
    simp only [lensAngle, hv, h.turn]
    ring
  exact ⟨by simp only [lensRadius, hv, hA, lensWidth_add], hA⟩

omit h

/-- At the width or further the correction does not move. -/
theorem lens_of_le (hε : 0 ≤ ε) (hfix : ∀ θ, lensWidth ε a θ = 0 → η θ = θ) {d θ : ℝ}
    (hd : lensWidth ε a θ ≤ |d|) :
    lensRadius ε a η d θ = d ∧ lensAngle ε a η d θ = θ := by
  have hnn : 0 ≤ lensWidth ε a θ :=
    mul_nonneg hε (Finset.prod_nonneg fun _ _ => sub_nonneg.2 (Real.cos_le_one _))
  have hA : lensAngle ε a η d θ = θ := by
    rcases hnn.eq_or_lt with h0 | h0
    · simp [lensAngle, hfix θ h0.symm]
    have h1 : |lensHeight ε a d θ| = 1 := by
      rcases le_abs'.1 hd with hh | hh
      · rw [lensHeight, min_eq_right (le_trans ((div_le_iff₀ h0).2 (by linarith)) le_rfl :
          d / lensWidth ε a θ ≤ 1), max_eq_left ((div_le_iff₀ h0).2 (by linarith)), abs_neg,
          abs_one]
      · rw [lensHeight, min_eq_left ((one_le_div h0).2 hh), max_eq_right (by norm_num), abs_one]
    simp [lensAngle, h1]
  exact ⟨by simp [lensRadius, hA], hA⟩

/-- On the circle the correction is the angle. -/
theorem lens_zero (θ : ℝ) :
    lensRadius ε a η 0 θ = 0 ∧ lensAngle ε a η 0 θ = η θ := by
  simp [lensRadius, lensAngle, lensHeight]

omit [Fintype ι] in
/-- **Corrections along a rim.**  An increasing angle on the rim of a round disc that fixes the
angles `θ` extends to a homeomorphism of the plane that keeps the disc and fixes a given smaller
disc and every given set that comes near the rim only at these angles, and there at most
quadratically. -/
theorem exists_rimCorrection [Finite ι] {o : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ) (θ : ι → ℝ) {η : ℝ → ℝ}
    (hη : Continuous η) (hmono : StrictMono η)
    (hturn : ∀ x, η (x + 2 * Real.pi) = η x + 2 * Real.pi) (hfix : ∀ l, η (θ l) = θ l)
    {S : Set (ℝ × ℝ)} {κ : ℝ} (hκ : κ < ρ ^ 2) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hS : ∀ z ∈ S, ε₀ ≤ |ρ - √((z.1 - o.1) ^ 2 + (z.2 - o.2) ^ 2)| ∨
      ∃ l, ε₀ * ‖z - circlePlanePoint o ρ (θ l)‖ ^ 2 ≤
        |ρ - √((z.1 - o.1) ^ 2 + (z.2 - o.2) ^ 2)|) :
    ∃ K : (ℝ × ℝ) ≃ₜ (ℝ × ℝ),
      (∀ x, K (circlePlanePoint o ρ x) = circlePlanePoint o ρ (η x)) ∧ (∀ z ∈ S, K z = z) ∧
      (∀ z, (z.1 - o.1) ^ 2 + (z.2 - o.2) ^ 2 ≤ κ → K z = z) ∧
      K '' roundDisc o ρ = roundDisc o ρ := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  set R : ℝ × ℝ → ℝ := fun z => √((z.1 - o.1) ^ 2 + (z.2 - o.2) ^ 2) with hR
  set M : ℝ := 2 ^ Fintype.card ι
  have hM : 0 < M := by positivity
  have hκ' : √κ < ρ := (Real.sqrt_lt' hρ).2 hκ
  -- how thin the lenses are
  obtain ⟨ε, hε, hε1, hε2, hε3, hε4⟩ : ∃ ε > 0, ε * M ≤ ε₀ ∧ ε * M ≤ ρ / 2 ∧ ε * M ≤ ρ - √κ ∧
      ε * (M * (1 / ρ + 2 / (ρ ^ 2 * ε₀))) ≤ 1 := by
    set A := min (min (ε₀ / M) (ρ / 2 / M))
      (min ((ρ - √κ) / M) (1 / (M * (1 / ρ + 2 / (ρ ^ 2 * ε₀)))))
    have h1 : A ≤ ε₀ / M := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : A ≤ ρ / 2 / M := (min_le_left _ _).trans (min_le_right _ _)
    have h3 : A ≤ (ρ - √κ) / M := (min_le_right _ _).trans (min_le_left _ _)
    have h4 : A ≤ 1 / (M * (1 / ρ + 2 / (ρ ^ 2 * ε₀))) :=
      (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨A, lt_min (lt_min (by positivity) (by positivity))
      (lt_min (div_pos (by linarith) hM) (by positivity)), ?_, ?_, ?_, ?_⟩
    exacts [(le_div_iff₀ hM).1 h1, (le_div_iff₀ hM).1 h2, (le_div_iff₀ hM).1 h3,
      (le_div_iff₀ (by positivity)).1 h4]
  have hfactor : ∀ x l, 0 ≤ 1 - Real.cos (x - θ l) ∧ 1 - Real.cos (x - θ l) ≤ 2 := fun x l =>
    ⟨sub_nonneg.2 (Real.cos_le_one _), by linarith [Real.neg_one_le_cos (x - θ l)]⟩
  have hwM : ∀ x, lensWidth ε θ x ≤ ε * M := fun x => by
    refine mul_le_mul_of_nonneg_left ?_ hε.le
    exact (Finset.prod_le_prod (fun l _ => (hfactor x l).1) fun l _ => (hfactor x l).2).trans_eq
      (by simp [M])
  have hturnZ : ∀ (x : ℝ) (k : ℤ), η (x + k * (2 * Real.pi)) = η x + k * (2 * Real.pi) := by
    intro x k
    have hp : Function.Periodic (fun y => η y - y) (2 * Real.pi) := fun y => by
      show η (y + 2 * Real.pi) - (y + 2 * Real.pi) = η y - y
      linarith [hturn y]
    linarith [show η (x + k * (2 * Real.pi)) - (x + k * (2 * Real.pi)) = η x - x from
      hp.int_mul k x]
  have hzero : ∀ x, lensWidth ε θ x = 0 → η x = x := fun x h0 => by
    obtain ⟨l, -, hl⟩ :=
      Finset.prod_eq_zero_iff.1 ((mul_eq_zero.1 h0).resolve_left hε.ne')
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 (sub_eq_zero.1 hl).symm
    rw [show x = θ l + k * (2 * Real.pi) by linarith, hturnZ, hfix]
  have hlens : IsLens ε θ η := ⟨hε, hη, hmono, hturnZ, hzero⟩
  have hstill : ∀ {d x}, lensWidth ε θ x ≤ |d| →
      lensRadius ε θ η d x = d ∧ lensAngle ε θ η d x = x :=
    fun h => lens_of_le hε.le hzero h
  have hfar : ∀ {d x}, ρ / 2 ≤ |d| → lensRadius ε θ η d x = d ∧ lensAngle ε θ η d x = x :=
    fun h => hstill ((hwM _).trans (hε2.trans h))
  have hpos : ∀ {d x}, -ρ < d → -ρ < lensRadius ε θ η d x := fun {d x} hd => by
    by_contra hn
    obtain ⟨e1, e2⟩ := hfar (x := lensAngle ε θ η d x) (d := lensRadius ε θ η d x)
      (le_abs.2 (Or.inr (by linarith [not_lt.1 hn])))
    obtain ⟨e, -⟩ := hlens.lens_inj e1.symm e2.symm
    linarith
  -- the map, in any angle of the point
  set G : ℝ → ℝ → ℝ × ℝ := fun d x =>
    circlePlanePoint o (ρ + lensRadius ε θ η d x) (lensAngle ε θ η d x)
  have hGk : ∀ d x (k : ℤ), G d (x + k * (2 * Real.pi)) = G d x := fun d x k => by
    simp [G, hlens.lens_add d x k, circlePlanePoint, Real.cos_add_int_mul_two_pi,
      Real.sin_add_int_mul_two_pi]
  let f : ℝ × ℝ → ℝ × ℝ := fun z => if z = o then o else G (R z - ρ) (rayAngle o 0 z)
  have hRc : Continuous R := by fun_prop
  have hRpos : ∀ {z}, z ≠ o → 0 < R z := fun {z} hz => Real.sqrt_pos.2 (by
    rcases not_and_or.1 (fun h => hz (Prod.ext h.1 h.2)) with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.2 h)) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.2 h)))
  have hRpt : ∀ {s x}, 0 ≤ s → R (circlePlanePoint o s x) = s := fun {s x} hs => by
    simp only [hR, Canon.sqDist_circlePlanePoint, Real.sqrt_sq hs]
  have hf : ∀ {s x}, 0 < s → f (circlePlanePoint o s x) = G (s - ρ) x := fun {s x} hs => by
    have hne : circlePlanePoint o s x ≠ o := fun h => hs.ne' (by
      rw [← hRpt (x := x) hs.le, h]
      simp [hR])
    simp only [f, if_neg hne, hRpt hs.le]
    obtain ⟨k, hk⟩ := exists_turns (o := o) hs.ne' (a := rayAngle o 0 (circlePlanePoint o s x))
      (b := x) (by
        have := Canon.circlePlanePoint_rayAngle o 0 (circlePlanePoint o s x)
        rwa [Canon.sqDist_circlePlanePoint, Real.sqrt_sq hs.le] at this)
    rw [hk, hGk]
  have hpolar : ∀ z, circlePlanePoint o (R z) (rayAngle o 0 z) = z :=
    Canon.circlePlanePoint_rayAngle o 0
  have hsame : ∀ z, (R z ≤ ρ / 2 ∨ lensWidth ε θ (rayAngle o 0 z) ≤ |R z - ρ|) → f z = z :=
      fun z hz => by
    by_cases hzo : z = o
    · simp [f, hzo]
    obtain ⟨e1, e2⟩ : lensRadius ε θ η (R z - ρ) (rayAngle o 0 z) = R z - ρ ∧
        lensAngle ε θ η (R z - ρ) (rayAngle o 0 z) = rayAngle o 0 z :=
      hz.elim (fun hz => hfar (le_abs.2 (Or.inr (by linarith)))) hstill
    simp only [f, if_neg hzo, G, e1, e2, add_sub_cancel, hpolar]
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun z => by
    by_cases hzo : z = o
    · subst hzo
      refine continuousAt_id.congr ?_
      filter_upwards [hRc.continuousAt.preimage_mem_nhds (Iio_mem_nhds
        (show R z < ρ / 2 by simp [hR]; linarith))] with w hw
      exact (hsame w (Or.inl (le_of_lt hw))).symm
    set x := rayAngle o 0 z
    obtain ⟨hoff, -⟩ := Canon.rayAngle_circlePlanePoint (c := o) (α := x - Real.pi) (θ := x)
      (hRpos hzo) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [hpolar z] at hoff
    have hloc : ContinuousAt (fun w => G (R w - ρ) (rayAngle o (x - Real.pi) w)) z := by
      have hc : Continuous fun p : ℝ × ℝ => G p.1 p.2 := by
        have h2 := hlens.continuous_lens
        exact ((Canon.contDiff_circlePlanePoint o).continuous).comp
          ((continuous_const.add h2.fst).prodMk h2.snd)
      exact ContinuousAt.comp (f := fun w => (R w - ρ, rayAngle o (x - Real.pi) w))
        hc.continuousAt ((hRc.continuousAt.sub continuousAt_const).prodMk
          hoff.contDiffAt.continuousAt)
    refine hloc.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hzo] with w hw
    conv_rhs => rw [← Canon.circlePlanePoint_rayAngle o (x - Real.pi) w]
    exact (hf (hRpos hw)).symm
  have hinj : Function.Injective f := fun z w h => by
    have hne : ∀ {z}, z ≠ o → f z ≠ o := fun {z} hz h0 => by
      have := congrArg R h0
      simp only [f, if_neg hz, G] at this
      rw [hRpt (by linarith [hpos (x := rayAngle o 0 z) (d := R z - ρ) (by linarith [hRpos hz])])]
        at this
      simp [hR] at this
      linarith [hpos (x := rayAngle o 0 z) (d := R z - ρ) (by linarith [hRpos hz])]
    by_cases hz : z = o
    · by_contra hzw
      exact hne (fun hw => hzw (hz.trans hw.symm)) (h.symm.trans (by simp [f, hz]))
    by_cases hw : w = o
    · exact absurd (h.trans (by simp [f, hw])) (hne hz)
    have hz1 := hpos (x := rayAngle o 0 z) (d := R z - ρ) (by linarith [hRpos hz])
    have hw1 := hpos (x := rayAngle o 0 w) (d := R w - ρ) (by linarith [hRpos hw])
    simp only [f, if_neg hz, if_neg hw, G] at h
    have hr := congrArg R h
    rw [hRpt (by linarith), hRpt (by linarith), add_right_inj] at hr
    rw [hr] at h
    obtain ⟨k, hk⟩ := exists_turns (by linarith) h
    obtain ⟨hr', hk'⟩ := hlens.lens_add (R w - ρ) (rayAngle o 0 w) k
    obtain ⟨e1, e2⟩ := hlens.lens_inj (hr.trans hr'.symm) (hk.trans hk'.symm)
    rw [← hpolar z, ← hpolar w, sub_left_inj.1 e1, e2]
    simp [circlePlanePoint, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  have hsurj : Function.Surjective f := fun w => by
    by_cases hw : w = o
    · exact ⟨o, by simp [f, hw]⟩
    obtain ⟨d, x, hd, hx⟩ := hlens.lens_surj (R w - ρ) (rayAngle o 0 w)
    have hdρ : -ρ < d := by
      by_contra hn
      obtain ⟨e1, -⟩ := hfar (x := x) (d := d) (le_abs.2 (Or.inr (by linarith [not_lt.1 hn])))
      rw [hd] at e1
      linarith [hRpos hw, not_lt.1 hn]
    refine ⟨circlePlanePoint o (ρ + d) x, ?_⟩
    rw [hf (by linarith), show ρ + d - ρ = d by ring]
    simp only [G, hd, hx, add_sub_cancel, hpolar]
  have hproper : Tendsto f (cocompact _) (cocompact _) := by
    refine Tendsto.congr' ?_ tendsto_id
    filter_upwards [(isCompact_roundDisc o (2 * ρ)).compl_mem_cocompact] with z hz
    refine (hsame z (Or.inr ?_)).symm
    have h2 : 2 * ρ < R z := Real.lt_sqrt (by positivity) |>.2 (not_le.1 hz)
    exact (hwM _).trans (hε2.trans (le_abs.2 (Or.inl (by linarith))))
  have hprop : IsProperMap f := isProperMap_iff_tendsto_cocompact.2 ⟨hcont, hproper⟩
  let K : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    (isHomeomorph_iff_continuous_isClosedMap_bijective.2
      ⟨hcont, hprop.isClosedMap, hinj, hsurj⟩).homeomorph
  refine ⟨K, fun x => ?_, fun z hz => hsame z (Or.inr ?_), fun z hz => hsame z (Or.inr ?_), ?_⟩
  · show f _ = _
    rw [hf hρ, sub_self]
    simp [G, lens_zero]
  · rcases hS z hz with h | ⟨l, hl⟩
    · rw [abs_sub_comm]
      exact (hwM _).trans (hε1.trans h)
    rw [abs_sub_comm]
    rcases le_or_gt (ρ / 2) |ρ - R z| with hbig | hsmall
    · exact (hwM _).trans (hε2.trans hbig)
    set x := rayAngle o 0 z
    set Δ := ‖circlePlanePoint o ρ x - circlePlanePoint o ρ (θ l)‖
    have hΔ : Δ ^ 2 ≤ (ρ + 2 / ε₀) * |ρ - R z| := by
      have h1 : ‖circlePlanePoint o ρ x - z‖ ≤ |ρ - R z| := by
        have key : ∀ s, ‖circlePlanePoint o ρ x - circlePlanePoint o s x‖ ≤ |ρ - s| := fun s => by
          simp only [circlePlanePoint, Prod.mk_sub_mk, add_sub_add_left_eq_sub, ← sub_mul,
            Prod.norm_def, Real.norm_eq_abs, abs_mul]
          exact max_le (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
            (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
        have := key (R z)
        rwa [hpolar z] at this
      have h2 : ‖z - circlePlanePoint o ρ (θ l)‖ ^ 2 ≤ |ρ - R z| / ε₀ := by
        rw [le_div_iff₀ hε₀]
        linarith
      have h3 : Δ ≤ |ρ - R z| + ‖z - circlePlanePoint o ρ (θ l)‖ :=
        (norm_sub_le_norm_sub_add_norm_sub _ z _).trans (add_le_add h1 le_rfl)
      calc Δ ^ 2 ≤ (|ρ - R z| + ‖z - circlePlanePoint o ρ (θ l)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h3 2
        _ ≤ 2 * (|ρ - R z| * |ρ - R z|) + 2 * (|ρ - R z| / ε₀) := by
            nlinarith [sq_nonneg (|ρ - R z| - ‖z - circlePlanePoint o ρ (θ l)‖)]
        _ ≤ ρ * |ρ - R z| + 2 * (|ρ - R z| / ε₀) := by
            nlinarith [abs_nonneg (ρ - R z)]
        _ = _ := by ring
    have hcos : 1 - Real.cos (x - θ l) ≤ Δ ^ 2 / ρ ^ 2 := by
      have hx : |ρ * (Real.cos x - Real.cos (θ l))| ≤ Δ ∧
          |ρ * (Real.sin x - Real.sin (θ l))| ≤ Δ := by
        constructor <;> simp only [Δ, Prod.norm_def, Real.norm_eq_abs, circlePlanePoint,
          Prod.mk_sub_mk, add_sub_add_left_eq_sub, ← mul_sub]
        exacts [le_max_left _ _, le_max_right _ _]
      have hid : 2 * ρ ^ 2 * (1 - Real.cos (x - θ l)) = (ρ * (Real.cos x - Real.cos (θ l))) ^ 2 +
          (ρ * (Real.sin x - Real.sin (θ l))) ^ 2 := by
        rw [Real.cos_sub]
        linear_combination -ρ ^ 2 * Real.cos_sq_add_sin_sq x -
          ρ ^ 2 * Real.cos_sq_add_sin_sq (θ l)
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_le_sq' (abs_le.1 hx.1).1 (abs_le.1 hx.1).2,
        sq_le_sq' (abs_le.1 hx.2).1 (abs_le.1 hx.2).2]
    have hw : lensWidth ε θ x ≤ ε * (M * (Δ ^ 2 / ρ ^ 2)) := by
      refine mul_le_mul_of_nonneg_left ?_ hε.le
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l), mul_comm M]
      refine mul_le_mul hcos ?_ (Finset.prod_nonneg fun i _ => (hfactor x i).1)
        (by positivity)
      refine (Finset.prod_le_prod (fun i _ => (hfactor x i).1) fun i _ => (hfactor x i).2).trans ?_
      simp only [Finset.prod_const, M]
      exact pow_le_pow_right₀ (by norm_num) (Finset.card_le_univ _)
    calc lensWidth ε θ x ≤ ε * (M * ((ρ + 2 / ε₀) * |ρ - R z| / ρ ^ 2)) :=
          hw.trans (by gcongr)
      _ = ε * (M * (1 / ρ + 2 / (ρ ^ 2 * ε₀))) * |ρ - R z| := by field_simp
      _ ≤ 1 * |ρ - R z| := mul_le_mul_of_nonneg_right hε4 (abs_nonneg _)
      _ = |ρ - R z| := one_mul _
  · have h1 : R z ≤ √κ := Real.sqrt_le_sqrt hz
    exact (hwM _).trans (hε3.trans (le_abs.2 (Or.inr (by linarith))))
  have hsign : ∀ z, R (f z) ≤ ρ ↔ R z ≤ ρ := fun z => by
    by_cases hz : z = o
    · simp [f, hz]
    simp only [f, if_neg hz, G]
    have hd := hpos (x := rayAngle o 0 z) (d := R z - ρ) (by linarith [hRpos hz])
    rw [hRpt (by linarith), add_le_iff_nonpos_right]
    conv_rhs => rw [← sub_nonpos]
    set d := R z - ρ
    set x := rayAngle o 0 z
    rcases eq_or_ne (lensWidth ε θ x) 0 with h0 | h0
    · have e : lensRadius ε θ η d x = d := by simp [lensRadius, lensAngle, hzero x h0]
      rw [e]
    have hw : 0 < lensWidth ε θ x := (hlens.lensWidth_nonneg x).lt_of_ne h0.symm
    have hw' := hlens.lensWidth_pos h0 (lensAngle_mem (ε := ε) (a := θ) d x)
    have key : ∀ {e y : ℝ}, 0 < lensWidth ε θ y → (lensHeight ε θ e y ≤ 0 ↔ e ≤ 0) :=
      fun {e y} hy => by
        simp only [lensHeight, max_le_iff, min_le_iff, div_le_iff₀ hy, zero_mul]
        exact ⟨fun h => h.2.resolve_left (by norm_num), fun h => ⟨by norm_num, Or.inr h⟩⟩
    rw [← key hw', hlens.lensHeight_eq, key hw]
  ext y
  obtain ⟨z, rfl⟩ := K.surjective y
  rw [K.injective.mem_set_image]
  have hmem : ∀ p : ℝ × ℝ, p ∈ roundDisc o ρ ↔ R p ≤ ρ := fun p => (Real.sqrt_le_left hρ.le).symm
  rw [hmem, hmem]
  exact (hsign z).symm

end FloerLinks.Adapted

end
