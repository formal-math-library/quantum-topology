/-
Coordinates about the meridian discs of a rounded handle.
-/
import Canon.Lemmas.Kirby.ZeroTrace.HandleRounding
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Coordinates about the discs of a rounded handle

In the coordinates `(a, b)` of a handle with rounded corner the boundary is the zero set of the
depth `d`.  Where `0 < b.re` it is fibred by `θ = arg b`, each fibre being the disc `‖a‖ ≤ 1` of
the handle continued by the radial annulus `‖a‖ = 1 ≤ ‖b‖` of the attaching torus.  The map
`discCoord` reads a point there as `(Z, tan θ, d)` with `Z = cos θ • R • (a / ‖a‖)`, where `R` is
`‖a‖` on the disc and `‖b‖` on the annulus, and `discPoint` is its inverse.

## Main definitions

* `Kirby.SlideHandlebody.depth`, `Kirby.SlideHandlebody.sector`.
* `Kirby.SlideHandlebody.discCoord`, `Kirby.SlideHandlebody.discPoint`.

## Main results

* `Kirby.SlideHandlebody.discPoint_discCoord`, `Kirby.SlideHandlebody.discCoord_discPoint`.
* `Kirby.SlideHandlebody.contDiffAt_discCoord`, `Kirby.SlideHandlebody.contDiffAt_discPoint`.
* `Kirby.SlideHandlebody.discCoord_of_norm_fst_eq_one`: on the attaching torus `Z = b.re • a`.
-/

open Set Metric Filter CornerRounding
open scoped ContDiff Topology

noncomputable section

namespace Kirby.SlideHandlebody

open HandleRounding

/-- The depth below the rounded boundary. -/
def depth (q : ℂ × ℂ) : ℝ := wCoord q + profile (uCoord q)

/-- The points near the boundary at which the second coordinate has positive real part. -/
def sector : Set (ℂ × ℂ) := {q | 0 < q.2.re ∧ |depth q| < 1 / 4 ∧ ‖q.1‖ < 2}

/-- The coordinates about the discs. -/
def discCoord (q : ℂ × ℂ) : ℂ × ℝ × ℝ :=
  ((q.2.re / ‖q.2‖ * (1 + (‖q.2‖ - 1 + depth q / 2) / max ‖q.1‖ (1 / 4))) • q.1,
    q.2.im / q.2.re, depth q)

/-- The radius of a point given by its coordinates, measured in its disc. -/
def discRadius (p : ℂ × ℝ × ℝ) : ℝ := ‖p.1‖ * √(1 + p.2.1 ^ 2)

/-- The sum of the two radii, less `2`, of a point given by its coordinates. -/
def discSum (p : ℂ × ℝ × ℝ) : ℝ := discRadius p - 1 - p.2.2 / 2

/-- The point with given coordinates about the discs. -/
def discPoint (p : ℂ × ℝ × ℝ) : ℂ × ℂ :=
  ((√(1 + p.2.1 ^ 2) * (1 - (discSum p + profile (discSum p)) /
      (2 * max (discRadius p) (1 / 4)))) • p.1,
    ((discSum p + 2 - p.2.2 + profile (discSum p)) / 2 / √(1 + p.2.1 ^ 2)) •
      (1 + p.2.1 • Complex.I))

/-- The depth does not see the arguments. -/
theorem depth_eq (q : ℂ × ℂ) :
    depth q = ‖q.1‖ - ‖q.2‖ + profile (‖q.1‖ + ‖q.2‖ - 2) := rfl

/-- The profile is nonnegative. -/
theorem profile_nonneg (u : ℝ) : 0 ≤ profile u :=
  mul_nonneg (sub_nonneg.2 (window_le_one _)) (abs_nonneg u)

/-- Far left the profile is the negative of its argument. -/
theorem profile_of_le {u : ℝ} (h : u ≤ -(3 / 2000)) : profile u = -u := by
  rw [profile_eq_abs (by rw [abs_of_nonpos (by linarith)]; linarith), abs_of_nonpos (by linarith)]

/-- Far right the profile is its argument. -/
theorem profile_of_ge {u : ℝ} (h : 3 / 2000 ≤ u) : profile u = u := by
  rw [profile_eq_abs (by rw [abs_of_nonneg (by linarith)]; linarith), abs_of_nonneg (by linarith)]

/-- The three zones of the profile. -/
theorem profile_cases (u : ℝ) : (u ≤ -(3 / 2000) ∧ profile u = -u) ∨
    (3 / 2000 ≤ u ∧ profile u = u) ∨
    (-(3 / 2000) < u ∧ u < 3 / 2000 ∧ 0 ≤ profile u ∧ profile u ≤ 3 / 2000) := by
  rcases le_or_gt u (-(3 / 2000)) with h | h
  · exact .inl ⟨h, profile_of_le h⟩
  rcases le_or_gt (3 / 2000) u with h' | h'
  · exact .inr (.inl ⟨h', profile_of_ge h'⟩)
  · exact .inr (.inr ⟨h, h', profile_nonneg u,
      (profile_le_abs u).trans (abs_le.2 ⟨h.le, h'.le⟩)⟩)

/-- In the sector the second radius is at least `3/4`. -/
theorem norm_snd_ge {q : ℂ × ℂ} (hq : q ∈ sector) : 3 / 4 ≤ ‖q.2‖ := by
  obtain ⟨hb, hd, hx⟩ := hq
  rw [depth_eq, abs_lt] at hd
  rcases profile_cases (‖q.1‖ + ‖q.2‖ - 2) with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, h', e, e'⟩ <;>
    linarith [norm_nonneg q.1, hd.1, hd.2]

/-- In the sector, near the centres of the discs, the depth only sees the second radius. -/
theorem uCoord_le_of_norm_lt {q : ℂ × ℂ} (hq : q ∈ sector) (h : ‖q.1‖ < 7 / 10) :
    uCoord q ≤ -(3 / 2000) ∧ depth q = 2 - 2 * ‖q.2‖ := by
  obtain ⟨hb, hd, hx⟩ := hq
  have hu : uCoord q ≤ -(3 / 2000) := by
    rw [depth_eq, abs_lt] at hd
    rcases profile_cases (‖q.1‖ + ‖q.2‖ - 2) with ⟨h', e⟩ | ⟨h', e⟩ | ⟨h', h'', e, e'⟩
    · exact h'
    all_goals linarith [norm_nonneg q.1, hd.1, hd.2]
  refine ⟨hu, ?_⟩
  rw [depth, profile_of_le hu, wCoord, uCoord]
  ring

/-- In the sector the radius in the disc is at least the smaller of the first radius and `1/2`. -/
theorem radius_ge {q : ℂ × ℂ} (hq : q ∈ sector) :
    min ‖q.1‖ (1 / 2) ≤ ‖q.1‖ + ‖q.2‖ - 1 + depth q / 2 := by
  rcases lt_or_ge ‖q.1‖ (7 / 10) with h | h
  · rw [(uCoord_le_of_norm_lt hq h).2]
    linarith [min_le_left ‖q.1‖ (1 / 2 : ℝ)]
  obtain ⟨hb, hd, hx⟩ := hq
  rw [depth_eq, abs_lt] at hd
  rw [depth_eq]
  have := min_le_right ‖q.1‖ (1 / 2 : ℝ)
  rcases profile_cases (‖q.1‖ + ‖q.2‖ - 2) with ⟨h', e⟩ | ⟨h', e⟩ | ⟨h', h'', e, e'⟩ <;>
    linarith [norm_nonneg q.1, hd.1, hd.2]

/-- The factor that turns the first radius into the radius in the disc. -/
theorem stretch_mul_norm {q : ℂ × ℂ} (hq : q ∈ sector) :
    (1 + (‖q.2‖ - 1 + depth q / 2) / max ‖q.1‖ (1 / 4)) * ‖q.1‖ =
      ‖q.1‖ + ‖q.2‖ - 1 + depth q / 2 := by
  rcases le_total (1 / 4) ‖q.1‖ with h | h
  · rw [max_eq_left h]
    field_simp [(lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) h).ne']
    ring
  · rw [(uCoord_le_of_norm_lt hq (by linarith)).2]
    ring

/-- The length of the second coordinate over its real part. -/
theorem sqrt_one_add_sq_div {b : ℂ} (hb : 0 < b.re) :
    √(1 + (b.im / b.re) ^ 2) = ‖b‖ / b.re := by
  have h : 1 + (b.im / b.re) ^ 2 = (‖b‖ / b.re) ^ 2 := by
    rw [div_pow ‖b‖, Complex.sq_norm, Complex.normSq_apply]
    field_simp
  rw [h, Real.sqrt_sq (div_nonneg (norm_nonneg _) hb.le)]

/-- The radius in the disc, from the coordinates of a point of the sector. -/
theorem discRadius_discCoord {q : ℂ × ℂ} (hq : q ∈ sector) :
    discRadius (discCoord q) = ‖q.1‖ + ‖q.2‖ - 1 + depth q / 2 := by
  have hy := norm_snd_ge hq
  have hR := radius_ge hq
  have h0 : (0 : ℝ) ≤ ‖q.1‖ + ‖q.2‖ - 1 + depth q / 2 :=
    le_trans (le_min (norm_nonneg _) (by norm_num)) hR
  rw [discRadius, discCoord, norm_smul, sqrt_one_add_sq_div hq.1, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (div_nonneg hq.1.le (norm_nonneg _))]
  have e := congrArg abs (stretch_mul_norm hq)
  rw [abs_mul, abs_norm, abs_of_nonneg h0] at e
  rw [← e]
  have := hq.1.ne'
  field_simp

/-- **The coordinates about the discs determine the point.** -/
theorem discPoint_discCoord {q : ℂ × ℂ} (hq : q ∈ sector) : discPoint (discCoord q) = q := by
  have hy := norm_snd_ge hq
  have hre := hq.1.ne'
  have hy0 : ‖q.2‖ ≠ 0 := by positivity
  have hs : discSum (discCoord q) = uCoord q := by
    rw [discSum, discRadius_discCoord hq, discCoord, uCoord]
    ring
  refine Prod.ext ?_ ?_
  · simp only [discPoint, hs, discRadius_discCoord hq]
    rw [discCoord, sqrt_one_add_sq_div hq.1, smul_smul]
    convert one_smul ℝ q.1 using 2
    rcases le_total (1 / 4) ‖q.1‖ with h | h
    · have hR : 1 / 4 ≤ ‖q.1‖ + ‖q.2‖ - 1 + depth q / 2 :=
        le_trans (le_min h (by norm_num)) (radius_ge hq)
      rw [max_eq_left h, max_eq_left hR]
      have hx0 : ‖q.1‖ ≠ 0 := by linarith
      have hlin : uCoord q + profile (uCoord q) =
          2 * (‖q.2‖ - 1 + depth q / 2) := by rw [depth, uCoord, wCoord]; ring
      rw [hlin, show ‖q.1‖ + ‖q.2‖ - 1 + depth q / 2 =
        ‖q.1‖ + (‖q.2‖ - 1 + depth q / 2) by ring]
      have hR0 : ‖q.1‖ + (‖q.2‖ - 1 + depth q / 2) ≠ 0 := by linarith
      generalize ‖q.2‖ - 1 + depth q / 2 = t at hR0 ⊢
      field_simp
      ring
    · obtain ⟨hu, hd'⟩ := uCoord_le_of_norm_lt hq (by linarith)
      rw [profile_of_le hu, hd']
      field_simp
      ring
  · simp only [discPoint, hs]
    rw [discCoord, sqrt_one_add_sq_div hq.1]
    have e : (uCoord q + 2 - depth q + profile (uCoord q)) / 2 = ‖q.2‖ := by
      rw [depth, uCoord, wCoord]; ring
    rw [e, div_div_eq_mul_div, mul_div_cancel_left₀ _ hy0]
    apply Complex.ext <;> simp
    field_simp

/-- The two radii of the point with given coordinates. -/
theorem norm_discPoint {p : ℂ × ℝ × ℝ} (hp : |p.2.2| < 1 / 4) :
    ‖(discPoint p).1‖ = (discSum p + 2 + p.2.2 - profile (discSum p)) / 2 ∧
    ‖(discPoint p).2‖ = (discSum p + 2 - p.2.2 + profile (discSum p)) / 2 ∧
    ‖(discPoint p).1‖ < 2 ∧ 3 / 4 ≤ ‖(discPoint p).2‖ ∧
    (1 / 4 ≤ discRadius p → 1 / 4 ≤ ‖(discPoint p).1‖) ∧
    (discRadius p ≤ 1 / 4 → discSum p + profile (discSum p) = 0) := by
  obtain ⟨Z, u, d⟩ := p
  rw [abs_lt] at hp
  have hR : 0 ≤ discRadius (Z, u, d) := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  set R := discRadius (Z, u, d) with hRdef
  set s := discSum (Z, u, d) with hsdef
  have hs : s = R - 1 - d / 2 := rfl
  set X := (s + 2 + d - profile s) / 2 with hX
  set Y := (s + 2 - d + profile s) / 2 with hY
  have hfacts : 0 ≤ X ∧ X < 2 ∧ 3 / 4 ≤ Y ∧ (1 / 4 ≤ R → 1 / 4 ≤ X) ∧
      (R ≤ 1 / 4 → s + profile s = 0) := by
    rcases profile_cases s with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, h', e, e'⟩ <;>
      refine ⟨?_, ?_, ?_, fun hR' => ?_, fun hR' => ?_⟩ <;>
      (try simp only [hX, hY]) <;> linarith [hp.1, hp.2]
  obtain ⟨hX0, hX2, hY0, hX4, hz⟩ := hfacts
  have hsq : 0 < √(1 + u ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h1 : ‖(discPoint (Z, u, d)).1‖ = X := by
    simp only [discPoint, ← hsdef, ← hRdef, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_pos hsq]
    have e : ∀ c, √(1 + u ^ 2) * c * ‖Z‖ = R * c := fun c => by
      rw [hRdef, discRadius]; ring
    rw [e]
    rcases le_total (1 / 4) R with h | h
    · rw [max_eq_left h, ← abs_of_nonneg hR, ← abs_mul, abs_of_nonneg hR,
        show R * (1 - (s + profile s) / (2 * R)) = X by
          field_simp [show R ≠ 0 by linarith]
          rw [hX, hs]
          ring, abs_of_nonneg hX0]
    · rw [hz h]
      simp only [zero_div, sub_zero, abs_one, mul_one, hX]
      linarith [hz h]
  have h2 : ‖(discPoint (Z, u, d)).2‖ = Y := by
    have hn : ‖(1 : ℂ) + u • Complex.I‖ = √(1 + u ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]
      congr 1
      simp
      ring
    simp only [discPoint, ← hsdef, norm_smul, hn, Real.norm_eq_abs]
    rw [← hY, abs_of_nonneg (div_nonneg (by linarith) hsq.le), div_mul_cancel₀ _ hsq.ne']
  exact ⟨h1, h2, h1 ▸ hX2, h2 ▸ hY0, fun h => h1 ▸ hX4 h, hz⟩

/-- The point with given coordinates lies in the sector, at the given depth. -/
theorem discPoint_mem_sector {p : ℂ × ℝ × ℝ} (hp : |p.2.2| < 1 / 4) :
    discPoint p ∈ sector ∧ depth (discPoint p) = p.2.2 := by
  obtain ⟨h1, h2, hx, hy, -, -⟩ := norm_discPoint hp
  have hd : depth (discPoint p) = p.2.2 := by
    rw [depth_eq, h1, h2]
    ring_nf
  have hs : 0 < √(1 + p.2.1 ^ 2) := Real.sqrt_pos.2 (by positivity)
  refine ⟨⟨?_, hd.symm ▸ hp, hx⟩, hd⟩
  have : (discPoint p).2.re =
      (discSum p + 2 - p.2.2 + profile (discSum p)) / 2 / √(1 + p.2.1 ^ 2) := by
    simp [discPoint]
  rw [this, ← h2]
  exact div_pos (by linarith) hs

/-- **Every triple of coordinates of small depth is taken.** -/
theorem discCoord_discPoint {p : ℂ × ℝ × ℝ} (hp : |p.2.2| < 1 / 4) :
    discCoord (discPoint p) = p := by
  obtain ⟨h1, h2, hx, hy, hx4, hz⟩ := norm_discPoint hp
  obtain ⟨hmem, hd⟩ := discPoint_mem_sector hp
  obtain ⟨Z, u, d⟩ := p
  set s := discSum (Z, u, d) with hsdef
  set R := discRadius (Z, u, d) with hRdef
  have hs : s = R - 1 - d / 2 := rfl
  simp only at h1 h2 hd
  have hsq : 0 < √(1 + u ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hY : (s + 2 - d + profile s) / 2 ≠ 0 := by rw [← h2]; linarith
  have hre : (discPoint (Z, u, d)).2.re = (s + 2 - d + profile s) / 2 / √(1 + u ^ 2) := by
    simp [discPoint, hsdef]
  have him : (discPoint (Z, u, d)).2.im =
      (s + 2 - d + profile s) / 2 / √(1 + u ^ 2) * u := by
    simp [discPoint, hsdef]
  refine Prod.ext ?_ (Prod.ext ?_ hd)
  · simp only [discCoord, hre, h1, h2, hd]
    simp only [discPoint, ← hsdef, ← hRdef, smul_smul]
    convert one_smul ℝ Z using 2
    rcases le_total (1 / 4) R with h | h
    · have hX := h1 ▸ hx4 h
      rw [max_eq_left h, max_eq_left hX]
      have hR0 : R ≠ 0 := by linarith
      rw [show s + profile s = 2 * (R - (s + 2 + d - profile s) / 2) by rw [hs]; ring,
        show (s + 2 - d + profile s) / 2 - 1 + d / 2 = R - (s + 2 + d - profile s) / 2 by
          rw [hs]; ring]
      generalize (s + 2 + d - profile s) / 2 = X at hX ⊢
      generalize (s + 2 - d + profile s) / 2 = Y at hY ⊢
      have hX0 : X ≠ 0 := by linarith
      field_simp
      ring
    · have := hz h
      rw [show s + profile s = 0 from this, show (s + 2 - d + profile s) / 2 = 1 - d / 2 by
        linarith]
      have hd2 : (1 : ℝ) - d / 2 ≠ 0 := by linarith [(abs_lt.1 hp).2]
      simp only [show (1 - d / 2) - 1 + d / 2 = 0 by ring, zero_div, add_zero,
        sub_zero, mul_one]
      generalize (1 : ℝ) - d / 2 = Y at hd2 ⊢
      field_simp
  · simp only [discCoord, hre, him]
    rw [mul_comm, mul_div_assoc, div_self (div_ne_zero hY hsq.ne'), mul_one]

/-- The depth is smooth on the sector. -/
theorem contDiffAt_depth {q : ℂ × ℂ} (hq : q ∈ sector) : ContDiffAt ℝ ∞ depth q := by
  have hy : q.2 ≠ 0 := fun h => by have := hq.1; simp [h] at this
  rcases lt_or_ge ‖q.1‖ (1 / 2) with h | h
  · refine (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_norm_snd hy))
      : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => 2 - 2 * ‖p.2‖) q).congr_of_eventuallyEq ?_
    obtain ⟨hu, -⟩ := uCoord_le_of_norm_lt hq (by linarith)
    have hu' : uCoord q < -(7 / 10000) := by linarith
    have hc : Continuous uCoord :=
      (continuous_fst.norm.add continuous_snd.norm).sub continuous_const
    have hev : ∀ᶠ p in 𝓝 q, |depth p| < 1 / 4 ∧ 0 < p.2.re ∧ ‖p.1‖ < 7 / 10 := by
      refine (continuous_regionFun.abs.continuousAt.eventually_lt continuousAt_const hq.2.1).and
        (((Complex.continuous_re.comp continuous_snd).continuousAt.eventually
          (eventually_gt_nhds hq.1)).and ?_)
      exact continuous_fst.norm.continuousAt.eventually_lt continuousAt_const (by linarith)
    filter_upwards [hev] with p hp
    exact (uCoord_le_of_norm_lt ⟨hp.2.1, hp.1, by linarith [hp.2.2]⟩ hp.2.2).2
  · have hx : q.1 ≠ 0 := norm_ne_zero_iff.1 (by linarith)
    exact ((contDiffAt_norm_fst hx).sub (contDiffAt_norm_snd hy)).add
      (contDiff_profile.contDiffAt.comp q
        (((contDiffAt_norm_fst hx).add (contDiffAt_norm_snd hy)).sub contDiffAt_const))

/-- The sector is open. -/
theorem isOpen_sector : IsOpen sector :=
  (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd)).inter
    ((isOpen_lt continuous_regionFun.abs continuous_const).inter
      (isOpen_lt continuous_fst.norm continuous_const))

/-- The coordinates about the discs are smooth on the sector. -/
theorem contDiffAt_discCoord {q : ℂ × ℂ} (hq : q ∈ sector) : ContDiffAt ℝ ∞ discCoord q := by
  have hy : q.2 ≠ 0 := fun h => by have := hq.1; simp [h] at this
  have hre : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => p.2.re) q :=
    Complex.reCLM.contDiff.contDiffAt.comp q contDiffAt_snd
  have him : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => p.2.im) q :=
    Complex.imCLM.contDiff.contDiffAt.comp q contDiffAt_snd
  refine ContDiffAt.prodMk ?_ ((him.div hre hq.1.ne').prodMk (contDiffAt_depth hq))
  rcases lt_or_ge ‖q.1‖ (1 / 2) with h | h
  · refine ((hre.div (contDiffAt_norm_snd hy) (norm_ne_zero_iff.2 hy)).smul
      contDiffAt_fst).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_sector.mem_nhds hq,
      continuous_fst.norm.continuousAt.eventually_lt continuousAt_const
        (show ‖q.1‖ < 7 / 10 by linarith)] with p hp hp'
    rw [(uCoord_le_of_norm_lt hp hp').2]
    rw [show ‖p.2‖ - 1 + (2 - 2 * ‖p.2‖) / 2 = 0 by ring, zero_div, add_zero, mul_one]
    rfl
  · have hx : q.1 ≠ 0 := norm_ne_zero_iff.1 (by linarith)
    refine (((hre.div (contDiffAt_norm_snd hy) (norm_ne_zero_iff.2 hy)).mul
      ((contDiffAt_const (c := (1 : ℝ))).add
        ((((contDiffAt_norm_snd hy).sub (contDiffAt_const (c := (1 : ℝ)))).add
        ((contDiffAt_depth hq).div_const 2)).div (contDiffAt_norm_fst hx)
          (norm_ne_zero_iff.2 hx)))).smul contDiffAt_fst).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_const.eventually_lt continuous_fst.norm.continuousAt
      (show (1 / 4 : ℝ) < ‖q.1‖ by linarith)] with p hp
    rw [max_eq_left hp.le]
    rfl

/-- The point with given coordinates depends smoothly on them. -/
theorem contDiffAt_discPoint {p : ℂ × ℝ × ℝ} (hp : |p.2.2| < 1 / 4) :
    ContDiffAt ℝ ∞ discPoint p := by
  have hd : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ × ℝ => p.2.2) p :=
    (contDiff_snd.comp contDiff_snd).contDiffAt
  have hu : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ × ℝ => p.2.1) p :=
    (contDiff_fst.comp contDiff_snd).contDiffAt
  have hs : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ × ℝ => √(1 + p.2.1 ^ 2)) p :=
    (contDiffAt_const.add (hu.pow 2)).sqrt (by positivity)
  have hI : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ × ℝ => (1 : ℂ) + p.2.1 • Complex.I) p :=
    contDiffAt_const.add (hu.smul contDiffAt_const)
  have hs0 : √(1 + p.2.1 ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hcR : Continuous discRadius := continuous_fst.norm.mul (by fun_prop)
  rcases lt_or_ge (discRadius p) (1 / 4) with h | h
  · refine ((hs.smul contDiffAt_fst).prodMk
      ((((contDiffAt_const (c := (1 : ℝ))).sub (hd.div_const 2)).div hs hs0).smul hI)).congr_of_eventuallyEq ?_
    filter_upwards [hcR.continuousAt.eventually_lt continuousAt_const h,
      ((continuous_snd.comp continuous_snd).abs).continuousAt.eventually_lt continuousAt_const hp]
      with x hx hx'
    have hz := (norm_discPoint hx').2.2.2.2.2 hx.le
    refine Prod.ext ?_ ?_
    · simp only [discPoint, hz]
      simp
    · simp only [discPoint]
      congr 2
      linarith
  · have hZ : p.1 ≠ 0 := fun e => by
      rw [discRadius, e, norm_zero, zero_mul] at h
      linarith
    have hR : ContDiffAt ℝ ∞ discRadius p :=
      ((contDiffAt_norm ℝ hZ).comp p contDiffAt_fst).mul hs
    have hS : ContDiffAt ℝ ∞ discSum p := (hR.sub contDiffAt_const).sub (hd.div_const 2)
    have hP : ContDiffAt ℝ ∞ (fun x => profile (discSum x)) p :=
      contDiff_profile.contDiffAt.comp p hS
    refine ContDiffAt.prodMk ?_
      ((((((hS.add contDiffAt_const).sub hd).add hP).div_const 2).div hs hs0).smul hI)
    refine ((hs.mul ((contDiffAt_const (c := (1 : ℝ))).sub ((hS.add hP).div (contDiffAt_const.mul hR)
      (mul_ne_zero two_ne_zero (by linarith))))).smul contDiffAt_fst).congr_of_eventuallyEq ?_
    rcases eq_or_lt_of_le h with h' | h'
    · filter_upwards [hcR.continuousAt.eventually_lt continuousAt_const
        (show discRadius p < 3 / 10 by linarith),
        ((continuous_snd.comp continuous_snd).abs).continuousAt.eventually_lt continuousAt_const hp]
        with x hx hx'
      have hz : discSum x + profile (discSum x) = 0 := by
        have : discSum x ≤ -(3 / 2000) := by
          have hx2 : |x.2.2| < 1 / 4 := hx'
          rw [discSum]; linarith [(abs_lt.1 hx2).1]
        rw [profile_of_le this]; ring
      simp [hz]
    · filter_upwards [continuousAt_const.eventually_lt hcR.continuousAt h'] with x hx
      rw [max_eq_left hx.le]
      rfl

/-- On the attaching torus outside the disc the coordinates are `(b.re • a, b.im / b.re, 0)`. -/
theorem discCoord_of_norm_fst_eq_one {q : ℂ × ℂ} (hb : 0 < q.2.re) (hx : ‖q.1‖ = 1)
    (hy : 21 / 20 ≤ ‖q.2‖) :
    q ∈ sector ∧ discCoord q = (q.2.re • q.1, q.2.im / q.2.re, 0) := by
  have hd : depth q = 0 := by
    rw [depth_eq, hx, profile_of_ge (by linarith)]; ring
  refine ⟨⟨hb, by rw [hd]; norm_num, by rw [hx]; norm_num⟩, ?_⟩
  rw [discCoord, hd, hx]
  refine Prod.ext (congrArg (· • q.1) ?_) rfl
  have : ‖q.2‖ ≠ 0 := by linarith
  rw [max_eq_left (by norm_num : (1 / 4 : ℝ) ≤ 1)]
  field_simp
  ring

/-- At depth `0` beyond the disc the point lies on the attaching torus. -/
theorem discPoint_of_discRadius_ge {Z : ℂ} {u : ℝ} (h : 21 / 20 ≤ discRadius (Z, u, 0)) :
    ‖(discPoint (Z, u, 0)).1‖ = 1 ∧ ‖(discPoint (Z, u, 0)).2‖ = discRadius (Z, u, 0) := by
  have hp : |((Z, u, (0 : ℝ)) : ℂ × ℝ × ℝ).2.2| < 1 / 4 := by norm_num
  obtain ⟨h1, h2, -⟩ := norm_discPoint hp
  have hs : 3 / 2000 ≤ discSum (Z, u, 0) := by
    simp only [discSum]; linarith
  rw [profile_of_ge hs] at h1 h2
  simp only [discSum] at h1 h2
  exact ⟨by linarith, by linarith⟩

end Kirby.SlideHandlebody

end
