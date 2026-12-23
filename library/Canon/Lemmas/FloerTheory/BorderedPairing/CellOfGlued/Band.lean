/-
Bands of a plane sector and the stretch of a band onto the sector.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Bands of a sector

A band is the part of a plane sector between two radii.  The band between the radii `5/8` and
`3/4` is carried onto the whole sector of radius `3/4` by a continuous injective map that fixes
the outer side; the inner side goes to the parts of the two edges near the vertex.

## Main definitions

* `FloerTheory.BorderedPairing.CutBand.band`, `openBand`: the bands.
* `FloerTheory.BorderedPairing.CutBand.stretch`: the stretch.

## Main results

* `FloerTheory.BorderedPairing.CutBand.isOpen_openBand`, `band_subset_closure_openBand`.
* `FloerTheory.BorderedPairing.CutBand.continuousOn_stretch`, `injOn_stretch`,
  `exists_stretch_eq`: the stretch is a homeomorphism of the band onto the sector.
-/

open Set Metric Filter
open scoped Real Topology

noncomputable section

namespace FloerTheory.BorderedPairing.CutBand

variable {m h a b : ℝ}

/-- The point of radius `p.1` at the angle `p.2` from the direction `m`. -/
def polar (m : ℝ) (p : ℝ × ℝ) : ℂ :=
  (p.1 : ℂ) * Complex.exp (((m + p.2 : ℝ) : ℂ) * Complex.I)

/-- The angle of a number from the direction `m`, in `(-π, π]`. -/
def offset (m : ℝ) (z : ℂ) : ℝ :=
  Complex.arg (z * Complex.exp (((-m : ℝ) : ℂ) * Complex.I))

/-- The closed band between two radii of the sector of half-angle `h` about the direction `m`. -/
def band (m h a b : ℝ) : Set ℂ :=
  {z | ‖z‖ ∈ Icc a b ∧ |offset m z| ≤ h}

/-- The open band. -/
def openBand (m h a b : ℝ) : Set ℂ :=
  {z | ‖z‖ ∈ Ioo a b ∧ |offset m z| < h}

/-- The norm of a point in polar coordinates. -/
theorem norm_polar {p : ℝ × ℝ} (hp : 0 ≤ p.1) : ‖polar m p‖ = p.1 := by
  rw [polar, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hp]

/-- The polar coordinates are continuous. -/
theorem continuous_polar : Continuous (polar m) := by
  unfold polar
  fun_prop

/-- The angle of a point in polar coordinates. -/
theorem offset_polar {p : ℝ × ℝ} (hp : 0 < p.1) (hp' : p.2 ∈ Ioc (-π) π) :
    offset m (polar m p) = p.2 := by
  have : polar m p * Complex.exp (((-m : ℝ) : ℂ) * Complex.I) =
      (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) := by
    rw [polar, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [offset, this, Complex.exp_mul_I]
  exact Complex.arg_mul_cos_add_sin_mul_I hp hp'

/-- Every number has polar coordinates. -/
theorem polar_offset (z : ℂ) : polar m (‖z‖, offset m z) = z := by
  have hn : ‖z * Complex.exp (((-m : ℝ) : ℂ) * Complex.I)‖ = ‖z‖ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have h1 := Complex.norm_mul_exp_arg_mul_I (z * Complex.exp (((-m : ℝ) : ℂ) * Complex.I))
  rw [hn] at h1
  rw [polar, offset, show (((m + Complex.arg (z * Complex.exp (((-m : ℝ) : ℂ) * Complex.I)) : ℝ) :
      ℂ) * Complex.I) = (m : ℂ) * Complex.I +
      (Complex.arg (z * Complex.exp (((-m : ℝ) : ℂ) * Complex.I)) : ℂ) * Complex.I by
    push_cast
    ring, Complex.exp_add, mul_left_comm, h1, mul_left_comm, ← Complex.exp_add]
  simp

/-- The turned number is in the slit plane when its angle is not `π`. -/
theorem mul_exp_mem_slitPlane {z : ℂ} (hz : z ≠ 0) (hh : h < π) (ho : |offset m z| ≤ h) :
    z * Complex.exp (((-m : ℝ) : ℂ) * Complex.I) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff_arg]
  exact ⟨fun he => by
    have : offset m z = π := he
    rw [this, abs_of_pos Real.pi_pos] at ho
    linarith, mul_ne_zero hz (Complex.exp_ne_zero _)⟩

/-- The angle is continuous off the opposite direction. -/
theorem continuousAt_offset {z : ℂ} (hz : z ≠ 0) (hh : h < π) (ho : |offset m z| ≤ h) :
    ContinuousAt (offset m) z :=
  ContinuousAt.comp (g := Complex.arg)
    (Complex.continuousAt_arg (mul_exp_mem_slitPlane hz hh ho))
    (continuous_id.mul continuous_const).continuousAt

/-- The open band is open. -/
theorem isOpen_openBand (ha : 0 ≤ a) (hh : h < π) : IsOpen (openBand m h a b) := by
  refine isOpen_iff_mem_nhds.2 fun z hz => ?_
  have hz0 : z ≠ 0 := fun h0 => by
    have := hz.1.1
    rw [h0, norm_zero] at this
    linarith
  exact inter_mem
    (continuous_norm.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hz.1))
    ((continuous_abs.continuousAt.comp (continuousAt_offset hz0 hh hz.2.le)).preimage_mem_nhds
      (isOpen_Iio.mem_nhds hz.2))

/-- The band is the image of a rectangle. -/
theorem band_eq_image (ha : 0 < a) (hh : h < π) :
    band m h a b = polar m '' (Icc a b ×ˢ Icc (-h) h) := by
  refine Subset.antisymm (fun z hz => ⟨(‖z‖, offset m z), ⟨hz.1, abs_le.1 hz.2⟩, polar_offset z⟩) ?_
  rintro _ ⟨p, ⟨hp, hp'⟩, rfl⟩
  have h0 : 0 < p.1 := ha.trans_le hp.1
  refine ⟨(norm_polar h0.le).symm ▸ hp, ?_⟩
  rw [offset_polar h0 ⟨by linarith [hp'.1], by linarith [hp'.2]⟩]
  exact abs_le.2 hp'

/-- The band is compact. -/
theorem isCompact_band (ha : 0 < a) (hh : h < π) : IsCompact (band m h a b) :=
  band_eq_image (b := b) (m := m) ha hh ▸
    (isCompact_Icc.prod isCompact_Icc).image continuous_polar

/-- The band is in the closure of the open band. -/
theorem band_subset_closure_openBand (ha : 0 < a) (hab : a < b) (h0 : 0 < h) (hh : h < π) :
    band m h a b ⊆ closure (openBand m h a b) := by
  rw [band_eq_image ha hh, ← closure_Ioo hab.ne, ← closure_Ioo (show -h ≠ h by linarith),
    ← closure_prod_eq]
  refine (image_closure_subset_closure_image continuous_polar).trans (closure_mono ?_)
  rintro _ ⟨p, ⟨hp, hp'⟩, rfl⟩
  have hp0 : 0 < p.1 := ha.trans hp.1
  refine ⟨(norm_polar hp0.le).symm ▸ hp, ?_⟩
  rw [offset_polar hp0 ⟨by linarith [hp'.1], by linarith [hp'.2]⟩]
  exact abs_lt.2 hp'

/-! ### The angle against an angle of a turn -/

/-- In a sector inside the turn `[-2π, 0]` the angle of a number from the direction `m` is the
difference of the angles. -/
theorem offset_eq {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Icc (-(2 * π)) 0)
    (hlo : -(2 * π) < m - h) (hhi : m + h < 0)
    (hcl : |θ - m| ≤ h ∨ |offset m ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))| ≤ h) :
    offset m ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = θ - m := by
  rcases hcl with hcl | hcl
  · rw [show (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = polar m (r, θ - m) by
      simp [polar]]
    rw [abs_le] at hcl
    exact offset_polar hr ⟨by linarith, by linarith⟩
  · set z := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) with hz
    set s := offset m z
    have hzn : ‖z‖ = r := by
      rw [hz, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr.le]
    have he := polar_offset (m := m) z
    rw [hzn, polar, hz] at he
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') he)
    have hn' : m + s = θ + n * (2 * π) := by
      simpa [← hz] using congrArg Complex.im hn
    rw [abs_le] at hcl
    rcases lt_trichotomy n 0 with hneg | rfl | hpos
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      nlinarith [hθ.2, Real.pi_pos]
    · simp only [Int.cast_zero, zero_mul, add_zero] at hn'
      linarith
    · have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith [hθ.1, Real.pi_pos]

/-- Such an angle is in the closed sector exactly when the number is. -/
theorem abs_offset_le_iff {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Icc (-(2 * π)) 0)
    (hlo : -(2 * π) < m - h) (hhi : m + h < 0) :
    |offset m ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))| ≤ h ↔
      θ ∈ Icc (m - h) (m + h) := by
  constructor <;> intro h'
  · rw [offset_eq hr hθ hlo hhi (.inr h'), abs_le] at h'
    exact ⟨by linarith, by linarith⟩
  · have : |θ - m| ≤ h := abs_le.2 ⟨by linarith [h'.1], by linarith [h'.2]⟩
    rwa [offset_eq hr hθ hlo hhi (.inl this)]

/-- Such an angle is in the open sector exactly when the number is. -/
theorem abs_offset_lt_iff {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Icc (-(2 * π)) 0)
    (hlo : -(2 * π) < m - h) (hhi : m + h < 0) :
    |offset m ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))| < h ↔
      θ ∈ Ioo (m - h) (m + h) := by
  constructor <;> intro h'
  · rw [offset_eq hr hθ hlo hhi (.inr h'.le), abs_lt] at h'
    exact ⟨by linarith, by linarith⟩
  · have : |θ - m| < h := abs_lt.2 ⟨by linarith [h'.1], by linarith [h'.2]⟩
    rwa [offset_eq hr hθ hlo hhi (.inl this.le)]

/-! ### The stretch -/

/-- The height of the image of the point with the coordinates `(u, v)` of the band. -/
def height (u v : ℝ) : ℝ :=
  1 - v + v * |u| / 2

/-- The stretch: the point at the fraction `u` of the half-angle and the fraction `v` of the way
to the inner side goes to the radius `3/4 · height u v`, at the angle in proportion to
`u (1 - v/2) / height u v`. -/
def stretch (m h : ℝ) (z : ℂ) : ℂ :=
  polar m (3 / 4 * height (offset m z / h) (6 - 8 * ‖z‖),
    h * (offset m z / h * (1 - (6 - 8 * ‖z‖) / 2) / height (offset m z / h) (6 - 8 * ‖z‖)))

/-- The numerator is at most the height, and equal only on the edges and the inner side. -/
theorem abs_le_height {u v : ℝ} (hu : |u| ≤ 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    |u * (1 - v / 2)| ≤ height u v ∧
      (|u * (1 - v / 2)| = height u v → |u| = 1 ∨ v = 1) := by
  have h2 : 0 ≤ 1 - v / 2 := by linarith [hv.2]
  rw [abs_mul, abs_of_nonneg h2, height]
  refine ⟨by nlinarith [hv.2, abs_nonneg u], fun he => ?_⟩
  rcases mul_eq_zero.1 (show (1 - |u|) * (1 - v) = 0 by linarith) with h' | h'
  · exact .inl (by linarith)
  · exact .inr (by linarith)

/-- The height is at most one, and less than one below the outer side inside the band. -/
theorem height_le_one {u v : ℝ} (hu : |u| ≤ 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    height u v ≤ 1 ∧ (0 < v → height u v < 1) := by
  rw [height]
  exact ⟨by nlinarith [hv.1], fun h' => by nlinarith⟩

/-- Coordinates of the band with the same image are the same. -/
theorem eq_of_height_eq {u v u' v' : ℝ} (hu : |u| ≤ 1) (hu' : |u'| ≤ 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (hv' : v' ∈ Icc (0 : ℝ) 1) (hX : u * (1 - v / 2) = u' * (1 - v' / 2))
    (hY : height u v = height u' v') : u = u' ∧ v = v' := by
  have h2 : 0 < 1 - v / 2 := by linarith [hv.2]
  have h2' : 0 < 1 - v' / 2 := by linarith [hv'.2]
  have ha : |u| * (1 - v / 2) = |u'| * (1 - v' / 2) := by
    have := congrArg (fun x => |x|) hX
    simpa only [abs_mul, abs_of_pos h2, abs_of_pos h2'] using this
  simp only [height] at hY
  have key : (v' - v) * ((2 - v') - |u|) = 0 := by linear_combination (2 - v') * hY - v' * ha
  have hvv : v = v' := by
    rcases mul_eq_zero.1 key with h' | h'
    · linarith
    · have hu1 : |u| = 1 := by linarith [hv'.2]
      have hv1 : v' = 1 := by linarith
      subst hv1
      have : |u'| = 2 - v := by rw [hu1] at ha; linarith
      linarith [hv.2]
  subst hvv
  exact ⟨mul_right_cancel₀ h2.ne' hX, rfl⟩

/-- The coordinates of a point of the band are in the square. -/
theorem coords_mem (h0 : 0 < h) {z : ℂ} (hz : z ∈ band m h (5 / 8) (3 / 4)) :
    |offset m z / h| ≤ 1 ∧ 6 - 8 * ‖z‖ ∈ Icc (0 : ℝ) 1 :=
  ⟨by rw [abs_div, abs_of_pos h0, div_le_one h0]; exact hz.2,
    by linarith [hz.1.2], by linarith [hz.1.1]⟩

/-- The stretched point is in the sector. -/
theorem stretch_spec (h0 : 0 < h) (hh : h < π) {z : ℂ} (hz : z ∈ band m h (5 / 8) (3 / 4)) :
    ‖stretch m h z‖ = 3 / 4 * height (offset m z / h) (6 - 8 * ‖z‖) ∧
      |offset m (stretch m h z)| ≤ h ∧
      (0 < ‖stretch m h z‖ → offset m (stretch m h z) =
        h * (offset m z / h * (1 - (6 - 8 * ‖z‖) / 2) /
          height (offset m z / h) (6 - 8 * ‖z‖))) := by
  obtain ⟨hu, hv⟩ := coords_mem h0 hz
  obtain ⟨hle, -⟩ := abs_le_height hu hv
  set Y := height (offset m z / h) (6 - 8 * ‖z‖) with hYdef
  set X := offset m z / h * (1 - (6 - 8 * ‖z‖) / 2) with hXdef
  have hY0 : 0 ≤ Y := (abs_nonneg X).trans hle
  have hn : ‖stretch m h z‖ = 3 / 4 * Y := norm_polar (show 0 ≤ 3 / 4 * Y by positivity)
  have hb : |h * (X / Y)| ≤ h := by
    rw [abs_mul, abs_of_pos h0, abs_div, abs_of_nonneg hY0]
    exact mul_le_of_le_one_right h0.le (div_le_one_of_le₀ hle hY0)
  have ho : 0 < Y → offset m (stretch m h z) = h * (X / Y) := fun hpos => by
    rw [abs_le] at hb
    exact offset_polar (show 0 < 3 / 4 * Y by positivity) ⟨by linarith, by linarith⟩
  refine ⟨hn, ?_, fun hpos => ho (by rw [hn] at hpos; linarith)⟩
  rcases hY0.eq_or_lt with he | hpos
  · rw [show stretch m h z = 0 by rw [← norm_eq_zero, hn, ← he, mul_zero], offset, zero_mul,
      Complex.arg_zero, abs_zero]
    exact h0.le
  · rw [ho hpos]
    exact hb

/-- The stretch fixes the outer side. -/
theorem stretch_of_norm_eq (h0 : 0 < h) {z : ℂ} (hz : ‖z‖ = 3 / 4) : stretch m h z = z := by
  conv_rhs => rw [← polar_offset (m := m) z]
  rw [stretch, hz, height]
  norm_num [mul_div_cancel₀ _ h0.ne']

/-- The stretch is injective on the band. -/
theorem injOn_stretch (h0 : 0 < h) (hh : h < π) :
    InjOn (stretch m h) (band m h (5 / 8) (3 / 4)) := by
  intro z hz w hw he
  obtain ⟨hu, hv⟩ := coords_mem h0 hz
  obtain ⟨hu', hv'⟩ := coords_mem h0 hw
  obtain ⟨hn, -, ho⟩ := stretch_spec h0 hh hz
  obtain ⟨hn', -, ho'⟩ := stretch_spec h0 hh hw
  have hY : height (offset m z / h) (6 - 8 * ‖z‖) = height (offset m w / h) (6 - 8 * ‖w‖) := by
    have := hn.symm.trans (he ▸ hn')
    linarith
  have hX : offset m z / h * (1 - (6 - 8 * ‖z‖) / 2) =
      offset m w / h * (1 - (6 - 8 * ‖w‖) / 2) := by
    rcases ((abs_nonneg _).trans (abs_le_height hu hv).1).eq_or_lt with h' | h'
    · rw [abs_nonpos_iff.1 ((abs_le_height hu hv).1.trans h'.ge),
        abs_nonpos_iff.1 ((abs_le_height hu' hv').1.trans (hY ▸ h'.ge))]
    · have hpos : 0 < ‖stretch m h z‖ := by rw [hn]; positivity
      have := (ho hpos).symm.trans (he ▸ ho' (he ▸ hpos))
      rw [← hY] at this
      field_simp at this ⊢
      linarith
  obtain ⟨huu, hvv⟩ := eq_of_height_eq hu hu' hv hv' hX hY
  have hnorm : ‖z‖ = ‖w‖ := by linarith
  have hoff : offset m z = offset m w := by
    field_simp at huu
    linarith
  rw [← polar_offset (m := m) z, hnorm, hoff, polar_offset]

/-- The stretch is continuous on the band. -/
theorem continuousOn_stretch (h0 : 0 < h) (hh : h < π) :
    ContinuousOn (stretch m h) (band m h (5 / 8) (3 / 4)) := by
  set B := band m h (5 / 8) (3 / 4)
  set Y : ℂ → ℝ := fun z => height (offset m z / h) (6 - 8 * ‖z‖)
  set X : ℂ → ℝ := fun z => offset m z / h * (1 - (6 - 8 * ‖z‖) / 2)
  have hoff : ContinuousOn (offset m) B := fun z hz => (continuousAt_offset (fun h' => by
    have := hz.1.1
    rw [h', norm_zero] at this
    linarith) hh hz.2).continuousWithinAt
  have hY : ContinuousOn Y B := by
    simp only [Y, height]
    fun_prop
  have hX : ContinuousOn X B := by
    simp only [X]
    fun_prop
  intro z hz
  rcases eq_or_ne (Y z) 0 with h' | h'
  · have hval : stretch m h z = 0 := by
      rw [← norm_eq_zero, (stretch_spec h0 hh hz).1]
      simp [show height (offset m z / h) (6 - 8 * ‖z‖) = 0 from h']
    have hlim : Tendsto (fun w => 3 / 4 * Y w) (𝓝[B] z) (𝓝 0) := by
      simpa [h'] using ((hY z hz).const_mul (3 / 4 : ℝ)).tendsto
    refine ContinuousWithinAt.congr_of_eventuallyEq ?_ Filter.EventuallyEq.rfl rfl
    rw [ContinuousWithinAt, hval, tendsto_zero_iff_norm_tendsto_zero]
    exact hlim.congr' (eventually_nhdsWithin_of_forall fun w hw => (stretch_spec h0 hh hw).1.symm)
  · exact continuous_polar.continuousAt.comp_continuousWithinAt
      (((hY z hz).const_mul _).prodMk (((hX z hz).div (hY z hz) h').const_mul _))

/-- **Every point of the sector is stretched from one of the band**, strictly inside when it is. -/
theorem exists_stretch_eq (h0 : 0 < h) (hh : h < π) {w : ℂ} (hw : ‖w‖ ≤ 3 / 4)
    (hwo : |offset m w| ≤ h) :
    ∃ z ∈ band m h (5 / 8) (3 / 4), stretch m h z = w := by
  set Y₀ := ‖w‖ * (4 / 3) with hY₀
  set X₀ := Y₀ * (offset m w / h) with hX₀
  have hY0 : 0 ≤ Y₀ := by positivity
  have hY1 : Y₀ ≤ 1 := by rw [hY₀]; linarith
  have hX1 : |X₀| ≤ Y₀ := by
    rw [hX₀, abs_mul, abs_of_nonneg hY0, abs_div, abs_of_pos h0]
    exact mul_le_of_le_one_right hY0 (div_le_one_of_le₀ hwo h0.le)
  set v₀ := min 1 (2 - 2 * |X₀|) with hv₀
  have hv00 : 0 ≤ v₀ := le_min zero_le_one (by linarith)
  set F : ℝ → ℝ := fun v => 1 - v + v * |X₀| / (2 - v) with hF
  obtain ⟨v, hv, hFv⟩ : ∃ v ∈ Icc 0 v₀, F v = Y₀ := by
    refine intermediate_value_Icc' hv00 ?_ ⟨?_, by simp [hF, hY1]⟩
    · exact (continuousOn_const.sub continuousOn_id).add
        ((continuousOn_id.mul continuousOn_const).div
          (continuousOn_const.sub continuousOn_id) fun x hx => by
          simp only [sub_ne_zero]
          linarith [hx.2.trans (min_le_left 1 (2 - 2 * |X₀|))])
    · refine le_trans ?_ hX1
      rcases le_total (2 - 2 * |X₀|) 1 with h' | h'
      · rw [hv₀, min_eq_right h', hF]
        rcases (abs_nonneg X₀).eq_or_lt with h'' | h''
        · linarith
        · simp only
          rw [show (2 : ℝ) - (2 - 2 * |X₀|) = 2 * |X₀| by ring, mul_div_mul_right _ _ h''.ne']
          linarith
      · rw [hv₀, min_eq_left h', hF]
        norm_num
  have hv1 : v ≤ 1 := hv.2.trans (min_le_left _ _)
  have hvX : |X₀| ≤ 1 - v / 2 := by linarith [hv.2.trans (min_le_right 1 (2 - 2 * |X₀|))]
  set u := X₀ / (1 - v / 2) with hu
  have hden : 0 < 1 - v / 2 := by linarith
  have hu1 : |u| ≤ 1 := by
    rw [hu, abs_div, abs_of_pos hden]
    exact div_le_one_of_le₀ hvX hden.le
  have hH : height u v = Y₀ := by
    rw [← hFv, hF, height, hu, abs_div, abs_of_pos hden]
    field_simp
  set z := polar m ((6 - v) / 8, h * u)
  have hr : 0 < (6 - v) / 8 := by linarith
  have hhu : |h * u| ≤ h := by
    rw [abs_mul, abs_of_pos h0]
    exact mul_le_of_le_one_right h0.le hu1
  have hzn : ‖z‖ = (6 - v) / 8 := norm_polar (p := ((6 - v) / 8, h * u)) hr.le
  have hzo : offset m z = h * u := by
    rw [abs_le] at hhu
    exact offset_polar (p := ((6 - v) / 8, h * u)) hr ⟨by linarith, by linarith⟩
  refine ⟨z, ⟨⟨by rw [hzn]; linarith, by rw [hzn]; linarith [hv.1]⟩, hzo ▸ hhu⟩, ?_⟩
  rw [stretch, hzo, hzn, show 6 - 8 * ((6 - v) / 8) = v by ring,
    mul_div_cancel_left₀ _ h0.ne', hH, hu, div_mul_cancel₀ _ hden.ne']
  rcases hY0.eq_or_lt with h' | h'
  · have : w = 0 := by rw [← norm_eq_zero]; linarith
    simp [polar, ← h', this]
  · conv_rhs => rw [← polar_offset (m := m) w]
    rw [hX₀, mul_div_cancel_left₀ _ h'.ne', mul_div_cancel₀ _ h0.ne', hY₀]
    congr 2
    ring

/-- The inside of the band goes inside the sector, and only it does. -/
theorem stretch_mem_openBand_iff (h0 : 0 < h) (hh : h < π) {z : ℂ}
    (hz : z ∈ band m h (5 / 8) (3 / 4)) :
    stretch m h z ∈ openBand m h 0 (3 / 4) ↔ z ∈ openBand m h (5 / 8) (3 / 4) := by
  obtain ⟨hu, hv⟩ := coords_mem h0 hz
  obtain ⟨hn, hle, ho⟩ := stretch_spec h0 hh hz
  obtain ⟨hxy, hxy'⟩ := abs_le_height hu hv
  obtain ⟨-, hlt⟩ := height_le_one hu hv
  constructor
  · intro hs
    refine ⟨⟨lt_of_le_of_ne hz.1.1 fun he => ?_, lt_of_le_of_ne hz.1.2 fun he => ?_⟩,
      lt_of_le_of_ne hz.2 fun he => ?_⟩
    · have hv1 : 6 - 8 * ‖z‖ = 1 := by rw [← he]; norm_num
      have hpos : (0 : ℝ) < ‖stretch m h z‖ := hs.1.1
      have habs := hs.2
      rw [hn, hv1, height] at hpos
      rw [ho hs.1.1, hv1, height, abs_mul, abs_of_pos h0, abs_div, abs_mul] at habs
      norm_num [abs_div] at habs hpos
      rw [show |offset m z| / |h| * (1 / 2) = |offset m z| / |h| / 2 by ring,
        div_self (half_pos hpos).ne', mul_one] at habs
      exact lt_irrefl _ habs
    · have := hs.1.2
      rw [hn, he, height] at this
      norm_num at this
    · have hu1 : |offset m z / h| = 1 := by rw [abs_div, abs_of_pos h0, he, div_self h0.ne']
      have habs := hs.2
      have h2 : 0 < 1 - (6 - 8 * ‖z‖) / 2 := by linarith [hv.2]
      rw [ho hs.1.1, height, abs_mul, abs_of_pos h0, abs_div, abs_mul, hu1, abs_of_pos h2,
        one_mul, mul_one, show 1 - (6 - 8 * ‖z‖) + (6 - 8 * ‖z‖) / 2 =
          1 - (6 - 8 * ‖z‖) / 2 by ring, abs_of_pos h2, div_self h2.ne', mul_one] at habs
      exact lt_irrefl _ habs
  · rintro ⟨⟨hr, hr'⟩, hlt'⟩
    have hv' : 0 < 6 - 8 * ‖z‖ ∧ 6 - 8 * ‖z‖ < 1 := ⟨by linarith, by linarith⟩
    have hstrict : |offset m z / h * (1 - (6 - 8 * ‖z‖) / 2)| <
        height (offset m z / h) (6 - 8 * ‖z‖) := lt_of_le_of_ne hxy fun he => by
      rcases hxy' he with h' | h'
      · rw [abs_div, abs_of_pos h0, div_eq_one_iff_eq h0.ne'] at h'
        linarith
      · linarith
    have hpos := (abs_nonneg _).trans_lt hstrict
    refine ⟨⟨by rw [hn]; positivity, by rw [hn]; linarith [hlt hv'.1]⟩, ?_⟩
    rw [ho (by rw [hn]; positivity), abs_mul, abs_of_pos h0, abs_div, abs_of_pos hpos]
    exact mul_lt_of_lt_one_right h0 ((div_lt_one hpos).2 hstrict)

/-- The stretched point is in the closed disc of radius `3/4`. -/
theorem norm_stretch_le (h0 : 0 < h) (hh : h < π) {z : ℂ} (hz : z ∈ band m h (5 / 8) (3 / 4)) :
    ‖stretch m h z‖ ≤ 3 / 4 := by
  obtain ⟨hu, hv⟩ := coords_mem h0 hz
  rw [(stretch_spec h0 hh hz).1]
  linarith [(height_le_one hu hv).1]

/-- On an edge or on the inner side the stretched point is on an edge of the sector or is the
vertex. -/
theorem stretch_edge (h0 : 0 < h) (hh : h < π) {z : ℂ} (hz : z ∈ band m h (5 / 8) (3 / 4))
    (he : ‖z‖ = 5 / 8 ∨ |offset m z| = h) :
    stretch m h z = 0 ∨ |offset m (stretch m h z)| = h := by
  rcases eq_or_ne ‖stretch m h z‖ 0 with h' | h'
  · exact .inl (norm_eq_zero.1 h')
  obtain ⟨hn, hle, -⟩ := stretch_spec h0 hh hz
  refine .inr (le_antisymm hle (not_lt.1 fun hlt => ?_))
  rcases (norm_stretch_le h0 hh hz).eq_or_lt with hn' | hn'
  · rcases he with he | he
    · obtain ⟨hu, hv⟩ := coords_mem h0 hz
      rw [hn, he, height] at hn'
      norm_num at hn'
      linarith
    · obtain ⟨hu, hv⟩ := coords_mem h0 hz
      rcases hv.1.eq_or_lt with hv' | hv'
      · rw [stretch_of_norm_eq h0 (by linarith), he] at hlt
        exact lt_irrefl _ hlt
      · linarith [(height_le_one hu hv).2 hv']
  · have := (stretch_mem_openBand_iff h0 hh hz).1
      ⟨⟨lt_of_le_of_ne (norm_nonneg _) (Ne.symm h'), hn'⟩, hlt⟩
    rcases he with he | he
    · linarith [this.1.1]
    · linarith [this.2]

end FloerTheory.BorderedPairing.CutBand
