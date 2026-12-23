/-
The coordinates in which thin bands along a crossing are the standard crossing of ribbons.
-/
import Canon.Bridge.Proofs.Skein.InverseUnion
import Canon.Bridge.Proofs.Skein.Marked.SmoothingProfiles
import Canon.Lemmas.Skein.SurfaceChart
import Canon.Lemmas.Skein.TangleSkeinStack
import Canon.Other.Proofs.Lemmas.Skein.StatedClosed.Columns

/-!
# The thin cube of a crossing

The crossing of the stated tangles of framed curves is drawn in a column, with a bump on the upper
strand. The standard crossing of bands consists of two vertical ribbons of a fixed width. A map of
space that scales the plane and is thin in the vertical direction carries the standard ribbons to
vertical bands of width `ε` along the strands with a bump, and the same map carries the two
smoothings to vertical bands along the smoothings.

## Main definitions and results

* `Published2.Links.StatedTangle.thinCube`: the map of space.
* `Published2.Links.StatedTangle.thinCube_overRibbon`,
  `Published2.Links.StatedTangle.thinCube_underRibbon`,
  `Published2.Links.StatedTangle.thinCube_smoothing`: the images of the ribbons.
* `Published2.Links.StatedTangle.thinCube_image_ribbonCrossing`,
  `Published2.Links.StatedTangle.thinCube_image_ribbonASmoothing`,
  `Published2.Links.StatedTangle.thinCube_image_ribbonBSmoothing`: the images of the three standard
  pictures are thin vertical ribbons.
* `Published2.Links.StatedTangle.isOrientedBall_thinCube`: followed by a column over a plane chart
  the map is an oriented coordinate ball.
-/

noncomputable section

open Set Function Canon Canon.Skein Skein Skein.MarkedBridge
open Skein.OtherBridge (acrossCoord alongCoord half_le_smoothTransition smoothingCores space_ext)
open scoped Manifold ContDiff

namespace Published2.Links.StatedTangle

/-- A bump which is `1` at `0` and vanishes where `|x| ≥ 1/8`. -/
def middle (x : ℝ) : ℝ := Real.smoothTransition (1 - 64 * (x * x))

/-- A smooth step: `0` below the height `-1/4` and `1` above the height `1/4`. -/
def gate (z : ℝ) : ℝ := Real.smoothTransition (2 * z + 1 / 2)

/-- The height of the core of the standard ribbons near a point: `hill X` over the first axis above
the other ribbon, `-hill Y` over the second axis below it, and `0` near the smoothings. -/
def coreHeight (X Y Z : ℝ) : ℝ :=
  middle Y * hill X - middle X * hill Y + middle X * middle Y * (2 * gate Z - 1)

/-- The thin cube of a crossing: the plane is scaled by `1/4`, and the heights over the core of the
standard ribbons by `ε / 32`. -/
def thinCube (ε : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0 / 4, p 1 / 4, (ε * p 2 + (1 - ε) * coreHeight (p 0) (p 1) (p 2) -
    cubeShift (1 / 4) (p 0) (p 1)) / 32]

variable {ε : ℝ}

/-! ### The bump and the gate -/

theorem middle_zero : middle 0 = 1 := by
  simp [middle, Real.smoothTransition.one_of_one_le]

theorem middle_nonneg (x : ℝ) : 0 ≤ middle x := Real.smoothTransition.nonneg _

theorem middle_le_one (x : ℝ) : middle x ≤ 1 := Real.smoothTransition.le_one _

/-- The bump is supported in the middle. -/
theorem middle_of_le {x : ℝ} (h : 1 / 8 ≤ |x|) : middle x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith [abs_mul_abs_self x])

theorem gate_nonneg (z : ℝ) : 0 ≤ gate z := Real.smoothTransition.nonneg _

theorem gate_le_one (z : ℝ) : gate z ≤ 1 := Real.smoothTransition.le_one _

/-- Where the bump does not vanish the hill is high. -/
theorem half_le_hill {x : ℝ} (h : |x| < 1 / 8) : 1 / 2 ≤ hill x :=
  half_le_smoothTransition (by nlinarith [abs_mul_abs_self x, abs_nonneg x])

/-! ### The ribbons of the crossing -/

/-- The upper ribbon goes to a thin band along the strand with a bump. -/
theorem thinCube_overRibbon (x s : ℝ) (hs : |s| ≤ 1) :
    thinCube ε (overRibbon (x, s)) = !₂[x / 4, 0, bend ((x / 4) ^ 2) + ε * s / 128] := by
  have key : middle x * (gate (hill x + s / 4) - 1) = 0 := by
    rcases le_or_gt (1 / 8) |x| with h | h
    · rw [middle_of_le h, zero_mul]
    · rw [gate, Real.smoothTransition.one_of_one_le, sub_self, mul_zero]
      linarith [half_le_hill h, (abs_le.1 hs).1]
  have e : (1 / 4 * x) ^ 2 = (x / 4) ^ 2 := by ring
  ext i
  fin_cases i
  · simp [thinCube, overRibbon]
  · simp [thinCube, overRibbon]
  · simp only [thinCube, overRibbon, coreHeight, cubeShift, middle_zero, hill_zero, e,
      Fin.reduceFinMk, Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (1 - ε) / 16 * key

/-- The lower ribbon goes to a thin band along the flat strand. -/
theorem thinCube_underRibbon (y s : ℝ) (hs : |s| ≤ 1) :
    thinCube ε (underRibbon (y, s)) = !₂[0, y / 4, ε * s / 128] := by
  have key : middle y * gate (-hill y + s / 4) = 0 := by
    rcases le_or_gt (1 / 8) |y| with h | h
    · rw [middle_of_le h, zero_mul]
    · rw [gate, Real.smoothTransition.zero_of_nonpos, mul_zero]
      linarith [half_le_hill h, (abs_le.1 hs).2]
  have hb : bend ((1 / 4 * 0) ^ 2) = 1 / 16 := by
    simp [bend, Real.smoothTransition.one_of_one_le]
  ext i
  fin_cases i
  · simp [thinCube, underRibbon]
  · simp [thinCube, underRibbon]
  · simp only [thinCube, underRibbon, coreHeight, cubeShift, middle_zero, hill_zero, hb,
      Fin.reduceFinMk, Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (1 - ε) / 16 * key

/-! ### The smoothings -/

/-- A smoothing stays away from the origin. -/
theorem one_eighth_le_of_mem_smoothingCores {κ : ℝ} (hκ : κ = 1 ∨ κ = -1)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ smoothingCores κ) (h : |q 0| + |q 1| < 9 / 8) :
    1 / 8 ≤ |q 0| * |q 1| := by
  have hsq : acrossCoord κ (q 0) (q 1) ^ 2 = alongCoord κ (q 0) (q 1) ^ 2 +
      Real.smoothTransition (2 - alongCoord κ (q 0) (q 1) ^ 2) := by
    rw [← sq_abs, hq.2, smoothAbs, Real.sq_sqrt (add_nonneg (mul_self_nonneg _)
      (Real.smoothTransition.nonneg _)), sq]
  have hle : alongCoord κ (q 0) (q 1) ^ 2 ≤ (|q 0| + |q 1|) ^ 2 := by
    have h1 : |κ| = 1 := by rcases hκ with rfl | rfl <;> simp
    refine sq_le_sq.2 (le_trans ((abs_add_le _ _).trans_eq ?_) (le_abs_self _))
    rw [abs_mul, h1, one_mul, add_comm]
  have hT := half_le_smoothTransition (x := 2 - alongCoord κ (q 0) (q 1) ^ 2)
    (by nlinarith [abs_nonneg (q 0), abs_nonneg (q 1)])
  rw [← abs_mul]
  rcases hκ with rfl | rfl <;> simp only [acrossCoord, alongCoord] at hsq hT
  · nlinarith [neg_abs_le (q 0 * q 1)]
  · nlinarith [le_abs_self (q 0 * q 1)]

/-- Near the smoothings the core has height zero. -/
theorem coreHeight_of_mem_smoothingCores {κ : ℝ} (hκ : κ = 1 ∨ κ = -1)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ smoothingCores κ) (Z : ℝ) :
    coreHeight (q 0) (q 1) Z = 0 := by
  have key := one_eighth_le_of_mem_smoothingCores hκ hq
  have h0 : middle (q 0) * hill (q 1) = 0 := by
    rcases le_or_gt (1 / 8) |q 0| with h | h
    · rw [middle_of_le h, zero_mul]
    · rw [hill_of_one_le, mul_zero]
      by_contra! h'
      nlinarith [key (by linarith), abs_nonneg (q 1)]
  have h1 : middle (q 1) * hill (q 0) = 0 := by
    rcases le_or_gt (1 / 8) |q 1| with h | h
    · rw [middle_of_le h, zero_mul]
    · rw [hill_of_one_le, mul_zero]
      by_contra! h'
      nlinarith [key (by linarith), abs_nonneg (q 0)]
  have h2 : middle (q 0) * middle (q 1) = 0 := by
    rcases le_or_gt (1 / 8) |q 1| with h | h
    · rw [middle_of_le h, mul_zero]
    · rw [(mul_eq_zero.1 h0).resolve_right (by linarith [half_le_hill h]), zero_mul]
  rw [coreHeight, h0, h1, h2]
  ring

/-- A ribbon over a smoothing goes to a thin band along the plane of the smoothings. -/
theorem thinCube_smoothing {κ : ℝ} (hκ : κ = 1 ∨ κ = -1) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ smoothingCores κ) (s : ℝ) :
    thinCube ε !₂[q 0, q 1, s / 4] =
      !₂[q 0 / 4, q 1 / 4, cubePlane (1 / 4) (q 0 / 4, q 1 / 4) + ε * s / 128] := by
  have e (x : ℝ) : x / 4 / (1 / 4) = x := by ring
  ext i
  fin_cases i
  · simp [thinCube]
  · simp [thinCube]
  · simp only [thinCube, cubePlane, e, coreHeight_of_mem_smoothingCores hκ hq, Fin.reduceFinMk,
      Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-! ### The pictures -/

/-- The vertical ribbon of half width `w` over a subset of space. -/
def ribbonOver (w : ℝ) (M : Set (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∃ q ∈ M, ∃ s, |s| ≤ w ∧ p = q + s • Canon.Skein.vertical}

/-- The points of a vertical ribbon in coordinates. -/
theorem add_smul_vertical (q : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    q + s • Canon.Skein.vertical = !₂[q 0, q 1, q 2 + s] := by
  ext i
  fin_cases i <;> simp [Canon.Skein.vertical]

/-- The half width of the thin ribbons. -/
theorem abs_thin_le_iff (hε : 0 < ε) {s : ℝ} : |ε * s / 128| ≤ ε / 128 ↔ |s| ≤ 1 := by
  rw [abs_div, abs_mul, abs_of_pos hε, abs_of_pos (show (0 : ℝ) < 128 by norm_num),
    div_le_div_iff_of_pos_right (by norm_num), mul_le_iff_le_one_right hε]

/-- The half width of the standard ribbons. -/
theorem abs_quarter_le_iff {s : ℝ} : |s| ≤ 1 / 4 ↔ |4 * s| ≤ 1 := by
  rw [abs_mul, abs_of_pos (show (0 : ℝ) < 4 by norm_num), le_div_iff₀' (by norm_num)]

/-- The crossing of ribbons goes to thin vertical ribbons over the model of the crossing. -/
theorem thinCube_image_ribbonCrossing (hε : 0 < ε) :
    thinCube ε '' ribbonCrossing = ribbonOver (ε / 128) crossingModel := by
  ext v
  constructor
  · rintro ⟨p, ⟨h, hs⟩ | ⟨h, hs⟩, rfl⟩
    · change |p 2 - hill (p 0)| ≤ 1 / 4 at hs
      have e : p = overRibbon (p 0, 4 * (p 2 - hill (p 0))) := by
        ext i
        fin_cases i <;> simp [overRibbon, h]
      rw [e, thinCube_overRibbon _ _ (abs_quarter_le_iff.1 hs)]
      refine ⟨!₂[p 0 / 4, 0, bend ((p 0 / 4) ^ 2)], .inl ⟨by simp, by simp⟩, _,
        (abs_thin_le_iff hε).2 (abs_quarter_le_iff.1 hs), ?_⟩
      simp [add_smul_vertical]
    · change |p 2 + hill (p 1)| ≤ 1 / 4 at hs
      have e : p = underRibbon (p 1, 4 * (p 2 + hill (p 1))) := by
        ext i
        fin_cases i <;> simp [underRibbon, h]
      rw [e, thinCube_underRibbon _ _ (abs_quarter_le_iff.1 hs)]
      refine ⟨!₂[0, p 1 / 4, 0], .inr ⟨by simp, by simp⟩, _,
        (abs_thin_le_iff hε).2 (abs_quarter_le_iff.1 hs), ?_⟩
      simp [add_smul_vertical]
  · rintro ⟨q, hq, s, hs, rfl⟩
    have e : s = ε * (128 * s / ε) / 128 := by field_simp
    rw [e, abs_thin_le_iff hε] at hs
    rw [add_smul_vertical]
    rcases hq with ⟨h, hz⟩ | ⟨h, hz⟩
    · refine ⟨overRibbon (4 * q 0, 128 * s / ε), .inl ⟨by simp [overRibbon], ?_⟩, ?_⟩
      · rw [abs_quarter_le_iff]
        simpa [overRibbon, hill, mul_div_cancel₀] using hs
      · rw [thinCube_overRibbon _ _ hs, ← e]
        simp [h, hz]
    · refine ⟨underRibbon (4 * q 1, 128 * s / ε), .inr ⟨by simp [underRibbon], ?_⟩, ?_⟩
      · rw [abs_quarter_le_iff]
        simpa [underRibbon, hill, mul_div_cancel₀] using hs
      · rw [thinCube_underRibbon _ _ hs, ← e]
        simp [h, hz]

/-- The ribbons over a smoothing go to thin vertical ribbons over its image. -/
theorem thinCube_image_smoothing {κ : ℝ} (hκ : κ = 1 ∨ κ = -1) (hε : 0 < ε) :
    thinCube ε '' {p | |p 2| ≤ 1 / 4 ∧ |acrossCoord κ (p 0) (p 1)| =
      smoothAbs (alongCoord κ (p 0) (p 1))} =
    ribbonOver (ε / 128) (profileModel κ (cubeExcess (1 / 4)) (cubePlane (1 / 4))) := by
  have key (q : EuclideanSpace ℝ (Fin 3)) (hq : q ∈ smoothingCores κ) (s : ℝ) :
      thinCube ε !₂[q 0, q 1, s / 4] =
        cubeMap (1 / 4) q + (ε * s / 128) • Canon.Skein.vertical := by
    have hq0 : q = !₂[q 0, q 1, 0] := space_ext (by simp) (by simp) (by simp [hq.1])
    conv_rhs => rw [hq0, cubeMap_plane]
    rw [thinCube_smoothing hκ hq, add_smul_vertical]
    ext i
    fin_cases i <;> simp [cubePlane, div_eq_inv_mul]
  rw [← cubeMap_image_smoothingCores (by norm_num)]
  ext v
  constructor
  · rintro ⟨p, ⟨hs, h⟩, rfl⟩
    have hq : !₂[p 0, p 1, 0] ∈ smoothingCores κ := ⟨by simp, by simpa using h⟩
    have e : p = !₂[p 0, p 1, 4 * p 2 / 4] := space_ext (by simp) (by simp) (by simp)
    refine ⟨_, mem_image_of_mem _ hq, _, (abs_thin_le_iff hε).2 (abs_quarter_le_iff.1 hs), ?_⟩
    rw [← key _ hq]
    exact congrArg (thinCube ε) e
  · rintro ⟨_, ⟨q, hq, rfl⟩, s, hs, rfl⟩
    have e : s = ε * (128 * s / ε) / 128 := by field_simp
    rw [e, abs_thin_le_iff hε] at hs
    refine ⟨!₂[q 0, q 1, 128 * s / ε / 4], ⟨?_, by simpa using hq.2⟩, ?_⟩
    · rw [abs_quarter_le_iff]
      simpa [mul_div_cancel₀] using hs
    · rw [key q hq, ← e]

/-- The `A`-smoothing goes to thin vertical ribbons over its image. -/
theorem thinCube_image_ribbonASmoothing (hε : 0 < ε) : thinCube ε '' ribbonASmoothing =
    ribbonOver (ε / 128) (profileModel 1 (cubeExcess (1 / 4)) (cubePlane (1 / 4))) := by
  rw [← thinCube_image_smoothing (.inl rfl) hε]
  simp only [acrossCoord, alongCoord, one_mul, add_comm]

/-- The `B`-smoothing goes to thin vertical ribbons over its image. -/
theorem thinCube_image_ribbonBSmoothing (hε : 0 < ε) : thinCube ε '' ribbonBSmoothing =
    ribbonOver (ε / 128) (profileModel (-1) (cubeExcess (1 / 4)) (cubePlane (1 / 4))) := by
  rw [← thinCube_image_smoothing (.inr rfl) hε]
  refine congrArg _ (ext fun p => ?_)
  simp [acrossCoord, alongCoord, ← sub_eq_add_neg, add_comm (p 0)]

/-! ### The ball -/

/-- The core has height at most two. -/
theorem abs_coreHeight_le (X Y Z : ℝ) : |coreHeight X Y Z| ≤ 2 := by
  have h1 := mul_le_one₀ (middle_le_one Y) (hill_nonneg X) (hill_le_one X)
  have h2 := mul_le_one₀ (middle_le_one X) (hill_nonneg Y) (hill_le_one Y)
  have h3 := mul_le_one₀ (middle_le_one X) (middle_nonneg Y) (middle_le_one Y)
  have h1' := mul_nonneg (middle_nonneg Y) (hill_nonneg X)
  have h2' := mul_nonneg (middle_nonneg X) (hill_nonneg Y)
  have h3' := mul_nonneg (middle_nonneg X) (middle_nonneg Y)
  have h4 := gate_nonneg Z
  have h5 := gate_le_one Z
  rw [coreHeight, abs_le]
  constructor <;> nlinarith

/-- The standard ball goes into a cube inside the column. -/
theorem abs_thinCube_le (hε : 0 < ε) (hε' : ε ≤ 1) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ standardBall) (i : Fin 3) : |thinCube ε p i| ≤ 3 / 4 := by
  have h (i : Fin 3) := abs_le.1 (hp i)
  have h1 := abs_le.1 (abs_coreHeight_le (p 0) (p 1) (p 2))
  have h2 := abs_le.1 (abs_cubeShift_le (1 / 4) (p 0) (p 1))
  rw [abs_le]
  fin_cases i
  · simp [thinCube]
    constructor <;> linarith [(h 0).1, (h 0).2]
  · simp [thinCube]
    constructor <;> linarith [(h 1).1, (h 1).2]
  · simp [thinCube]
    constructor <;> nlinarith [(h 2).1, (h 2).2]

/-- The height increases in the vertical direction. -/
theorem exists_hasDerivAt_height (hε : 0 < ε) (hε' : ε ≤ 1) (X Y Z : ℝ) :
    ∃ d, 0 < d ∧ HasDerivAt (fun z => (ε * z + (1 - ε) * coreHeight X Y z -
      cubeShift (1 / 4) X Y) / 32) d Z := by
  have hst := Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
  have hg : HasDerivAt gate (deriv Real.smoothTransition (2 * Z + 1 / 2) * (2 * 1)) Z :=
    ((hst.differentiable (by simp)) _).hasDerivAt.comp Z
      (((hasDerivAt_id Z).const_mul 2).add_const (1 / 2))
  have hD : 0 ≤ deriv Real.smoothTransition (2 * Z + 1 / 2) :=
    Real.smoothTransition.monotone.deriv_nonneg
  refine ⟨_, ?_, ((((hasDerivAt_id Z).const_mul ε).add (((((hg.const_mul 2).sub_const 1).const_mul
    (middle X * middle Y)).const_add _).const_mul (1 - ε))).sub_const _).div_const 32⟩
  have := mul_nonneg (mul_nonneg (middle_nonneg X) (middle_nonneg Y)) hD
  have := mul_nonneg (sub_nonneg.2 hε') this
  nlinarith

/-- The thin cube is injective. -/
theorem injective_thinCube (hε : 0 < ε) (hε' : ε ≤ 1) : Injective (thinCube ε) := by
  intro p q h
  have h0 : p 0 = q 0 := by simpa [thinCube] using congrArg (fun v => v 0) h
  have h1 : p 1 = q 1 := by simpa [thinCube] using congrArg (fun v => v 1) h
  have hm : StrictMono fun z => (ε * z + (1 - ε) * coreHeight (q 0) (q 1) z -
      cubeShift (1 / 4) (q 0) (q 1)) / 32 := strictMono_of_deriv_pos fun Z => by
    obtain ⟨d, hd, h⟩ := exists_hasDerivAt_height hε hε' (q 0) (q 1) Z
    rwa [h.deriv]
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp only [thinCube, h0, h1] at h2
  ext i
  fin_cases i
  exacts [h0, h1, hm.injective h2]

/-- The thin cube is smooth. -/
theorem contDiff_thinCube (ε : ℝ) : ContDiff ℝ ∞ (thinCube ε) := by
  have h (i : Fin 3) : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hm : ContDiff ℝ ∞ middle := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hg : ContDiff ℝ ∞ gate := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hh : ContDiff ℝ ∞ hill := contDiff_hill
  have hs := (contDiff_cubeShift (1 / 4)).comp ((h 0).prodMk (h 1))
  refine (PiLp.contDiff_toLp (p := 2)).comp (contDiff_pi.2 fun i => ?_)
  fin_cases i
  · exact (h 0).div_const 4
  · exact (h 1).div_const 4
  · exact (((contDiff_const.mul (h 2)).add (contDiff_const.mul
      ((((hm.comp (h 1)).mul (hh.comp (h 0))).sub ((hm.comp (h 0)).mul (hh.comp (h 1)))).add
        (((hm.comp (h 0)).mul (hm.comp (h 1))).mul ((contDiff_const.mul (hg.comp (h 2))).sub
          contDiff_const))))).sub hs).div_const 32

/-- The Jacobian determinant of the thin cube is positive. -/
theorem det_fderiv_thinCube_pos (hε : 0 < ε) (hε' : ε ≤ 1) (p : EuclideanSpace ℝ (Fin 3)) :
    0 < LinearMap.det (fderiv ℝ (thinCube ε) p).toLinearMap := by
  have hd := ((contDiff_thinCube ε).differentiable (by simp) p).hasFDerivAt
  have hrow (i : Fin 3) (hi : i ≠ 2) (v) : fderiv ℝ (thinCube ε) p v i = v i / 4 := by
    have h1 := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp p hd
    have h2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => thinCube ε q i)
        ((4 : ℝ)⁻¹ • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) p := by
      have e : (fun q : EuclideanSpace ℝ (Fin 3) => thinCube ε q i) = fun q => (4 : ℝ)⁻¹ * q i := by
        funext q
        fin_cases i <;> simp [thinCube, div_eq_inv_mul] at hi ⊢
      rw [e]
      exact ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt).const_mul _
    exact (DFunLike.congr_fun (h1.unique h2) v).trans (div_eq_inv_mul _ _).symm
  obtain ⟨d, hd0, h⟩ := exists_hasDerivAt_height hε hε' (p 0) (p 1) (p 2)
  have hv : fderiv ℝ (thinCube ε) p (EuclideanSpace.single 2 1) 2 = d := by
    have h1 := (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp
      p hd
    have h2 : HasDerivAt (fun r : ℝ => p + r • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
        (EuclideanSpace.single 2 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).const_add p
    refine (h1.comp_hasDerivAt_of_eq 0 h2 (by simp)).unique ?_
    have h3 := HasDerivAt.comp_const_add (p 2) 0 (by simpa using h)
    refine h3.congr_of_eventuallyEq (.of_forall fun r => ?_)
    simp [thinCube]
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, hrow, hv]
  positivity

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- **The ball of a thin crossing.** The thin cube, placed in the column over a plane chart of an
oriented surface, is an oriented coordinate ball of the thickened surface. -/
theorem isOrientedBall_thinCube (o : ManifoldOrientation (𝓡∂ 2) F)
    {ψ : EuclideanSpace ℝ (Fin 2) → F} (hψ : IsPositivePlaneChart o ψ) {c r : ℝ} (hr : 0 < r)
    (hε : 0 < ε) (hε' : ε ≤ 1) :
    IsOrientedBall (thickenedOrientation (Manifold.Orientation.ofOther o))
      (column (ψ ∘ Canon.Skein.planePoint) c r ∘ thinCube ε) := by
  have ho : (Manifold.Orientation.euclidean 2).Preserves (Manifold.Orientation.ofOther o) ψ := by
    refine (Manifold.Orientation.preserves_toOther_iff _ _ _).1 ?_
    rw [Manifold.Orientation.toOther_euclidean]
    exact StatedClosed.IsPositivePlaneChart.isOrientationPreserving hψ
  have hh : ContDiff ℝ ∞ fun t : ℝ => c + r * t := by fun_prop
  have h1 : IsOrientedBall (thickenedOrientation (Manifold.Orientation.ofOther o))
      (column (ψ ∘ Canon.Skein.planePoint) c r) :=
    TangleStack.isOrientedBall_push (isOrientedBall_surfaceChart hψ.2.1 ho hψ.1.injective.injOn) hh
      fun t => by simpa using hr
  have hs := contDiff_thinCube ε
  have hso : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3)
      (thinCube ε) := fun p => by
    refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
    have : differential (𝓡 3) (𝓡 3) (thinCube ε) p = fderiv ℝ (thinCube ε) p := mfderiv_eq_fderiv
    rw [this]
    exact det_fderiv_thinCube_pos hε hε' p
  have hmem : MapsTo (thinCube ε) standardBall standardBall := fun p hp i =>
    (abs_thinCube_le hε hε' hp i).trans (by norm_num)
  refine ⟨h1.1.comp hs.contMDiff, (Manifold.Orientation.preserves_toOther_iff _ _ _).1 ?_,
    h1.2.2.comp (injective_thinCube hε hε').injOn hmem⟩
  rw [Manifold.Orientation.toOther_euclidean]
  exact (OtherBridge.isOrientationPreserving_of_isOrientedBall h1).comp hso
    (h1.1.mdifferentiable (by simp)) (hs.contMDiff.mdifferentiable (by simp))

end Published2.Links.StatedTangle
