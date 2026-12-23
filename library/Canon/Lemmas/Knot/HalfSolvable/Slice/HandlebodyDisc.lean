/-
The meridian discs of the solid bounded by the standard surface, with their product bands.
-/
import Canon.Lemmas.Manifold3.SmoothHandlebody
import Canon.Lemmas.Surface.PairedCurves.Standard
import Canon.Lemmas.Surface.StandardCut

/-!
# Meridian discs of the standard solid

The plane `x = cₖ + w`, for `|w| < r / 2`, cuts the part `y > 0` of the solid handlebody bounded
by the standard surface of genus `g` in a disc over the chord between the hole `k` and the unit
circle.  These discs form an open band of the solid, a product of the closed unit disc with an
interval, and their boundary circles a band of meridians of the surface, on the part `x ≤ level`.

## Main definitions

* `Surface.StandardSolid.discPoint k w u`: the point of the disc at abscissa `cₖ + w` with disc
  coordinate `u`; `meridianPoint k t w` is the one at `u = exp (i t)`.
* `Surface.StandardSolid.discBand`: the homeomorphism of the product with the band.

## Main results

* `Surface.StandardSolid.discPoint_mem`, `discPoint_mem_standard_iff`.
* `Surface.StandardSolid.injective_fderiv_meridianPoint`: the meridians form an immersed band.
-/

open Set Metric Real
open scoped ContDiff

noncomputable section

namespace Surface.StandardSolid

variable {g : ℕ}

/-- Half the radius of a hole: the half width of a band of meridian discs. -/
def bandWidth (g : ℕ) : ℝ := holeRadius g / 2

/-- The band has positive width. -/
theorem bandWidth_pos (k : Fin g) : 0 < bandWidth g := half_pos (holeRadius_pos k)

/-- The radius of a hole is at most one third. -/
theorem holeRadius_le_third (k : Fin g) : holeRadius g ≤ 1 / 3 := by
  have hg : (1 : ℝ) ≤ g := Nat.one_le_cast.2 (Fin.pos k)
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- A centre of a hole is at least three radii inside the unit interval. -/
theorem abs_holeCentre_le (k : Fin g) : |holeCentre g k| ≤ 1 - 3 * holeRadius g := by
  have hg : (0 : ℝ) < g := Nat.cast_pos.2 (Fin.pos k)
  have hk : ((k : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast k.isLt
  have h0 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
  have e : 3 * holeRadius g = 1 / g := by unfold holeRadius; field_simp
  have h1 : 1 / (g : ℝ) ≤ (2 * ((k : ℕ) : ℝ) + 1) / g :=
    div_le_div_of_nonneg_right (by linarith) hg.le
  have h2 : (2 * ((k : ℕ) : ℝ) + 1) / g ≤ 2 - 1 / g := by
    rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hg]
    linarith
  rw [e, abs_le]
  constructor <;> unfold holeCentre <;> linarith

/-- Near a centre of a hole the other centres are more than two radii away. -/
theorem two_radius_lt_abs_sub {j k : Fin g} (hjk : j ≠ k) {x : ℝ}
    (hx : |x - holeCentre g k| ≤ holeRadius g) : 2 * holeRadius g < |x - holeCentre g j| := by
  have h := StandardModel.three_radius_lt_abs_centre_sub hjk.symm
  have h' : 3 * holeRadius g < |holeCentre g k - holeCentre g j| := h
  have := abs_sub_le (holeCentre g k) x (holeCentre g j)
  rw [abs_sub_comm (holeCentre g k) x] at this
  linarith

/-- The upper end of the chord of the unit disc at the abscissa `cₖ + w`. -/
def chordTop (k : Fin g) (w : ℝ) : ℝ := √(1 - (holeCentre g k + w) ^ 2)

/-- The lower end of that chord, on the boundary circle of the hole. -/
def chordBottom (g : ℕ) (w : ℝ) : ℝ := √(holeRadius g ^ 2 - w ^ 2)

/-- The middle of the chord. -/
def chordMid (k : Fin g) (w : ℝ) : ℝ := (chordTop k w + chordBottom g w) / 2

/-- Half the length of the chord. -/
def chordHalf (k : Fin g) (w : ℝ) : ℝ := (chordTop k w - chordBottom g w) / 2

/-- The ordinate of a disc at the parameter `a ∈ [-1, 1]` of the chord. -/
def discY (k : Fin g) (w a : ℝ) : ℝ := chordMid k w + chordHalf k w * a

/-- The positive factor of the profile on the chord. -/
def discFactor (k : Fin g) (w a : ℝ) : ℝ :=
  (chordTop k w + discY k w a) * (discY k w a + chordBottom g w) *
    ∏ j ∈ Finset.univ.erase k,
      ((holeCentre g k + w - holeCentre g j) ^ 2 + discY k w a ^ 2 - holeRadius g ^ 2)

/-- The point of the meridian disc at the abscissa `cₖ + w` with coordinate `u`. -/
def discPoint (k : Fin g) (w : ℝ) (u : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[holeCentre g k + w, discY k w u.re, chordHalf k w * u.im * √(discFactor k w u.re)]

/-- The point of the meridian at the abscissa `cₖ + w` at the angle `t`. -/
def meridianPoint (k : Fin g) (t w : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  discPoint k w (Circle.exp t)

/-- The first coordinate of a point of a disc. -/
theorem discPoint_zero (k : Fin g) (w : ℝ) (u : ℂ) :
    discPoint k w u 0 = holeCentre g k + w := rfl

/-- The second coordinate of a point of a disc. -/
theorem discPoint_one (k : Fin g) (w : ℝ) (u : ℂ) : discPoint k w u 1 = discY k w u.re := rfl

/-- The third coordinate of a point of a disc. -/
theorem discPoint_two (k : Fin g) (w : ℝ) (u : ℂ) :
    discPoint k w u 2 = chordHalf k w * u.im * √(discFactor k w u.re) := rfl

/-- Across a band the chord reaches beyond the circle of radius `r` about its hole, below the
unit circle. -/
theorem chord_radicand (k : Fin g) {w : ℝ} (hw : |w| ≤ bandWidth g) :
    holeRadius g ^ 2 < 1 - (holeCentre g k + w) ^ 2 ∧ 0 < holeRadius g ^ 2 - w ^ 2 := by
  have hr := holeRadius_pos k
  have h3 := holeRadius_le_third k
  unfold bandWidth at hw
  have hc : |holeCentre g k + w| ≤ 1 - 5 / 2 * holeRadius g :=
    (abs_add_le _ _).trans (by linarith [abs_holeCentre_le k])
  have h1 := pow_le_pow_left₀ (abs_nonneg _) hc 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hw 2
  rw [sq_abs] at h1 h2
  constructor <;> nlinarith

/-- The ends of the chord. -/
theorem chord_ends (k : Fin g) {w : ℝ} (hw : |w| ≤ bandWidth g) :
    0 < chordBottom g w ∧ chordBottom g w ≤ holeRadius g ∧ holeRadius g < chordTop k w ∧
      0 < chordHalf k w := by
  obtain ⟨h1, h2⟩ := chord_radicand k hw
  have hr := holeRadius_pos k
  have hb : chordBottom g w ≤ holeRadius g :=
    (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg w])).trans (Real.sqrt_sq hr.le).le
  have ht : holeRadius g < chordTop k w := (Real.lt_sqrt hr.le).2 h1
  exact ⟨Real.sqrt_pos.2 h2, hb, ht, by unfold chordHalf; linarith⟩

/-- The ordinates of a disc stay above its lower end. -/
theorem chordBottom_le_discY (k : Fin g) {w a : ℝ} (hw : |w| ≤ bandWidth g) (ha : -1 ≤ a) :
    chordBottom g w ≤ discY k w a := by
  have h := (chord_ends k hw).2.2.2
  have : chordBottom g w = discY k w (-1) := by unfold discY chordMid chordHalf; ring
  rw [this]
  unfold discY
  nlinarith

/-- The factor is positive. -/
theorem discFactor_pos (k : Fin g) {w a : ℝ} (hw : |w| ≤ bandWidth g) (ha : -1 ≤ a) :
    0 < discFactor k w a := by
  obtain ⟨hb, -, ht, -⟩ := chord_ends k hw
  have hy := chordBottom_le_discY k hw ha
  have hr := holeRadius_pos k
  refine mul_pos (mul_pos (by linarith) (by linarith)) (Finset.prod_pos fun j hj => ?_)
  have h := two_radius_lt_abs_sub (Finset.ne_of_mem_erase hj)
    (x := holeCentre g k + w) (by rw [add_sub_cancel_left]; unfold bandWidth at hw; linarith)
  have h2 := pow_le_pow_left₀ (by linarith) h.le 2
  rw [sq_abs] at h2
  nlinarith [sq_nonneg (discY k w a)]

/-- The profile along a chord. -/
theorem profile_chord (k : Fin g) {w : ℝ} (hw : |w| ≤ bandWidth g) (a : ℝ) :
    StandardModel.profile g (holeCentre g k + w) (discY k w a) =
      chordHalf k w ^ 2 * (1 - a ^ 2) * discFactor k w a := by
  obtain ⟨h1, h2⟩ := chord_radicand k hw
  have hT : chordTop k w ^ 2 = 1 - (holeCentre g k + w) ^ 2 :=
    Real.sq_sqrt (by nlinarith [sq_nonneg (holeRadius g)])
  have hB : chordBottom g w ^ 2 = holeRadius g ^ 2 - w ^ 2 := Real.sq_sqrt h2.le
  show (1 - (holeCentre g k + w) ^ 2 - discY k w a ^ 2) * ∏ j : Fin g,
      ((holeCentre g k + w - holeCentre g j) ^ 2 + discY k w a ^ 2 - holeRadius g ^ 2) = _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), discFactor, ← hT]
  set P := ∏ j ∈ Finset.univ.erase k,
    ((holeCentre g k + w - holeCentre g j) ^ 2 + discY k w a ^ 2 - holeRadius g ^ 2)
  have key : (chordTop k w - discY k w a) * (discY k w a - chordBottom g w) =
      chordHalf k w ^ 2 * (1 - a ^ 2) := by
    unfold discY chordMid chordHalf; ring
  rw [← key]
  linear_combination (chordTop k w ^ 2 - discY k w a ^ 2) * P * hB

/-- The defect of a point of a disc. -/
theorem defect_discPoint (k : Fin g) {w : ℝ} (hw : |w| ≤ bandWidth g) {u : ℂ}
    (hu : -1 ≤ u.re) :
    StandardModel.defect g (discPoint k w u) =
      chordHalf k w ^ 2 * discFactor k w u.re * (Complex.normSq u - 1) := by
  show discPoint k w u 2 ^ 2 - StandardModel.profile g (discPoint k w u 0) (discPoint k w u 1) = _
  rw [discPoint_zero, discPoint_one, discPoint_two, profile_chord k hw, mul_pow,
    Real.sq_sqrt (discFactor_pos k hw hu).le, Complex.normSq_apply]
  ring

/-- The discs lie in the solid. -/
theorem discPoint_mem (k : Fin g) {w : ℝ} (hw : |w| ≤ bandWidth g) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    discPoint k w u ∈ Manifold3.smoothHandlebody g := by
  have hre : -1 ≤ u.re := (abs_le.1 ((Complex.abs_re_le_norm u).trans hu)).1
  rw [Manifold3.smoothHandlebody_eq]
  show StandardModel.defect g _ ≤ 0
  rw [defect_discPoint k hw hre]
  refine mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (sq_nonneg _) (discFactor_pos k hw hre).le) ?_
  rw [Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg u]

/-- A disc meets the standard surface exactly in its boundary circle. -/
theorem discPoint_mem_standard_iff (k : Fin g) {w : ℝ} (hw : |w| ≤ bandWidth g) {u : ℂ}
    (hu : ‖u‖ ≤ 1) : discPoint k w u ∈ standard g ↔ ‖u‖ = 1 := by
  have hre : -1 ≤ u.re := (abs_le.1 ((Complex.abs_re_le_norm u).trans hu)).1
  rw [show standard g = {q | StandardModel.defect g q = 0} from StandardModel.carrier_eq_zeroSet g]
  show StandardModel.defect g _ = 0 ↔ _
  rw [defect_discPoint k hw hre, mul_eq_zero, or_iff_right
    (mul_pos (pow_pos (chord_ends k hw).2.2.2 2) (discFactor_pos k hw hre)).ne',
    sub_eq_zero, Complex.normSq_eq_norm_sq, pow_eq_one_iff_of_nonneg (norm_nonneg u) two_ne_zero]

/-- The discs lie to the left of the cut of the surface. -/
theorem discPoint_zero_lt_level (k : Fin g) {w : ℝ} (hw : |w| ≤ bandWidth g) (u : ℂ) :
    discPoint k w u 0 < StandardCut.level g := by
  rw [discPoint_zero]
  have h : holeCentre g k + holeRadius g < StandardCut.level g :=
    StandardCut.centre_add_radius_lt_level k
  unfold bandWidth at hw
  linarith [(abs_le.1 hw).2, holeRadius_pos k]

/-- The meridians lie on the cut surface. -/
theorem meridianPoint_mem (k : Fin g) (t : ℝ) {w : ℝ} (hw : |w| ≤ bandWidth g) :
    meridianPoint k t w ∈ StandardCut.carrier g :=
  ⟨(discPoint_mem_standard_iff k hw (Circle.norm_coe _).le).2 (Circle.norm_coe _),
    (discPoint_zero_lt_level k hw _).le⟩

/-- The middle meridian is the oval through the centre of the hole. -/
theorem discPoint_eq_ovalPoint (k : Fin g) (z : Circle) :
    discPoint k 0 (z : ℂ) = ovalPoint k z := by
  have hT : chordTop k 0 = ovalTop k := by simp [chordTop, ovalTop]
  have hB : chordBottom g 0 = holeRadius g := by
    simp [chordBottom, Real.sqrt_sq (holeRadius_pos k).le]
  have hY : ∀ a, discY k 0 a = ovalY k a := fun a => by
    simp [discY, chordMid, chordHalf, ovalY, hT, hB]
  unfold discPoint ovalPoint
  simp [discFactor, ovalFactor, chordHalf, hY, hT, hB]

/-- The band of the discs in the solid. -/
def bandSet (k : Fin g) : Set (Manifold3.smoothHandlebody g) :=
  {x | |(x : EuclideanSpace ℝ (Fin 3)) 0 - holeCentre g k| < bandWidth g ∧
    0 < (x : EuclideanSpace ℝ (Fin 3)) 1}

/-- The band is open in the solid. -/
theorem isOpen_bandSet (k : Fin g) : IsOpen (bandSet k) :=
  IsOpen.inter
    (isOpen_lt (f := fun x : Manifold3.smoothHandlebody g =>
      |(x : EuclideanSpace ℝ (Fin 3)) 0 - holeCentre g k|) (by fun_prop) continuous_const)
    (isOpen_lt (g := fun x : Manifold3.smoothHandlebody g => (x : EuclideanSpace ℝ (Fin 3)) 1)
      continuous_const (by fun_prop))

/-- The coordinates of a point of the band. -/
def discCoord (k : Fin g) (q : EuclideanSpace ℝ (Fin 3)) : ℂ × ℝ :=
  (⟨(q 1 - chordMid k (q 0 - holeCentre g k)) / chordHalf k (q 0 - holeCentre g k),
    q 2 / (chordHalf k (q 0 - holeCentre g k) * √(discFactor k (q 0 - holeCentre g k)
      ((q 1 - chordMid k (q 0 - holeCentre g k)) / chordHalf k (q 0 - holeCentre g k))))⟩,
    q 0 - holeCentre g k)

/-- The coordinates of a point of a disc. -/
theorem discCoord_discPoint (k : Fin g) {w : ℝ} (hw : |w| ≤ bandWidth g) {u : ℂ}
    (hu : ‖u‖ ≤ 1) : discCoord k (discPoint k w u) = (u, w) := by
  have hre : -1 ≤ u.re := (abs_le.1 ((Complex.abs_re_le_norm u).trans hu)).1
  have hh := (chord_ends k hw).2.2.2
  have hF := Real.sqrt_pos.2 (discFactor_pos k hw hre)
  have ea : (discY k w u.re - chordMid k w) / chordHalf k w = u.re := by
    unfold discY; field_simp; ring
  unfold discCoord
  rw [discPoint_zero, discPoint_one, discPoint_two, add_sub_cancel_left, ea]
  refine Prod.ext (Complex.ext rfl ?_) rfl
  show _ / _ = u.im
  field_simp

/-- A point of the band lies over its chord, so it is the point of a disc. -/
theorem discCoord_spec (k : Fin g) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ Manifold3.smoothHandlebody g) (h0 : |q 0 - holeCentre g k| ≤ bandWidth g)
    (h1 : 0 ≤ q 1) :
    -1 ≤ (discCoord k q).1.re ∧ ‖(discCoord k q).1‖ ≤ 1 ∧
      discPoint k (discCoord k q).2 (discCoord k q).1 = q := by
  set w := q 0 - holeCentre g k with hw'
  set a := (q 1 - chordMid k w) / chordHalf k w with ha'
  set b := q 2 / (chordHalf k w * √(discFactor k w a))
  obtain ⟨hb0, -, -, hh⟩ := chord_ends k h0
  have hx : holeCentre g k + w = q 0 := by rw [hw']; ring
  have hq' : q 2 ^ 2 ≤ StandardModel.profile g (q 0) (q 1) := hq
  obtain ⟨hu, hholes⟩ := StandardModel.profile_nonneg_iff.1 ((sq_nonneg _).trans hq')
  have hlow : chordBottom g w ≤ q 1 :=
    Real.sqrt_le_iff.2 ⟨h1, by
      have := hholes k
      unfold StandardModel.hole at this
      show holeRadius g ^ 2 - w ^ 2 ≤ q 1 ^ 2
      unfold holeCentre at hw'
      unfold holeRadius
      rw [hw']
      linarith⟩
  have hy : discY k w a = q 1 := by
    rw [ha']; unfold discY; field_simp; ring
  have ha : -1 ≤ a := by
    have e : chordBottom g w = discY k w (-1) := by unfold discY chordMid chordHalf; ring
    rw [e, ← hy] at hlow
    unfold discY at hlow
    exact le_of_mul_le_mul_left (by linarith) hh
  have hF := discFactor_pos k h0 ha
  have hsF := Real.sqrt_pos.2 hF
  have hp : discPoint k w ⟨a, b⟩ = q := by
    ext i
    fin_cases i
    · exact hx
    · exact hy
    · show chordHalf k w * b * √(discFactor k w a) = q 2
      simp only [b]
      field_simp
  have hd : chordHalf k w ^ 2 * discFactor k w a * (Complex.normSq ⟨a, b⟩ - 1) ≤ 0 := by
    rw [← defect_discPoint k h0 (u := ⟨a, b⟩) ha, hp]
    exact sub_nonpos.2 hq'
  have hn : ‖(⟨a, b⟩ : ℂ)‖ ^ 2 ≤ 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    by_contra hcon
    push Not at hcon
    exact absurd (mul_pos (mul_pos (pow_pos hh 2) hF) (sub_pos.2 hcon)) hd.not_gt
  exact ⟨ha, (sq_le_one_iff₀ (norm_nonneg _)).1 hn, hp⟩

/-- The parameters of the band. -/
abbrev DiscParam (g : ℕ) := closedBall (0 : ℂ) 1 × Ioo (-bandWidth g) (bandWidth g)

/-- A parameter of the band gives a width of the band. -/
theorem abs_le_bandWidth (p : DiscParam g) : |(p.2 : ℝ)| ≤ bandWidth g :=
  (abs_lt.2 p.2.2).le

/-- The disc coordinate of a parameter has norm at most one. -/
theorem norm_le_one (p : DiscParam g) : ‖(p.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 p.1.2

/-- The points of the discs depend continuously on both coordinates. -/
theorem continuous_discPoint (k : Fin g) :
    Continuous fun p : ℂ × ℝ => discPoint k p.2 p.1 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  have hy : Continuous fun p : ℂ × ℝ => discY k p.2 p.1.re := by
    unfold discY chordMid chordHalf chordTop chordBottom; fun_prop
  fin_cases i
  · exact continuous_const.add continuous_snd
  · exact hy
  · show Continuous fun p : ℂ × ℝ =>
      chordHalf k p.2 * p.1.im * √(discFactor k p.2 p.1.re)
    unfold discFactor chordHalf chordTop chordBottom
    fun_prop

/-- The coordinates are continuous on the band. -/
theorem continuousOn_discCoord (k : Fin g) :
    ContinuousOn (discCoord k) {q | q ∈ Manifold3.smoothHandlebody g ∧
      |q 0 - holeCentre g k| < bandWidth g ∧ 0 < q 1} := by
  intro q hq
  have hh := (chord_ends k hq.2.1.le).2.2.2
  have hsF := Real.sqrt_pos.2
    (discFactor_pos k hq.2.1.le (discCoord_spec k hq.1 hq.2.1.le hq.2.2.le).1)
  set w : EuclideanSpace ℝ (Fin 3) → ℝ := fun p => p 0 - holeCentre g k
  have hw : Continuous w := by fun_prop
  have hhalf : Continuous fun p => chordHalf k (w p) := by
    unfold chordHalf chordTop chordBottom; fun_prop
  have hmid : Continuous fun p => chordMid k (w p) := by
    unfold chordMid chordTop chordBottom; fun_prop
  set a : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun p => (p 1 - chordMid k (w p)) / chordHalf k (w p)
  have ha : ContinuousAt a q :=
    ((by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 1).sub hmid).continuousAt.div
      hhalf.continuousAt hh.ne'
  have hFj : Continuous fun p : ℝ × ℝ => discFactor k p.1 p.2 := by
    unfold discFactor discY chordMid chordHalf chordTop chordBottom; fun_prop
  have hF : ContinuousAt (fun p => discFactor k (w p) (a p)) q :=
    hFj.continuousAt.comp (f := fun p => (w p, a p)) (hw.continuousAt.prodMk ha)
  have hb : ContinuousAt (fun p : EuclideanSpace ℝ (Fin 3) =>
      p 2 / (chordHalf k (w p) * √(discFactor k (w p) (a p)))) q :=
    (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 2).continuousAt.div
      (hhalf.continuousAt.mul hF.sqrt) (mul_pos hh hsF).ne'
  refine ContinuousAt.continuousWithinAt (ContinuousAt.prodMk ?_ hw.continuousAt)
  exact Complex.equivRealProdCLM.symm.continuous.continuousAt.comp
    (f := fun p => (a p, p 2 / (chordHalf k (w p) * √(discFactor k (w p) (a p))))) (ha.prodMk hb)

/-- **The band of meridian discs**: a product of the closed disc and an interval. -/
def discBand (k : Fin g) : DiscParam g ≃ₜ bandSet k where
  toFun p := ⟨⟨discPoint k p.2 p.1, discPoint_mem k (abs_le_bandWidth p) (norm_le_one p)⟩,
    by
      show |discPoint k p.2 p.1 0 - _| < _
      rw [discPoint_zero, add_sub_cancel_left]
      exact abs_lt.2 p.2.2,
    lt_of_lt_of_le (chord_ends k (abs_le_bandWidth p)).1 (chordBottom_le_discY k (abs_le_bandWidth p)
      (abs_le.1 ((Complex.abs_re_le_norm _).trans (norm_le_one p))).1)⟩
  invFun x := (⟨(discCoord k x.1).1, mem_closedBall_zero_iff.2
    (discCoord_spec k x.1.2 x.2.1.le x.2.2.le).2.1⟩, ⟨(discCoord k x.1).2, abs_lt.1 x.2.1⟩)
  left_inv p := by
    have h := discCoord_discPoint k (abs_le_bandWidth p) (norm_le_one p)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  right_inv x := Subtype.ext (Subtype.ext (discCoord_spec k x.1.2 x.2.1.le x.2.2.le).2.2)
  continuous_toFun := (((continuous_discPoint k).comp (by fun_prop :
    Continuous fun p : DiscParam g => ((p.1 : ℂ), (p.2 : ℝ)))).subtype_mk _).subtype_mk _
  continuous_invFun := by
    have h : Continuous fun x : bandSet k => discCoord k x.1 :=
      (continuousOn_discCoord k).comp_continuous (by fun_prop) fun x => ⟨x.1.2, x.2⟩
    exact ((continuous_fst.comp h).subtype_mk _).prodMk ((continuous_snd.comp h).subtype_mk _)

/-- The point of the band at a parameter is the point of the disc. -/
theorem discBand_apply (k : Fin g) (p : DiscParam g) :
    ((discBand k p).1 : EuclideanSpace ℝ (Fin 3)) = discPoint k p.2 p.1 := rfl

/-- Bands of different holes are disjoint. -/
theorem disjoint_bandSet {j k : Fin g} (hjk : j ≠ k) : Disjoint (bandSet j) (bandSet k) := by
  refine disjoint_left.2 fun x hj hk => ?_
  have h := two_radius_lt_abs_sub hjk (x := (x : EuclideanSpace ℝ (Fin 3)) 0)
    (hk.1.le.trans (half_le_self (holeRadius_pos k).le))
  have : bandWidth g ≤ holeRadius g := half_le_self (holeRadius_pos k).le
  linarith [hj.1, holeRadius_pos k]

/-- The meridians depend smoothly on the angle and the abscissa. -/
theorem contDiffAt_meridianPoint (k : Fin g) {t w : ℝ} (hw : |w| ≤ bandWidth g) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => meridianPoint k p.1 p.2) (t, w) := by
  obtain ⟨h1, h2⟩ := chord_radicand k hw
  have hT : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => chordTop k p.2) (t, w) := by
    refine ContDiffAt.sqrt (by fun_prop) ?_
    show 1 - (holeCentre g k + w) ^ 2 ≠ 0
    nlinarith [sq_nonneg (holeRadius g)]
  have hB : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => chordBottom g p.2) (t, w) :=
    ContDiffAt.sqrt (by fun_prop) h2.ne'
  have hH : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => chordHalf k p.2) (t, w) :=
    (hT.sub hB).div_const 2
  have hY : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => discY k p.2 (cos p.1)) (t, w) :=
    ((hT.add hB).div_const 2).add (hH.mul (by fun_prop))
  have hF : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => discFactor k p.2 (cos p.1)) (t, w) := by
    refine ((hT.add hY).mul (hY.add hB)).mul (contDiffAt_prod fun j _ => ?_)
    exact ((by fun_prop : ContDiffAt ℝ ∞
      (fun p : ℝ × ℝ => (holeCentre g k + p.2 - holeCentre g j) ^ 2) (t, w)).add
        (hY.pow 2)).sub contDiffAt_const
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  · exact (by fun_prop : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => holeCentre g k + p.2) (t, w))
  · show ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => discY k p.2 (Circle.exp p.1 : ℂ).re) (t, w)
    simp only [circle_exp_re]
    exact hY
  · show ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => chordHalf k p.2 * (Circle.exp p.1 : ℂ).im *
      √(discFactor k p.2 (Circle.exp p.1 : ℂ).re)) (t, w)
    simp only [circle_exp_re, circle_exp_im]
    exact (hH.mul (by fun_prop)).mul (hF.sqrt (discFactor_pos k hw (neg_one_le_cos t)).ne')

/-- **The meridians form an immersed band.** -/
theorem injective_fderiv_meridianPoint (k : Fin g) {t w : ℝ} (hw : |w| ≤ bandWidth g) :
    Function.Injective (fderiv ℝ (fun p : ℝ × ℝ => meridianPoint k p.1 p.2) (t, w)) := by
  set L := fderiv ℝ (fun p : ℝ × ℝ => meridianPoint k p.1 p.2) (t, w) with hLdef
  have hd := ((contDiffAt_meridianPoint k (t := t) hw).differentiableAt (by simp)).hasFDerivAt
  rw [← hLdef] at hd
  have hh := (chord_ends k hw).2.2.2
  have key : ∀ v : ℝ × ℝ, ∀ i, HasDerivAt
      (fun s : ℝ => meridianPoint k (t + s * v.1) (w + s * v.2) i) (L v i) 0 := fun v i => by
    have ha : HasDerivAt (fun s : ℝ => t + s * v.1) v.1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add t
    have hb : HasDerivAt (fun s : ℝ => w + s * v.2) v.2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add w
    have hl : HasDerivAt (fun s : ℝ => (t + s * v.1, w + s * v.2)) v 0 := ha.prodMk hb
    have he : (t, w) = (fun s : ℝ => (t + s * v.1, w + s * v.2)) 0 := by simp
    rw [he] at hd
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 (hd.comp_hasDerivAt 0 hl)
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hz : ∀ i, L v i = 0 := fun i => by rw [hv]; rfl
  have e2 : v.2 = 0 := by
    refine ((key v 0).unique ?_).symm.trans (hz 0)
    show HasDerivAt (fun s : ℝ => holeCentre g k + (w + s * v.2)) v.2 0
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add w).const_add (holeCentre g k)
  have ht : HasDerivAt (fun s : ℝ => t + s * v.1) v.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add t
  have hcos := (Real.hasDerivAt_cos _).comp (0 : ℝ) ht
  have hsin := (Real.hasDerivAt_sin _).comp (0 : ℝ) ht
  simp only [zero_mul, add_zero] at hcos hsin
  have hy : HasDerivAt (fun s : ℝ => meridianPoint k (t + s * v.1) (w + s * v.2) 1)
      (chordHalf k w * (-sin t * v.1)) 0 := by
    show HasDerivAt (fun s : ℝ => discY k (w + s * v.2) (Circle.exp (t + s * v.1) : ℂ).re) _ 0
    simp only [circle_exp_re, e2, mul_zero, add_zero, discY]
    exact (hcos.const_mul _).const_add _
  have e1 : chordHalf k w * (-sin t * v.1) = 0 := ((key v 1).unique hy).symm.trans (hz 1)
  refine Prod.ext ?_ e2
  rcases mul_eq_zero.1 ((mul_eq_zero.1 e1).resolve_left hh.ne') with hs | hs
  swap
  · exact hs
  rw [neg_eq_zero] at hs
  have hc : cos t ≠ 0 := fun h => by simpa [h, hs] using sin_sq_add_cos_sq t
  have hFpos := discFactor_pos k hw (neg_one_le_cos t)
  have hf : DifferentiableAt ℝ (fun s : ℝ => √(discFactor k w (cos (t + s * v.1)))) 0 := by
    refine DifferentiableAt.sqrt ?_ (by simpa using hFpos.ne')
    unfold discFactor discY
    fun_prop
  have hz' : HasDerivAt (fun s : ℝ => meridianPoint k (t + s * v.1) (w + s * v.2) 2)
      (chordHalf k w * (cos t * v.1) * √(discFactor k w (cos t))) 0 := by
    show HasDerivAt (fun s : ℝ => chordHalf k (w + s * v.2) *
      (Circle.exp (t + s * v.1) : ℂ).im *
      √(discFactor k (w + s * v.2) (Circle.exp (t + s * v.1) : ℂ).re)) _ 0
    simp only [circle_exp_re, circle_exp_im, e2, mul_zero, add_zero]
    refine ((hsin.const_mul (chordHalf k w)).fun_mul hf.hasDerivAt).congr_deriv ?_
    simp [hs]
  have e3 : chordHalf k w * (cos t * v.1) * √(discFactor k w (cos t)) = 0 :=
    ((key v 2).unique hz').symm.trans (hz 2)
  have h4 := (mul_eq_zero.1 e3).resolve_right (Real.sqrt_pos.2 hFpos).ne'
  exact (mul_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left hh.ne')).resolve_left hc

end Surface.StandardSolid
