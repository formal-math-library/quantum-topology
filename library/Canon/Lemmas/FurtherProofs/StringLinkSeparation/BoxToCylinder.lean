/-
String links in a box, carried to configurations of strands in the cylinder.
-/
import Canon.Knot.DiscStringLink
import Canon.Knot.DiscStringLink.Meridian
import Canon.Lemmas.LinkHomotopy.Config
import Canon.Lemmas.Tangle.Box
import Canon.Tangle.Longitude

/-!
# From the box to the cylinder

The box `[0, 1] × [-1, 1] × [0, 1]` of a string link is carried to the cylinder over the disc by
maps that turn it upside down, so that strings run upwards.  One of them is affine; another one
pinches the front and the back face to two vertical segments of the wall of the cylinder, so that
the base point of the box goes to a point of the wall.  The family between the two shows that the
strings have the same link homotopy class.

## Main definitions and results

* `FurtherProofs.StringLinkSeparation.config`: the strings of a string link in the cylinder.
* `FurtherProofs.StringLinkSeparation.config_homotopic`: pinching is a link homotopy.
* `FurtherProofs.StringLinkSeparation.isArcSystem_footArc`: the segments from the base point to
  the end points of the strings go to an arc system.
-/

open Set Metric unitInterval
open DiscStringLink (cylinder openDisc centres IsArcSystem puncturedDisc)
open LinkHomotopy (Config)

noncomputable section

namespace FurtherProofs.StringLinkSeparation

/-- The rectangle `[0, 1] × [-1, 1]` mapped to the unit disc, upside down.  For `s = 0` the map is
affine, for `s = 1` it pinches the front edge to `i` and the back edge to `-i`. -/
def pinch (s x y : ℝ) : ℂ :=
  ⟨(x - 1 / 2) * (1 - s * y ^ 2) / 2, -(y * (1 + s) / 2)⟩

/-- The pinching map is continuous. -/
theorem continuous_pinch : Continuous fun w : ℝ × ℝ × ℝ => pinch w.1 w.2.1 w.2.2 :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (f := fun w : ℝ × ℝ × ℝ => ((w.2.1 - 1 / 2) * (1 - w.1 * w.2.2 ^ 2) / 2,
      -(w.2.2 * (1 + w.1) / 2))) (by fun_prop)

/-- The rectangle goes to the closed disc, and only its front and back edge can reach the
circle. -/
theorem sq_norm_pinch_le {s x y : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ^ 2 ≤ 1) : ‖pinch s x y‖ ^ 2 ≤ 1 - 15 / 16 * (1 - y ^ 2) := by
  have hu : (x - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith [hx.1, hx.2]
  have ht0 : 0 ≤ y ^ 2 := sq_nonneg y
  have h1 : 0 ≤ 1 - s * y ^ 2 ∧ 1 - s * y ^ 2 ≤ 1 := by
    constructor <;> nlinarith [hs.1, hs.2]
  have h2 : ((x - 1 / 2) * (1 - s * y ^ 2) / 2) ^ 2 ≤ (1 - s * y ^ 2) / 16 := by
    have h3 : (1 - s * y ^ 2) ^ 2 ≤ 1 - s * y ^ 2 := by nlinarith
    calc ((x - 1 / 2) * (1 - s * y ^ 2) / 2) ^ 2
        = (x - 1 / 2) ^ 2 * (1 - s * y ^ 2) ^ 2 / 4 := by ring
      _ ≤ 1 / 4 * (1 - s * y ^ 2) / 4 := by gcongr
      _ = (1 - s * y ^ 2) / 16 := by ring
  have h4 : (y * (1 + s) / 2) ^ 2 ≤ y ^ 2 * (1 + 3 * s) / 4 := by
    have : (1 + s) ^ 2 ≤ 1 + 3 * s := by nlinarith [hs.1, hs.2]
    calc (y * (1 + s) / 2) ^ 2 = y ^ 2 * (1 + s) ^ 2 / 4 := by ring
      _ ≤ y ^ 2 * (1 + 3 * s) / 4 := by gcongr
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [pinch]
  nlinarith [mul_nonneg ht0 (sub_nonneg.2 hs.2)]

/-- The rectangle without its front and back edge goes to the open disc. -/
theorem norm_pinch_lt {s x y : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Ioo (-1 : ℝ) 1) : ‖pinch s x y‖ < 1 := by
  have h : y ^ 2 < 1 := by nlinarith [hy.1, hy.2]
  rw [← sq_lt_one_iff₀ (norm_nonneg _)]
  linarith [sq_norm_pinch_le hs hx h.le]

/-- The pinching map is injective off the front and the back edge. -/
theorem pinch_injective {s x y x' y' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hy : y ∈ Ioo (-1 : ℝ) 1)
    (h : pinch s x y = pinch s x' y') : x = x' ∧ y = y' := by
  have h1 : -(y * (1 + s) / 2) = -(y' * (1 + s) / 2) := congrArg Complex.im h
  have h2 : (x - 1 / 2) * (1 - s * y ^ 2) / 2 = (x' - 1 / 2) * (1 - s * y' ^ 2) / 2 :=
    congrArg Complex.re h
  have hs1 : 0 < 1 + s := by linarith [hs.1]
  have hyy : y = y' := by
    refine mul_right_cancel₀ hs1.ne' ?_
    linarith
  subst hyy
  have h3 : 0 < 1 - s * y ^ 2 := by
    have : y ^ 2 < 1 := by nlinarith [hy.1, hy.2]
    nlinarith [hs.1, hs.2, sq_nonneg y]
  refine ⟨?_, rfl⟩
  have h4 : x - 1 / 2 = x' - 1 / 2 := mul_right_cancel₀ h3.ne' (by linarith)
  linarith

variable {n : ℕ} {p : Fin n → ℝ} {L : TangleB n 0}

/-- The points `(p i, 0)` of the rectangle in the open disc. -/
def foot (hp : Function.Injective p) (hp' : ∀ i, p i ∈ Ioo (0 : ℝ) 1) : Fin n ↪ openDisc where
  toFun i := ⟨((p i - 1 / 2) / 2 : ℝ), mem_ball_zero_iff.2 (by
    have h := hp' i
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [h.1, h.2])⟩
  inj' i j h := hp (by
    have h' := congrArg (fun z : openDisc => (z : ℂ).re) h
    simp only [Complex.ofReal_re] at h'
    linarith)

variable {hp : Function.Injective p} {hp' : ∀ i, p i ∈ Ioo (0 : ℝ) 1}

/-- The end points of the strings in the disc are real. -/
theorem centres_foot (i : Fin n) : centres (foot hp hp') i = ((p i - 1 / 2) / 2 : ℝ) :=
  rfl

/-- The end points on the middle line of the rectangle. -/
theorem pinch_zero (s : ℝ) (i : Fin n) : pinch s (p i) 0 = centres (foot hp hp') i := by
  rw [centres_foot]
  refine Complex.ext ?_ ?_
  · rw [Complex.ofReal_re, pinch]; ring
  · rw [Complex.ofReal_im, pinch]; ring

/-- The points of the strings of a string link. -/
theorem arc_mem (hL : L.IsStringLink p) (i : Fin n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (L.arc i t).1 ∈ Icc (0 : ℝ) 1 ∧ (L.arc i t).2.1 ∈ Ioo (-1 : ℝ) 1 := by
  have hw : L.width = 1 := hL.1
  have h1 := L.arc_fst_mem_Ioo i ht
  rw [hw] at h1
  refine ⟨⟨h1.1.le, h1.2.le⟩, ?_⟩
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · rw [← h0, (hL.2 i).1]; norm_num
  rcases eq_or_lt_of_le ht.2 with h2 | h2
  · rw [h2, (hL.2 i).2]; norm_num
  · have h := L.arc_mem_openBox i t ⟨h0, h2⟩
    exact ⟨h.2.2.1, h.2.2.2.1⟩

/-- The strings of a string link in the box of height `1`, carried to the cylinder by the pinching
map. -/
def config (hL : L.IsStringLink p) (hh : L.height = 1) (s : I) :
    Config (centres (foot hL.point_injective hL.point_mem)) where
  path i :=
    { toFun := fun t => (pinch s (L.arc i t).1 (L.arc i t).2.1, 1 - (L.arc i t).2.2)
      continuous_toFun := by
        have h := (L.arc_contDiff i).continuous
        exact (continuous_pinch.comp (by fun_prop :
          Continuous fun t : I => ((s : ℝ), (L.arc i t).1, (L.arc i t).2.1))).prodMk (by fun_prop)
      source' := by
        simp only [Icc.coe_zero, (hL.2 i).1, hh, sub_self]
        rw [pinch_zero]
      target' := by
        simp only [Icc.coe_one, (hL.2 i).2, sub_zero]
        rw [pinch_zero] }
  mem i t := by
    have h := arc_mem hL i t.2
    have h1 := L.arc_snd_snd_mem_Icc i t.2
    rw [hh] at h1
    exact ⟨mem_closedBall_zero_iff.2 (norm_pinch_lt s.2 h.1 h.2).le,
      sub_nonneg.2 h1.2, sub_le_self 1 h1.1⟩
  height_mem i t h0 h1 := by
    have h := L.arc_mem_openBox i t ⟨unitInterval.pos_iff_ne_zero.2 h0,
      unitInterval.lt_one_iff_ne_one.2 h1⟩
    have h2 : 0 < (L.arc i t).2.2 := h.2.2.2.2.1
    have h3 : (L.arc i t).2.2 < L.height := h.2.2.2.2.2
    rw [hh] at h3
    exact ⟨sub_pos.2 h3, sub_lt_self 1 h2⟩
  path_ne i j hij t t' h := by
    have h1 := pinch_injective s.2 (arc_mem hL i t.2).2 (congrArg Prod.fst h)
    have h2 : 1 - (L.arc i t).2.2 = 1 - (L.arc j t').2.2 := congrArg Prod.snd h
    exact hij (L.arc_injective i j t t.2 t' t'.2
      (Prod.ext h1.1 (Prod.ext h1.2 (by linarith)))).1

/-- The values of the strings in the cylinder. -/
theorem config_path (hL : L.IsStringLink p) (hh : L.height = 1) (s : I) (i : Fin n) (t : I) :
    (config hL hh s).path i t =
      (pinch s (L.arc i t).1 (L.arc i t).2.1, 1 - (L.arc i t).2.2) :=
  rfl

/-- The strings stay off the wall of the cylinder. -/
theorem norm_config_lt (hL : L.IsStringLink p) (hh : L.height = 1) (s : I) (i : Fin n) (t : I) :
    ‖((config hL hh s).path i t).1‖ < 1 :=
  norm_pinch_lt s.2 (arc_mem hL i t.2).1 (arc_mem hL i t.2).2

/-- The pinching is a link homotopy. -/
theorem config_homotopic (hL : L.IsStringLink p) (hh : L.height = 1) :
    (config hL hh 0).Homotopic (config hL hh 1) :=
  Config.homotopic_of_family (config hL hh) fun i => by
    have h := (L.arc_contDiff i).continuous
    exact (continuous_pinch.comp (by fun_prop : Continuous fun z : I × I =>
      ((z.1 : ℝ), (L.arc i z.2).1, (L.arc i z.2).2.1))).prodMk (by fun_prop)

/-- The image of the segment of the rectangle from the middle of the front edge to the point
`(x, 0)`: an arc in the disc from `i` to the real axis. -/
def footArc (x : ℝ) : C(I, ℂ) where
  toFun t := pinch 1 ((1 - (t : ℝ)) * (1 / 2) + t * x) ((1 - (t : ℝ)) * (-1) + t * 0)
  continuous_toFun := continuous_pinch.comp (by fun_prop : Continuous fun t : I =>
    ((1 : ℝ), (1 - (t : ℝ)) * (1 / 2) + t * x, (1 - (t : ℝ)) * (-1) + t * 0))

/-- The height of the points of the arc. -/
theorem footArc_im (x : ℝ) (t : I) : (footArc x t).im = 1 - (t : ℝ) := by
  show -(((1 - (t : ℝ)) * (-1) + t * 0) * (1 + 1) / 2) = _
  ring

/-- The middle of the front edge goes to the point `i` of the circle. -/
theorem pinch_base : pinch 1 (1 / 2) (-1) = Complex.I :=
  Complex.ext (by simp [pinch]) (by simp [pinch])

/-- The arc starts at `i`. -/
theorem footArc_zero (x : ℝ) : footArc x 0 = pinch 1 (1 / 2) (-1) := by
  show pinch 1 _ _ = _
  simp

/-- The arc ends at the point of the real axis. -/
theorem footArc_one (i : Fin n) : footArc (p i) 1 = centres (foot hp hp') i := by
  rw [← pinch_zero 1 i]
  show pinch 1 _ _ = _
  simp

/-- The arcs to the end points form an arc system. -/
theorem isArcSystem_footArc :
    IsArcSystem (centres (foot hp hp')) (pinch 1 (1 / 2) (-1)) fun i => footArc (p i) := by
  have him : ∀ {x x' : ℝ} {t t' : I}, footArc x t = footArc x' t' → t = t' := by
    intro x x' t t' h
    have := congrArg Complex.im h
    rw [footArc_im, footArc_im] at this
    exact Subtype.ext (by linarith)
  have hone : ∀ (j l : Fin n) (t : I), footArc (p j) t = centres (foot hp hp') l → t = 1 :=
    fun j l t h => by rw [← footArc_one l] at h; exact him h
  refine ⟨by rw [pinch_base]; simp, fun j => ⟨footArc_zero _, footArc_one j⟩, fun j t t' h => him h,
    fun j t ht => ?_, fun j l hjl t t' h => ?_, fun j l t h => ?_⟩
  · have h0 : 0 < (t : ℝ) := unitInterval.pos_iff_ne_zero.2 ht
    have h1 := t.2.2
    have hx := hp' j
    refine norm_pinch_lt ⟨zero_le_one, le_rfl⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩ <;> nlinarith [hx.1, hx.2]
  · obtain rfl := him h
    by_contra hne
    have ht : t ≠ 0 := fun e => hne ⟨e, e⟩
    have h0 : 0 < (t : ℝ) := unitInterval.pos_iff_ne_zero.2 ht
    have h1 := t.2.2
    have h2 := (pinch_injective (s := 1) ⟨zero_le_one, le_rfl⟩ (by
      constructor <;> linarith) h).1
    exact hjl (hp (mul_left_cancel₀ h0.ne' (by linarith)))
  · obtain rfl := hone j l t h
    rw [footArc_one (hp := hp) (hp' := hp') j] at h
    exact (foot hp hp').injective (Subtype.ext h.symm)

end FurtherProofs.StringLinkSeparation
