/-
Turnbacks of two strands next to a boundary edge.
-/
import Canon.Lemmas.Skein.CapCoordDeriv
import Canon.Other.Proofs.Lemmas.Skein.Bigon.RightTurn
import Canon.Other.Proofs.Lemmas.Skein.Splitting.Finger
import Canon.Other.Proofs.Lemmas.Skein.Splitting.LocalModels
import Canon.Other.Proofs.Lemmas.Skein.Splitting.SlideIsotopy

/-!
# Turnbacks next to a boundary edge

In a slot at a boundary edge an arc that comes in and turns back is given by its position along the
edge as a function of a parameter.  Any two of these turnbacks are isotopic.

## Main definitions and results

* `Published2.Links.StatedTangle.IsTurnProfile`: the positions along the edge of a turnback.
* `Published2.Links.StatedTangle.turnArc`: the turnback.
* `Published2.Links.StatedTangle.modelTurn`, `capTurn`: the turnback of a boundary triple and the cap
  of an exchange of states.
* `Published2.Links.StatedTangle.exists_turnArc`: a turnback is isotopic to every other one.
-/

noncomputable section

open Set Filter Function Real Canon Canon.Skein Canon.Skein.Splitting
open Canon.Skein.Bigon (StripCurve uCurve IsUShape IsStripTangle)
open scoped Manifold ContDiff Topology

namespace Published2.Links.StatedTangle

/-- The distance from the edge of a turnback: it comes in from `1` as far as `1 / 2`. -/
def turnPos (s : ℝ) : ℝ := 1 / 2 + sin (π / 4 * s) ^ 2

/-- The position along the edge of a turnback, as a function of a parameter in `[-1, 1]`. -/
structure IsTurnProfile (Y : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ Y
  deriv_nonneg : ∀ s ∈ Icc (-1 : ℝ) 1, 0 ≤ deriv Y s
  deriv_pos : ∀ s, |s| ≤ 1 / 8 → 0 < deriv Y s
  low : ∀ s ∈ Icc (-1 : ℝ) (-(1 / 2)), Y s = -(1 / 4)
  high : ∀ s ∈ Icc (1 / 2 : ℝ) 1, Y s = 1 / 4

/-- The turnback with the positions `Y` along the edge, which runs in a plane of slope `κ`. -/
def turnArc (κ : ℝ) (Y : ℝ → ℝ) : Fin 1 → StripCurve :=
  fun _ => uCurve turnPos Y fun s => 1 / 2 - κ * Y s

theorem hasDerivAt_turnPos (s : ℝ) : HasDerivAt turnPos (π / 4 * sin (π / 2 * s)) s := by
  have h := ((((hasDerivAt_id s).const_mul (π / 4)).sin.pow 2).const_add (1 / 2))
  refine h.congr_deriv ?_
  have e : π / 2 * s = 2 * (π / 4 * s) := by ring
  rw [e, sin_two_mul]
  simp
  ring

theorem contDiff_turnPos : ContDiff ℝ ∞ turnPos :=
  contDiff_const.add ((contDiff_sin.comp (contDiff_const.mul contDiff_id)).pow 2)

theorem turnPos_neg (s : ℝ) : turnPos (-s) = turnPos s := by
  simp [turnPos]

theorem turnPos_one : turnPos 1 = 1 := by
  rw [turnPos, mul_one, sin_pi_div_four, div_pow, sq_sqrt zero_le_two]
  norm_num

theorem half_le_turnPos (s : ℝ) : 1 / 2 ≤ turnPos s :=
  le_add_of_nonneg_right (sq_nonneg _)

theorem sin_mul_self_pos {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (h0 : s ≠ 0) :
    0 < s * sin (π / 2 * s) := by
  have hπ := pi_pos
  rcases lt_or_gt_of_ne h0 with h | h
  · exact mul_pos_of_neg_of_neg h (sin_neg_of_neg_of_neg_pi_lt (by nlinarith) (by nlinarith [hs.1]))
  · exact mul_pos h (sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [hs.2]))

theorem turnPos_lt_one {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) : turnPos s < 1 := by
  have hm : StrictMonoOn turnPos (Icc 0 1) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    contDiff_turnPos.continuous.continuousOn fun t ht => by
      rw [interior_Icc] at ht
      rw [(hasDerivAt_turnPos t).deriv]
      exact mul_pos (by positivity) (pos_of_mul_pos_right
        (sin_mul_self_pos ⟨by linarith [ht.1], ht.2.le⟩ ht.1.ne') ht.1.le)
  have h : turnPos |s| = turnPos s := by
    rcases abs_choice s with e | e <;> rw [e]
    exact turnPos_neg s
  rw [← h, ← turnPos_one]
  exact hm ⟨abs_nonneg s, (abs_lt.2 hs).le⟩ ⟨zero_le_one, le_rfl⟩ (abs_lt.2 hs)

namespace IsTurnProfile

variable {Y Y' : ℝ → ℝ}

theorem monotoneOn (h : IsTurnProfile Y) : MonotoneOn Y (Icc (-1) 1) :=
  monotoneOn_of_deriv_nonneg (convex_Icc _ _) h.smooth.continuous.continuousOn
    (h.smooth.differentiable (by simp)).differentiableOn
    fun s hs => h.deriv_nonneg s (interior_subset hs)

theorem abs_le (h : IsTurnProfile Y) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) : |Y s| ≤ 1 / 4 := by
  have h1 := h.monotoneOn ⟨le_rfl, by norm_num⟩ hs hs.1
  have h2 := h.monotoneOn hs ⟨by norm_num, le_rfl⟩ hs.2
  rw [h.low _ ⟨le_rfl, by norm_num⟩] at h1
  rw [h.high _ ⟨by norm_num, le_rfl⟩] at h2
  exact _root_.abs_le.2 ⟨h1, h2⟩

theorem mix (h : IsTurnProfile Y) (h' : IsTurnProfile Y') {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    IsTurnProfile fun s => (1 - p) * Y s + p * Y' s := by
  have dd : ∀ s, deriv (fun s => (1 - p) * Y s + p * Y' s) s =
      (1 - p) * deriv Y s + p * deriv Y' s := fun s =>
    (((h.smooth.differentiable (by simp) s).hasDerivAt.const_mul (1 - p)).add
      ((h'.smooth.differentiable (by simp) s).hasDerivAt.const_mul p)).deriv
  have q := sub_pos.2 hp.2
  refine ⟨(contDiff_const.mul h.smooth).add (contDiff_const.mul h'.smooth), fun s hs => ?_,
    fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · rw [dd]
    exact add_nonneg (mul_nonneg q.le (h.deriv_nonneg s hs))
      (mul_nonneg hp.1.le (h'.deriv_nonneg s hs))
  · rw [dd]
    exact add_pos (mul_pos q (h.deriv_pos s hs)) (mul_pos hp.1 (h'.deriv_pos s hs))
  · rw [h.low s hs, h'.low s hs]
    ring
  · rw [h.high s hs, h'.high s hs]
    ring

theorem isUShape (h : IsTurnProfile Y) {κ : ℝ} (hκ : κ ∈ Ioc (0 : ℝ) 1) :
    IsUShape (1 / 8) 1 1 turnPos Y fun s => 1 / 2 - κ * Y s where
  smooth := ⟨contDiff_turnPos, h.smooth, contDiff_const.sub (contDiff_const.mul h.smooth)⟩
  ends := ⟨(turnPos_neg 1).trans turnPos_one, turnPos_one⟩
  interior s hs := ⟨one_half_pos.trans_le (half_le_turnPos s), turnPos_lt_one hs⟩
  height s hs := by
    obtain ⟨h1, h2⟩ := _root_.abs_le.1 (h.abs_le hs)
    constructor <;> nlinarith [hκ.1, hκ.2]
  deriv_nonneg := h.deriv_nonneg
  deriv_pos := h.deriv_pos
  deriv_side s hs hs' := by
    have h0 : s ≠ 0 := by
      rintro rfl
      norm_num at hs'
    rw [(hasDerivAt_turnPos s).deriv]
    have := mul_pos (show 0 < π / 4 by positivity) (sin_mul_self_pos hs h0)
    linarith

theorem isSlotPart (h : IsTurnProfile Y) {κ : ℝ} (hκ : κ ∈ Ioc (0 : ℝ) 1) :
    IsSlotPart (fun i : Fin 0 => i.elim0) (turnArc κ Y) := by
  refine ⟨Bigon.isStripTangle_single ((h.isUShape hκ).isArc ⟨by norm_num, by norm_num⟩ (.inr rfl)
    ?_), fun i b hx => ?_⟩
  · rw [h.low (-1) ⟨le_rfl, by norm_num⟩, h.high 1 ⟨by norm_num, le_rfl⟩]
    intro e
    linarith [hκ.1]
  · have := half_le_turnPos (2 * endTime b - 1)
    have e : turnPos (2 * endTime b - 1) = 0 := hx
    linarith

end IsTurnProfile

/-- The positions along the edge of the model turnback of a boundary triple. -/
def modelTurn (s : ℝ) : ℝ := turnWidth (2 * sin (π / 2 * s))

/-- The positions along the edge of the cap of an exchange of states. -/
def capTurn (s : ℝ) : ℝ := Skein.capCoord (2 * sin (π / 4 * s)) / 4

theorem isTurnProfile_modelTurn : IsTurnProfile modelTurn := by
  have hπ := pi_pos
  have hd : ∀ s, HasDerivAt modelTurn
      (deriv turnWidth (2 * sin (π / 2 * s)) * (π * cos (π / 2 * s))) s := fun s => by
    refine (contDiff_turnWidth.differentiable (by simp) _).hasDerivAt.comp s ?_
    refine (((hasDerivAt_id s).const_mul (π / 2)).sin.const_mul 2).congr_deriv ?_
    simp
    ring
  have hc : ∀ s ∈ Icc (-1 : ℝ) 1, 0 ≤ cos (π / 2 * s) := fun s hs =>
    cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith [hs.1]) (by nlinarith [hs.2])
  have h1 : ∀ s ∈ Icc (1 / 2 : ℝ) 1, modelTurn s = 1 / 4 := fun s hs => by
    refine turnWidth_of_ge ?_
    have : sin (π / 6) ≤ sin (π / 2 * s) :=
      sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by nlinarith [hs.2]) (by nlinarith [hs.1])
    rw [sin_pi_div_six] at this
    linarith
  refine ⟨contDiff_turnWidth.comp (contDiff_const.mul
    (contDiff_sin.comp (contDiff_const.mul contDiff_id))), fun s hs => ?_, fun s hs => ?_,
    fun s hs => ?_, h1⟩
  · rw [(hd s).deriv]
    exact mul_nonneg (deriv_turnWidth_nonneg _) (mul_nonneg hπ.le (hc s hs))
  · rw [(hd s).deriv]
    obtain ⟨h2, h3⟩ := _root_.abs_le.1 hs
    have hb : |π / 2 * s| < 1 / 2 := by
      rw [abs_mul, abs_of_pos (by positivity)]
      nlinarith [pi_lt_four, abs_nonneg s]
    refine mul_pos (deriv_turnWidth_pos ?_) (mul_pos hπ (cos_pos_of_mem_Ioo ⟨?_, ?_⟩))
    · rw [abs_mul, abs_two]
      linarith [abs_sin_le_abs (x := π / 2 * s)]
    · nlinarith
    · nlinarith
  · have := h1 (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [modelTurn, mul_neg, sin_neg, mul_neg, turnWidth_comp_neg] at this
    rw [modelTurn]
    linarith

theorem isTurnProfile_capTurn : IsTurnProfile capTurn := by
  have hπ := pi_pos
  have hd : ∀ s, HasDerivAt capTurn
      (deriv Skein.capCoord (2 * sin (π / 4 * s)) * (π / 2 * cos (π / 4 * s)) / 4) s := fun s => by
    refine ((Skein.contDiff_capCoord.differentiable (by simp) _).hasDerivAt.comp s ?_).div_const 4
    refine (((hasDerivAt_id s).const_mul (π / 4)).sin.const_mul 2).congr_deriv ?_
    simp
    ring
  have hc : ∀ s ∈ Icc (-1 : ℝ) 1, 0 < cos (π / 4 * s) := fun s hs =>
    cos_pos_of_mem_Ioo ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have h1 : ∀ s ∈ Icc (1 / 2 : ℝ) 1, Skein.capCoord (2 * sin (π / 4 * s)) = 1 := fun s hs => by
    have h2 : 0 < sin (π / 4 * s) :=
      sin_pos_of_pos_of_lt_pi (by nlinarith [hs.1]) (by nlinarith [hs.2])
    refine Skein.capCoord_eq_one (by linarith) ?_
    have h3 : cos (π / 2 * s) ≤ cos (π / 4) :=
      cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [hs.2]) (by nlinarith [hs.1])
    rw [show π / 2 * s = 2 * (π / 4 * s) by ring, cos_two_mul, cos_pi_div_four] at h3
    nlinarith [sin_sq_add_cos_sq (π / 4 * s), sqrt_two_lt_three_halves]
  refine ⟨(Skein.contDiff_capCoord.comp (contDiff_const.mul
    (contDiff_sin.comp (contDiff_const.mul contDiff_id)))).div_const 4, fun s hs => ?_,
    fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · rw [(hd s).deriv]
    have := hc s hs
    exact div_nonneg (mul_nonneg (Skein.deriv_capCoord_nonneg _) (by positivity)) (by norm_num)
  · rw [(hd s).deriv]
    obtain ⟨h2, h3⟩ := _root_.abs_le.1 hs
    have := hc s ⟨by linarith, by linarith⟩
    have hb : |π / 4 * s| ≤ 1 / 8 := by
      rw [abs_mul, abs_of_pos (by positivity)]
      nlinarith [pi_lt_four, abs_nonneg s]
    have hs' := _root_.abs_le.1 ((abs_sin_le_abs (x := π / 4 * s)).trans hb)
    exact div_pos (mul_pos (Skein.deriv_capCoord_pos (by nlinarith)) (by positivity)) (by norm_num)
  · have := h1 (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [mul_neg, sin_neg, mul_neg, Skein.capCoord_neg] at this
    rw [capTurn]
    linarith
  · rw [capTurn, h1 s hs]

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {o : ManifoldOrientation (𝓡∂ 2) F} {O : Outlet o}

/-- **A turnback is isotopic to every other one.** -/
theorem exists_turnArc {κ : ℝ} (hκ : κ ∈ Ioc (0 : ℝ) 1) {Y Y' : ℝ → ℝ} (h : IsTurnProfile Y)
    (h' : IsTurnProfile Y') {ν μ : Fin 1 → ℤˣ} {β : Canon.Skein.StatedTangle F}
    (hβ : O.IsFilled (fun i : Fin 0 => i.elim0) (turnArc κ Y) ν μ β) :
    ∃ β', O.IsFilled (fun i : Fin 0 => i.elim0) (turnArc κ Y') ν μ β' ∧ β.IsIsotopic β' := by
  refine Outlet.IsFilled.exists_isotopic ⟨h.isSlotPart hκ, h'.isSlotPart hκ, fun _ _ => rfl,
    fun i b _ => ?_⟩ (fun p hp => ?_) hβ
  · have hc : Continuous fun t : ℝ => |2 * t - 1| := by fun_prop
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((hc.isOpen_preimage _ isOpen_Ioi).mem_nhds
      (show endTime b ∈ (fun t : ℝ => |2 * t - 1|) ⁻¹' Ioi (1 / 2) by
        cases b <;> norm_num [endTime])), self_mem_nhdsWithin] with t ht htI
    have e : Y' (2 * t - 1) = Y (2 * t - 1) := by
      have ht' : 1 / 2 < |2 * t - 1| := ht
      rcases abs_cases (2 * t - 1) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at ht'
      · rw [h.high _ ⟨ht'.le, by linarith [htI.2]⟩, h'.high _ ⟨ht'.le, by linarith [htI.2]⟩]
      · rw [h.low _ ⟨by linarith [htI.1], by linarith⟩, h'.low _ ⟨by linarith [htI.1], by linarith⟩]
    simp only [turnArc, uCurve, StripCurve.coord, e]
  · convert (h.mix h' hp).isSlotPart hκ using 1
    funext i
    simp only [StripCurve.mix, turnArc, uCurve, StripCurve.mk.injEq]
    exact ⟨funext fun t => by ring, trivial, funext fun t => by ring⟩

end Published2.Links.StatedTangle
