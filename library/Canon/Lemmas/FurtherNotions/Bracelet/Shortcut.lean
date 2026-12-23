/-
A closed curve on a surface, cut short at a double point.
-/
import Canon.Geometry.Manifold.CurveParam
import Canon.Lemmas.FurtherNotions.Bracelet.CrossBox
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Shortcuts at a double point

A closed curve `c` of period `1` passes through a double point at the times `s < t < s + 1`.  The
*shortcut* leaves out the part of the curve between the two times and turns the corner at the double
point smoothly.  It is a closed curve with the period `s + 1 - t`, and its double points are the
double points of `c` with both times outside `[s, t]`.

* `FurtherNotions.Bracelet.IsCrossBox`, `FurtherNotions.Bracelet.exists_isCrossBox`: a box at the double
  point with the two branches of the curve as axes.
* `FurtherNotions.Bracelet.shortcut`: the shortcut, run through with the period `1`.
-/

open Set Filter Topology Metric Function
open Manifold (velocity)
open scoped Manifold ContDiff

namespace FurtherNotions.Bracelet

/-! ### A smooth turn from one axis of the plane to the other -/

/-- The second coordinate of a smooth turn: `0` for `u ≤ -ε` and `u` for `ε ≤ u`. -/
noncomputable def turn (ε u : ℝ) : ℝ := u * Real.smoothTransition ((u / ε + 1) / 2)

variable {ε u v : ℝ}

/-- The turn is smooth. -/
theorem contDiff_turn : ContDiff ℝ ∞ (turn ε) :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp (by fun_prop))

/-- Before the turn the curve is on the first axis. -/
theorem turn_of_le (hε : 0 < ε) (h : u ≤ -ε) : turn ε u = 0 := by
  have h1 : u / ε ≤ -1 := by rw [div_le_iff₀ hε]; linarith
  rw [turn, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

/-- After the turn the curve is on the second axis. -/
theorem turn_of_ge (hε : 0 < ε) (h : ε ≤ u) : turn ε u = u := by
  have h1 : 1 ≤ u / ε := by rw [le_div_iff₀ hε]; linarith
  rw [turn, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- The coordinates of the turn are bounded by the time. -/
theorem abs_turn_le : |turn ε u| ≤ |u| ∧ |u - turn ε u| ≤ |u| := by
  have h0 := Real.smoothTransition.nonneg ((u / ε + 1) / 2)
  have h1 := Real.smoothTransition.le_one ((u / ε + 1) / 2)
  constructor
  · rw [turn, abs_mul, abs_of_nonneg h0]
    exact mul_le_of_le_one_right (abs_nonneg u) h1
  · rw [turn, show ∀ a : ℝ, u - u * a = u * (1 - a) from fun a => by ring, abs_mul,
      abs_of_nonneg (sub_nonneg.2 h1)]
    exact mul_le_of_le_one_right (abs_nonneg u) (by linarith)

/-! ### The shortcut -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

variable (I) in
/-- The map `Q` is a *box* of radius `2 ε` in `O` at the double point of the closed curve `c` with
the times `s < t < s + 1`: a smooth embedding of a square with the two branches of `c` as axes.  The
part of `c` that is left over after the shortcut does not come back to the box of radius `ε`. -/
structure IsCrossBox (c : ℝ → S) (s t ε : ℝ) (O : Set S) (Q : ℝ × ℝ → S) : Prop where
  pos : 0 < ε
  le : 3 * ε ≤ s + 1 - t
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ Q (ball 0 (2 * ε))
  injOn : InjOn Q (ball 0 (2 * ε))
  mapsTo : MapsTo Q (ball 0 (2 * ε)) O
  injective_mfderiv : ∀ z ∈ ball 0 (2 * ε), Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I Q z)
  apply_left : ∀ x, |x| < 2 * ε → Q (x, 0) = c (s + x)
  apply_right : ∀ y, |y| < 2 * ε → Q (0, y) = c (t + y)
  apply_ne : ∀ r ∈ Ioo (t + ε) (s + 1 - ε), ∀ z ∈ closedBall (0 : ℝ × ℝ) ε, c r ≠ Q z

variable {c d : ℝ → S} {s t : ℝ} {O : Set S} {Q : ℝ × ℝ → S}

/-- Curves that agree near a time have the same velocity. -/
theorem velocity_congr {r : ℝ} (h : c =ᶠ[𝓝 r] d) : velocity I c r = velocity I d r :=
  congrArg (fun L : ℝ →L[ℝ] E => L 1) h.mfderiv_eq

/-- The velocity of a curve run through at another speed. -/
theorem velocity_comp_mul_add {a b x : ℝ} (hc : MDifferentiableAt 𝓘(ℝ, ℝ) I c (a * x + b)) :
    velocity I (fun y => c (a * y + b)) x = a • velocity I c (a * x + b) := by
  have h1 : HasDerivAt (fun y : ℝ => a * y + b) a x := by
    simpa using ((hasDerivAt_id x).const_mul a).add_const b
  have h2 := hc.hasMFDerivAt.comp x h1.hasFDerivAt.hasMFDerivAt
  set L : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ) I c (a * x + b)
  change (mfderiv 𝓘(ℝ, ℝ) I (c ∘ fun y => a * y + b) x (1 : ℝ) : E) = a • L 1
  rw [h2.mfderiv, ← map_smul]
  change L ((ContinuousLinearMap.toSpanSingleton ℝ a) (1 : ℝ)) = _
  simp

/-- A double point has a box inside every neighbourhood. -/
theorem exists_isCrossBox [T2Space S] [IsManifold I ∞ S] (hE : Module.finrank ℝ E = 2)
    (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) (hper : Periodic c 1) (hts : t < s + 1)
    (h : c t = c s) (hi : I.IsInteriorPoint (c s))
    (hind : LinearIndependent ℝ ![velocity I c s, velocity I c t])
    (honly : ∀ r ∈ Ioo t (s + 1), c r ≠ c s) (hO : O ∈ 𝓝 (c s)) :
    ∃ ε Q, IsCrossBox I c s t ε O Q := by
  have hsh : ∀ r : ℝ, ContMDiff 𝓘(ℝ, ℝ) I ∞ fun x => c (1 * x + r) := fun r =>
    hc.comp (contMDiff_iff_contDiff.2 ((contDiff_const.mul contDiff_id).add contDiff_const))
  have hd : ∀ r : ℝ, velocity I (fun x => c (1 * x + r)) 0 = velocity I c r := fun r => by
    rw [velocity_comp_mul_add (hc.mdifferentiable (by simp) _), one_smul, mul_zero, zero_add]
  have h0 : ∀ r : ℝ, c (1 * 0 + r) = c r := fun r => by rw [mul_zero, zero_add]
  obtain ⟨ρ, hρ, Q, h1, h2, h3, h4, h5, h6⟩ := exists_crossBox hE (hsh s) (hsh t)
    (by rw [h0, h0, h]) (by rwa [h0]) (by
      change LinearIndependent ℝ ![velocity I (fun x => c (1 * x + s)) 0,
        velocity I (fun x => c (1 * x + t)) 0]
      rwa [hd, hd]) (O := O) (by rwa [h0])
  have hQ0 : Q 0 = c s := by
    have := h5 0 (by simpa using hρ)
    rwa [h0] at this
  -- the rest of the curve stays away from a small box
  set K := c '' Icc (t + ρ / 2) (s + 1 - ρ / 2)
  have hK : IsClosed K := (isCompact_Icc.image hc.continuous).isClosed
  have hKs : c s ∉ K := by
    rintro ⟨r, hr, hrs⟩
    exact honly r ⟨by linarith [hr.1], by linarith [hr.2]⟩ hrs
  have hev : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), Q z ∉ K := by
    have hcont : ContinuousAt Q 0 := h1.continuousOn.continuousAt (ball_mem_nhds 0 hρ)
    exact hcont (hK.isOpen_compl.mem_nhds (by rwa [hQ0]))
  obtain ⟨δ, hδ, hδK⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set ε := min (min (ρ / 2) (δ / 2)) ((s + 1 - t) / 3)
  have e1 : ε ≤ ρ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have e2 : ε ≤ δ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have e3 : ε ≤ (s + 1 - t) / 3 := min_le_right _ _
  have hε : 0 < ε := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  have hb : ball (0 : ℝ × ℝ) (2 * ε) ⊆ ball 0 ρ := ball_subset_ball (by linarith)
  refine ⟨ε, Q, hε, by linarith, h1.mono hb, h2.mono hb, h3.mono_left hb, fun z hz => h4 z (hb hz),
    fun x hx => ?_, fun y hy => ?_, fun r hr z hz he => ?_⟩
  · rw [h5 x (by linarith), one_mul, add_comm]
  · rw [h6 y (by linarith), one_mul, add_comm]
  · have hzK := hδK z (closedBall_subset_ball (by linarith) hz)
    have hzρ : z ∈ ball (0 : ℝ × ℝ) ρ := closedBall_subset_ball (by linarith) hz
    have hz' : |z.1| ≤ ε ∧ |z.2| ≤ ε := by simpa [Prod.norm_def] using hz
    rcases lt_or_ge r (t + ρ / 2) with hr1 | hr1
    · have h7 := h6 (r - t) (by rw [abs_lt]; constructor <;> linarith [hr.1])
      rw [one_mul, sub_add_cancel, he] at h7
      have h8 := h2 (by simp [Prod.norm_def, abs_lt]; constructor <;> linarith [hr.1]) hzρ h7
      have h9 := hz'.2
      rw [← h8, abs_of_pos (by linarith [hr.1])] at h9
      linarith [hr.1]
    rcases lt_or_ge (s + 1 - ρ / 2) r with hr2 | hr2
    · have h7 := h5 (r - 1 - s) (by rw [abs_lt]; constructor <;> linarith [hr.2])
      rw [one_mul, sub_add_cancel, hper.sub_eq, he] at h7
      have h8 := h2 (by simp [Prod.norm_def, abs_lt]; constructor <;> linarith [hr.2]) hzρ h7
      have h9 := hz'.1
      rw [← h8, abs_of_neg (by linarith [hr.2])] at h9
      linarith [hr.2]
    · exact hzK (he ▸ mem_image_of_mem c ⟨hr1, hr2⟩)

/-- The turn in the box. -/
noncomputable def turnIn (Q : ℝ × ℝ → S) (ε w : ℝ) : S := Q (w - turn ε w, turn ε w)

/-- The *shortcut* of the closed curve `c` at the double point with the times `s < t`, with the
period `1`. -/
noncomputable def shortcut (c : ℝ → S) (s t ε : ℝ) (Q : ℝ × ℝ → S) (θ : ℝ) : S :=
  if (s + 1 - t) * Int.fract θ - ε ≤ ε then turnIn Q ε ((s + 1 - t) * Int.fract θ - ε)
  else c (t + ((s + 1 - t) * Int.fract θ - ε))

omit [TopologicalSpace S] in
/-- The shortcut has the period `1`. -/
theorem periodic_shortcut : Periodic (shortcut c s t ε Q) 1 := fun θ => by
  simp only [shortcut, Int.fract_add_one]

namespace IsCrossBox

variable {θ θ' w : ℝ}

/-- Before and after the turn the box shows the two branches of the curve. -/
theorem turnIn_eq (h : IsCrossBox I c s t ε O Q) (hw : |w| < 2 * ε) :
    (w ≤ -ε → turnIn Q ε w = c (s + w)) ∧ (ε ≤ w → turnIn Q ε w = c (t + w)) := by
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · rw [turnIn, turn_of_le h.pos h1, sub_zero, h.apply_left w hw]
  · rw [turnIn, turn_of_ge h.pos h1, sub_self, h.apply_right w hw]

/-- The points of the turn are in the box. -/
theorem turn_mem_closedBall (w : ℝ) :
    ((w - turn ε w, turn ε w) : ℝ × ℝ) ∈ closedBall (0 : ℝ × ℝ) |w| := by
  simp [Prod.norm_def, abs_turn_le]

/-- The shortcut near the double point. -/
theorem shortcut_eq_turnIn (h : IsCrossBox I c s t ε O Q) (hper : Periodic c 1) (n : ℤ)
    (hw : |(s + 1 - t) * (θ - n) - ε| < 2 * ε) :
    shortcut c s t ε Q θ = turnIn Q ε ((s + 1 - t) * (θ - n) - ε) := by
  have hε := h.pos
  have hT := h.le
  have hT0 : 0 < s + 1 - t := by linarith
  obtain ⟨hw1, hw2⟩ := abs_lt.1 hw
  have h1 : θ - n < 1 := by
    by_contra h'
    nlinarith [not_lt.1 h']
  rcases le_or_gt 0 (θ - n) with h0 | h0
  · have hf : Int.fract θ = θ - n := by
      rw [Int.fract_eq_iff]
      exact ⟨h0, h1, n, by ring⟩
    rw [shortcut, hf]
    split_ifs with hc
    · rfl
    · exact ((h.turnIn_eq hw).2 (not_le.1 hc).le).symm
  · have h2 : -1 < θ - n := by
      by_contra h'
      nlinarith [not_lt.1 h']
    have hf : Int.fract θ = θ - n + 1 := by
      rw [Int.fract_eq_iff]
      exact ⟨by linarith, by linarith, n - 1, by push_cast; ring⟩
    have h3 : (s + 1 - t) * (θ - n) < 0 := mul_neg_of_pos_of_neg hT0 h0
    rw [shortcut, hf, if_neg (by rw [not_le]; linarith), (h.turnIn_eq hw).1 (by linarith),
      show t + ((s + 1 - t) * (θ - n + 1) - ε) = s + ((s + 1 - t) * (θ - n) - ε) + 1 by ring, hper]

/-- The shortcut away from the double point. -/
theorem shortcut_eq_curve (h : IsCrossBox I c s t ε O Q) (n : ℤ)
    (hw : (s + 1 - t) * (θ - n) - ε ∈ Ioo ε (s + 1 - t - ε)) :
    shortcut c s t ε Q θ = c (t + ((s + 1 - t) * (θ - n) - ε)) := by
  have hε := h.pos
  have hT := h.le
  have hT0 : 0 < s + 1 - t := by linarith
  have hf : Int.fract θ = θ - n := by
    rw [Int.fract_eq_iff]
    refine ⟨?_, ?_, n, by ring⟩
    · by_contra h'
      nlinarith [not_le.1 h', hw.1]
    · by_contra h'
      nlinarith [not_lt.1 h', hw.2]
  rw [shortcut, hf, if_neg (not_le.2 hw.1)]

/-- Near every time the shortcut is the turn in the box or a part of the curve. -/
theorem eventuallyEq_shortcut (h : IsCrossBox I c s t ε O Q) (hper : Periodic c 1) (θ : ℝ) :
    (|(s + 1 - t) * Int.fract θ - ε| ≤ ε ∧ shortcut c s t ε Q =ᶠ[𝓝 θ]
      fun θ' => turnIn Q ε ((s + 1 - t) * θ' + (-(s + 1 - t) * ⌊θ⌋ - ε))) ∨
    (s + 1 - t) * Int.fract θ - ε ∈ Ioo ε (s + 1 - t - ε) ∧ shortcut c s t ε Q =ᶠ[𝓝 θ]
      fun θ' => c ((s + 1 - t) * θ' + (t - (s + 1 - t) * ⌊θ⌋ - ε)) := by
  have hε := h.pos
  have hT := h.le
  have hT0 : 0 < s + 1 - t := by linarith
  have h0 := Int.fract_nonneg θ
  have h1 := Int.fract_lt_one θ
  have hcont : Continuous fun θ' : ℝ => (s + 1 - t) * (θ' - ⌊θ⌋) - ε := by fun_prop
  rcases le_or_gt ((s + 1 - t) * Int.fract θ - ε) ε with h2 | h2
  · have h3 : |(s + 1 - t) * Int.fract θ - ε| ≤ ε := abs_le.2 ⟨by nlinarith, h2⟩
    refine Or.inl ⟨h3, ?_⟩
    have h4 : ∀ᶠ θ' in 𝓝 θ, |(s + 1 - t) * (θ' - ⌊θ⌋) - ε| < 2 * ε :=
      (hcont.abs.tendsto θ).eventually (gt_mem_nhds (by rw [Int.self_sub_floor]; linarith))
    filter_upwards [h4] with θ' hθ'
    rw [h.shortcut_eq_turnIn hper _ hθ']
    congr 1
    ring
  · have h3 : (s + 1 - t) * Int.fract θ - ε ∈ Ioo ε (s + 1 - t - ε) := ⟨h2, by nlinarith⟩
    refine Or.inr ⟨h3, ?_⟩
    have h4 : ∀ᶠ θ' in 𝓝 θ, (s + 1 - t) * (θ' - ⌊θ⌋) - ε ∈ Ioo ε (s + 1 - t - ε) :=
      (hcont.tendsto θ).eventually (isOpen_Ioo.mem_nhds (by rwa [Int.self_sub_floor]))
    filter_upwards [h4] with θ' hθ'
    rw [h.shortcut_eq_curve _ hθ']
    congr 1
    ring

/-- The turn in the box is smooth with nonzero velocity. -/
theorem contMDiffAt_turnIn (h : IsCrossBox I c s t ε O Q) {w : ℝ} (hw : |w| < 2 * ε) :
    ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (turnIn Q ε) w ∧
      velocity I (turnIn Q ε) w ≠ 0 := by
  have hz : ((w - turn ε w, turn ε w) : ℝ × ℝ) ∈ ball (0 : ℝ × ℝ) (2 * ε) :=
    closedBall_subset_ball hw (turn_mem_closedBall w)
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ Q (w - turn ε w, turn ε w) :=
    h.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds hz)
  have h2 : ContDiff ℝ ∞ fun w => ((w - turn ε w, turn ε w) : ℝ × ℝ) :=
    (contDiff_id.sub contDiff_turn).prodMk contDiff_turn
  refine ⟨h1.comp w h2.contDiffAt.contMDiffAt, fun h0 => ?_⟩
  have h3 : HasDerivAt (turn ε) (deriv (turn ε) w) w :=
    (contDiff_turn.differentiable (by simp) w).hasDerivAt
  have h4 : HasDerivAt (fun w => ((w - turn ε w, turn ε w) : ℝ × ℝ))
      (1 - deriv (turn ε) w, deriv (turn ε) w) w := ((hasDerivAt_id w).sub h3).prodMk h3
  have h5 := (h1.mdifferentiableAt (by simp)).hasMFDerivAt.comp w h4.hasFDerivAt.hasMFDerivAt
  set L : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I Q (w - turn ε w, turn ε w)
  have h6 : velocity I (turnIn Q ε) w = L (1 - deriv (turn ε) w, deriv (turn ε) w) := by
    change (mfderiv 𝓘(ℝ, ℝ) I (Q ∘ fun w => ((w - turn ε w, turn ε w) : ℝ × ℝ)) w (1 : ℝ) : E) = _
    rw [h5.mfderiv]
    change L ((ContinuousLinearMap.toSpanSingleton ℝ _) (1 : ℝ)) = _
    simp
  have h7 : Injective L := h.injective_mfderiv _ hz
  have h8 := h7 ((h6.symm.trans h0).trans (map_zero L).symm)
  have h9 := congrArg Prod.fst h8
  rw [(Prod.mk.inj h8).2] at h9
  simp at h9

/-- The velocity of the shortcut away from the double point. -/
theorem velocity_shortcut (h : IsCrossBox I c s t ε O Q) (hper : Periodic c 1)
    (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) (hθ : (s + 1 - t) * Int.fract θ - ε ∈ Ioo ε (s + 1 - t - ε)) :
    velocity I (shortcut c s t ε Q) θ =
      (s + 1 - t) • velocity I c (t + ((s + 1 - t) * Int.fract θ - ε)) := by
  obtain ⟨h1, -⟩ | ⟨-, h1⟩ := h.eventuallyEq_shortcut hper θ
  · linarith [(abs_le.1 h1).2, hθ.1]
  · rw [velocity_congr h1, velocity_comp_mul_add (hc.mdifferentiable (by simp) _)]
    congr 2
    rw [← Int.self_sub_floor]
    ring

/-- The shortcut is a smooth curve with nonzero velocity. -/
theorem contMDiffAt_shortcut (h : IsCrossBox I c s t ε O Q) (hper : Periodic c 1)
    (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) (hc0 : ∀ r, velocity I c r ≠ 0) (θ : ℝ) :
    ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (shortcut c s t ε Q) θ ∧ velocity I (shortcut c s t ε Q) θ ≠ 0 := by
  have hε := h.pos
  have hT := h.le
  have hT0 : s + 1 - t ≠ 0 := by linarith
  have haff : ∀ b : ℝ, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun θ' : ℝ => (s + 1 - t) * θ' + b := fun b =>
    contMDiff_iff_contDiff.2 ((contDiff_const.mul contDiff_id).add contDiff_const)
  obtain ⟨h1, h2⟩ | ⟨-, h2⟩ := h.eventuallyEq_shortcut hper θ
  · have h3 : (s + 1 - t) * θ + (-(s + 1 - t) * ⌊θ⌋ - ε) = (s + 1 - t) * Int.fract θ - ε := by
      rw [← Int.self_sub_floor]
      ring
    have h4 := h.contMDiffAt_turnIn (w := (s + 1 - t) * θ + (-(s + 1 - t) * ⌊θ⌋ - ε))
      (by rw [h3]; linarith)
    have h5 := h4.1.comp θ (haff _ θ)
    refine ⟨h5.congr_of_eventuallyEq h2, ?_⟩
    rw [velocity_congr h2, velocity_comp_mul_add (h4.1.mdifferentiableAt (by simp))]
    exact smul_ne_zero hT0 h4.2
  · have h5 := (hc _).comp θ (haff (t - (s + 1 - t) * ⌊θ⌋ - ε) θ)
    refine ⟨h5.congr_of_eventuallyEq h2, ?_⟩
    rw [velocity_congr h2, velocity_comp_mul_add (hc.mdifferentiable (by simp) _)]
    exact smul_ne_zero hT0 (hc0 _)

/-- The points of the shortcut are in the box or on the curve. -/
theorem shortcut_mem (h : IsCrossBox I c s t ε O Q) (hper : Periodic c 1) (θ : ℝ) :
    shortcut c s t ε Q θ ∈ O ∪ range c := by
  have hε := h.pos
  obtain ⟨h1, h2⟩ | ⟨-, h2⟩ := h.eventuallyEq_shortcut hper θ
  · rw [h2.eq_of_nhds]
    refine Or.inl (h.mapsTo (closedBall_subset_ball ?_ (turn_mem_closedBall _)))
    rw [show (s + 1 - t) * θ + (-(s + 1 - t) * ⌊θ⌋ - ε) = (s + 1 - t) * Int.fract θ - ε by
      rw [← Int.self_sub_floor]
      ring]
    linarith
  · rw [h2.eq_of_nhds]
    exact Or.inr (mem_range_self _)

/-- The double points of the shortcut are on the part of the curve that is left over. -/
theorem eq_or_mem_of_shortcut_eq (h : IsCrossBox I c s t ε O Q) (hper : Periodic c 1)
    (hθ : θ ∈ Ico (0 : ℝ) 1) (hθ' : θ' ∈ Ico (0 : ℝ) 1)
    (he : shortcut c s t ε Q θ = shortcut c s t ε Q θ') :
    θ = θ' ∨ (s + 1 - t) * θ - ε ∈ Ioo ε (s + 1 - t - ε) ∧
      (s + 1 - t) * θ' - ε ∈ Ioo ε (s + 1 - t - ε) := by
  have hε := h.pos
  have hT := h.le
  have hT0 : 0 < s + 1 - t := by linarith
  -- the two kinds of points
  have key : ∀ x ∈ Ico (0 : ℝ) 1,
      (|(s + 1 - t) * x - ε| ≤ ε ∧ shortcut c s t ε Q x = turnIn Q ε ((s + 1 - t) * x - ε)) ∨
      (s + 1 - t) * x - ε ∈ Ioo ε (s + 1 - t - ε) ∧
        shortcut c s t ε Q x = c (t + ((s + 1 - t) * x - ε)) := fun x hx => by
    have hf : ⌊x⌋ = 0 := Int.floor_eq_zero_iff.2 hx
    have hf' : Int.fract x = x := Int.fract_eq_self.2 hx
    obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := h.eventuallyEq_shortcut hper x
    · rw [hf'] at h1
      refine Or.inl ⟨h1, h2.eq_of_nhds.trans ?_⟩
      rw [hf]
      congr 1
      push_cast
      ring
    · rw [hf'] at h1
      refine Or.inr ⟨h1, h2.eq_of_nhds.trans ?_⟩
      rw [hf]
      congr 1
      push_cast
      ring
  have hne : ∀ w w' : ℝ, |w| ≤ ε → w' ∈ Ioo ε (s + 1 - t - ε) → turnIn Q ε w ≠ c (t + w') :=
    fun w w' hw hw' he => h.apply_ne (t + w') ⟨by linarith [hw'.1], by linarith [hw'.2]⟩ _
      (closedBall_subset_closedBall hw (turn_mem_closedBall w)) he.symm
  obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := key θ hθ <;> obtain ⟨h3, h4⟩ | ⟨h3, h4⟩ := key θ' hθ' <;>
    rw [h2, h4] at he
  · have hz : ∀ {w : ℝ}, |w| ≤ ε → ((w - turn ε w, turn ε w) : ℝ × ℝ) ∈ ball (0 : ℝ × ℝ) (2 * ε) :=
      fun hw => closedBall_subset_ball (by linarith) (turn_mem_closedBall _)
    have h5 := Prod.mk.inj (h.injOn (hz h1) (hz h3) he)
    have h6 : (s + 1 - t) * θ = (s + 1 - t) * θ' := by linarith [h5.1, h5.2]
    exact Or.inl (mul_left_cancel₀ hT0.ne' h6)
  · exact absurd he (hne _ _ h1 h3)
  · exact absurd he.symm (hne _ _ h3 h1)
  · exact Or.inr ⟨h1, h3⟩

end IsCrossBox

end FurtherNotions.Bracelet
