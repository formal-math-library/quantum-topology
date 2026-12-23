/-
The stabilisation of a Legendrian link by a small zigzag in its front.
-/
import Canon.Diagram.Plane
import Canon.Knot.Basic
import Canon.Lemmas.Analysis.EuclideanDeriv
import Canon.Lemmas.FurtherTheory.Legendrian.Zigzag
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Set.Card
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Stabilisation of a Legendrian link

At a parameter `t₀` of the component `i` at which the front is a single arc with `x' ≠ 0` the link
is changed on `[t₀ - r, t₀ + r]` only: the parameter runs along the folded line of
`FurtherTheory.Legendrian.fold` and a small multiple of the zigzag is added.  The new link is
smoothly isotopic to the old one, is Legendrian if that one is, its front has two more cusps and
the same crossings.

Everything here is stated through the coordinates of the link, the front being `t ↦ (x, z)`.
-/

namespace FurtherTheory.Legendrian

open scoped Manifold ContDiff Topology
open Real Set Filter Diagram

noncomputable section

variable {n : ℕ}

/-- The parameter `t` of component `j` lies on the arc `[t₀ - r, t₀ + r]` of component `i`. -/
def OnArc (i : Fin n) (t₀ r : ℝ) (j : Fin n) (t : ℝ) : Prop :=
  j = i ∧ ∃ k : ℤ, |t - k * (2 * π) - t₀| ≤ r

/-- A place for a zigzag of height `d`: `x' ≠ 0` on the arc, and the front of every stage of the
zigzag meets the front of the link only on the arc. -/
structure IsSite (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) (t₀ r d : ℝ) :
    Prop where
  pos : 0 < r
  lt_one : r < 1
  height_ne : d ≠ 0
  regular : ∀ t, |t - t₀| ≤ r → deriv (L i) t 0 ≠ 0
  apart : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, |s| ≤ 1 → ∀ j t,
    L j t 0 = L i (t₀ + r * blend u s) 0 →
    L j t 2 = L i (t₀ + r * blend u s) 2 + d * height u s → OnArc i t₀ r j t

variable (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) (t₀ r d : ℝ)

/-- A coordinate of a component is differentiable, with the coordinate of the velocity as
derivative. -/
theorem hasDerivAt_coord (j : Fin n) (c : Fin 3) (t : ℝ) :
    HasDerivAt (fun x => L j x c) (deriv (L j) t c) t :=
  (EuclideanSpace.proj c : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
    ((L.contDiff j).differentiable (by simp) t).hasDerivAt

/-- A coordinate of a component is smooth. -/
theorem contDiff_coord (j : Fin n) (c : Fin 3) : ContDiff ℝ ∞ fun t => L j t c :=
  contDiff_euclidean.1 (L.contDiff j) c

/-- A coordinate of the velocity of a component is smooth. -/
theorem contDiff_deriv_coord (j : Fin n) (c : Fin 3) : ContDiff ℝ ∞ fun t => deriv (L j) t c :=
  contDiff_euclidean.1 (contDiff_infty_iff_deriv.1 (L.contDiff j)).2 c

/-- A component and its velocity are unchanged by whole turns. -/
theorem periodic_apply (j : Fin n) (t : ℝ) (k : ℤ) :
    L j (t - k * (2 * π)) = L j t ∧ deriv (L j) (t - k * (2 * π)) = deriv (L j) t := by
  refine ⟨(L.periodic j).sub_int_mul_eq k, ?_⟩
  have h : (fun x => L j (x - k * (2 * π))) = L j :=
    funext fun x => (L.periodic j).sub_int_mul_eq k
  rw [← deriv_comp_sub_const, h]

/-- The change of slope on the arc. -/
def lift (t : ℝ) : ℝ :=
  d * slope ((t - t₀) / r) / (r * deriv (L i) (t₀ + r * fold ((t - t₀) / r)) 0)

/-- The arc at stage `u`, for parameters near `t₀`. -/
def arc (u t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[L i (t₀ + r * blend u ((t - t₀) / r)) 0,
    L i (t₀ + r * blend u ((t - t₀) / r)) 1 + u * lift L i t₀ r d t,
    L i (t₀ + r * blend u ((t - t₀) / r)) 2 + d * height u ((t - t₀) / r)]

/-- The components at stage `u`. -/
def stageCurve (u : ℝ) (j : Fin n) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  if j = i then arc L i t₀ r d u (toIcoMod two_pi_pos (t₀ - π) t) else L j t

variable {L i t₀ r d}

/-- The scaled parameter lies in `[-1, 1]` exactly on the arc. -/
theorem abs_scale_le (h : 0 < r) (t : ℝ) : |(t - t₀) / r| ≤ 1 ↔ |t - t₀| ≤ r := by
  rw [abs_div, abs_of_pos h, div_le_one h]

/-- Two turns of the same parameter are never both within reach of `t₀`. -/
theorem turn_unique {t : ℝ} {k m : ℤ} (hk : |t - k * (2 * π) - t₀| ≤ r)
    (hm : |t - m * (2 * π) - t₀| < 2 * π - r) : k = m := by
  by_contra hne
  have h1 : (1 : ℝ) ≤ |((m - k : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.2 (Ne.symm hne))
  have h2 : |((m - k : ℤ) : ℝ) * (2 * π)| < 2 * π := by
    have := abs_sub (t - k * (2 * π) - t₀) (t - m * (2 * π) - t₀)
    push_cast
    rw [show ((m : ℝ) - k) * (2 * π) = t - k * (2 * π) - t₀ - (t - m * (2 * π) - t₀) by ring]
    linarith
  rw [abs_mul, abs_of_pos two_pi_pos] at h2
  nlinarith [two_pi_pos]

/-- The representative of a parameter in the turn about `t₀`. -/
theorem exists_turn (t₀ t : ℝ) :
    ∃ k : ℤ, toIcoMod two_pi_pos (t₀ - π) t = t - k * (2 * π) ∧ |t - k * (2 * π) - t₀| ≤ π := by
  refine ⟨toIcoDiv two_pi_pos (t₀ - π) t, ?_⟩
  have h : toIcoMod two_pi_pos (t₀ - π) t =
      t - (toIcoDiv two_pi_pos (t₀ - π) t : ℝ) * (2 * π) := by
    rw [toIcoMod, zsmul_eq_mul]
  have h' := toIcoMod_mem_Ico two_pi_pos (t₀ - π) t
  rw [h] at h'
  exact ⟨h, abs_le.2 ⟨by linarith [h'.1], by linarith [h'.2]⟩⟩

/-- Off the arc the slope is not changed. -/
theorem lift_eq_zero (h : IsSite L i t₀ r d) {t : ℝ} (ht : r < |t - t₀|) :
    lift L i t₀ r d t = 0 := by
  rw [lift, slope_of_one_lt (not_le.1 fun e => absurd ((abs_scale_le h.pos t).1 e) (not_le.2 ht))]
  simp

/-- Off the arc every stage is the link. -/
theorem arc_of_lt (h : IsSite L i t₀ r d) (u : ℝ) {t : ℝ} (ht : r < |t - t₀|) :
    arc L i t₀ r d u t = L i t := by
  have hs : 1 ≤ |(t - t₀) / r| := by
    rw [abs_div, abs_of_pos h.pos, le_div_iff₀ h.pos, one_mul]; exact ht.le
  obtain ⟨hb, hh⟩ := blend_of_one_le u hs
  have e : t₀ + r * ((t - t₀) / r) = t := by
    rw [mul_div_cancel₀ _ h.pos.ne']; ring
  ext c
  fin_cases c <;> simp [arc, hb, hh, e, lift_eq_zero h ht]

/-- A component at stage `u` agrees with the arc wherever no other turn reaches the arc. -/
theorem stageCurve_eq_arc (h : IsSite L i t₀ r d) (u : ℝ) {t : ℝ} {k : ℤ}
    (hk : |t - k * (2 * π) - t₀| < 2 * π - r) :
    stageCurve L i t₀ r d u i t = arc L i t₀ r d u (t - k * (2 * π)) := by
  obtain ⟨m, hm, hm'⟩ := exists_turn t₀ t
  rw [stageCurve, if_pos rfl, hm]
  rcases eq_or_ne m k with rfl | hne
  · rfl
  · have hlt : |t - m * (2 * π) - t₀| < 2 * π - r := by linarith [h.lt_one, pi_gt_three]
    rw [arc_of_lt h u (not_le.1 fun e => hne (turn_unique e hk)),
      arc_of_lt h u (not_le.1 fun e => hne.symm (turn_unique e hlt)),
      (periodic_apply L i t m).1, (periodic_apply L i t k).1]

/-- Near every parameter the stages are given by the arc, shifted by whole turns. -/
theorem exists_eventually_eq_arc (h : IsSite L i t₀ r d) (t : ℝ) :
    ∃ k : ℤ, |t - k * (2 * π) - t₀| ≤ π ∧
      ∀ᶠ x in 𝓝 t, ∀ u, stageCurve L i t₀ r d u i x = arc L i t₀ r d u (x - k * (2 * π)) := by
  obtain ⟨k, -, hk⟩ := exists_turn t₀ t
  refine ⟨k, hk, ?_⟩
  have ho : IsOpen {x : ℝ | |x - k * (2 * π) - t₀| < 2 * π - r} :=
    isOpen_lt (continuous_abs.comp ((continuous_id.sub continuous_const).sub continuous_const))
      continuous_const
  filter_upwards [ho.mem_nhds (show |t - k * (2 * π) - t₀| < 2 * π - r by
    linarith [h.lt_one, pi_gt_three])] with x hx u
  exact stageCurve_eq_arc h u hx

/-- The change of slope is smooth. -/
theorem contDiff_lift (h : IsSite L i t₀ r d) : ContDiff ℝ ∞ (lift L i t₀ r d) := by
  have hs : ContDiff ℝ ∞ fun t => (t - t₀) / r := (contDiff_id.sub contDiff_const).div_const _
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  rcases le_or_gt |t - t₀| r with ht | ht
  · refine ((contDiff_const.mul (contDiff_slope.comp hs)).contDiffAt).div
      (contDiff_const.mul ((contDiff_deriv_coord L i 0).comp
        (contDiff_const.add (contDiff_const.mul (contDiff_fold.comp hs))))).contDiffAt
      (mul_ne_zero h.pos.ne' (h.regular _ ?_))
    have := (abs_fold_le ((t - t₀) / r)).trans ((abs_scale_le h.pos t).2 ht)
    rw [add_sub_cancel_left, abs_mul, abs_of_pos h.pos]
    exact mul_le_of_le_one_right h.pos.le this
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const
      (continuous_abs.comp (continuous_id.sub continuous_const))).mem_nhds ht] with x hx
    exact lift_eq_zero h hx

/-- The arc is smooth in the stage and the parameter together. -/
theorem contDiff_arc (h : IsSite L i t₀ r d) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => arc L i t₀ r d p.1 p.2 := by
  have hp : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, (p.2 - t₀) / r) :=
    contDiff_fst.prodMk ((contDiff_snd.sub contDiff_const).div_const _)
  have hθ : ContDiff ℝ ∞ fun p : ℝ × ℝ => t₀ + r * blend p.1 ((p.2 - t₀) / r) :=
    contDiff_const.add (contDiff_const.mul (contDiff_blend.comp hp))
  rw [contDiff_euclidean]
  intro c
  fin_cases c
  · exact (contDiff_coord L i 0).comp hθ
  · exact ((contDiff_coord L i 1).comp hθ).add
      (contDiff_fst.mul ((contDiff_lift h).comp contDiff_snd))
  · exact ((contDiff_coord L i 2).comp hθ).add
      (contDiff_const.mul (contDiff_height.comp hp))

/-- Every component is smooth in the stage and the parameter together. -/
theorem contDiff_stageCurve (h : IsSite L i t₀ r d) (j : Fin n) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => stageCurve L i t₀ r d p.1 j p.2 := by
  rcases eq_or_ne j i with rfl | hj
  · refine contDiff_iff_contDiffAt.2 fun p => ?_
    obtain ⟨k, -, hk⟩ := exists_eventually_eq_arc h p.2
    refine ((contDiff_arc h).comp
      (contDiff_fst.prodMk
        (contDiff_snd.sub (contDiff_const (c := k * (2 * π)))))).contDiffAt.congr_of_eventuallyEq
        (f₁ := fun p : ℝ × ℝ => stageCurve L j t₀ r d p.1 j p.2) ?_
    filter_upwards [continuous_snd.continuousAt.eventually hk] with q hq
    exact hq q.1
  · rw [show (fun p : ℝ × ℝ => stageCurve L i t₀ r d p.1 j p.2) = fun p => L j p.2 from
      funext fun p => if_neg hj]
    exact (L.contDiff j).comp contDiff_snd

/-- The components of each stage close up. -/
theorem periodic_stageCurve (u : ℝ) (j : Fin n) :
    Function.Periodic (stageCurve L i t₀ r d u j) (2 * π) := fun t => by
  unfold stageCurve
  split
  · rw [toIcoMod_add_right]
  · exact L.periodic j t

/-- The velocity of the arc. -/
theorem deriv_arc (h : IsSite L i t₀ r d) (u t : ℝ) :
    let s := (t - t₀) / r
    deriv (arc L i t₀ r d u) t 0 =
        deriv (L i) (t₀ + r * blend u s) 0 * (1 + u * (dFold s - 1)) ∧
      deriv (arc L i t₀ r d u) t 1 =
        deriv (L i) (t₀ + r * blend u s) 1 * (1 + u * (dFold s - 1)) +
          u * deriv (lift L i t₀ r d) t ∧
      deriv (arc L i t₀ r d u) t 2 =
        deriv (L i) (t₀ + r * blend u s) 2 * (1 + u * (dFold s - 1)) +
          d * (u * (dFold s ^ 2 - deriv levelling (blend u s) * (1 + u * (dFold s - 1)))) / r := by
  intro s
  have hs : HasDerivAt (fun x => (x - t₀) / r) (1 / r) t :=
    ((hasDerivAt_id t).sub_const t₀).div_const r
  have hθ : HasDerivAt (fun x => t₀ + r * blend u ((x - t₀) / r)) (1 + u * (dFold s - 1)) t :=
    ((((hasDerivAt_blend u ((t - t₀) / r)).comp (h := fun x => (x - t₀) / r) t hs).const_mul
      r).const_add t₀).congr_deriv (by
      simp only [s]
      field_simp [h.pos.ne'])
  have hd : DifferentiableAt ℝ (arc L i t₀ r d u) t :=
    (((contDiff_arc h).comp ((contDiff_const (c := u)).prodMk contDiff_id)).differentiable
      (by simp)) t
  refine ⟨?_, ?_, ?_⟩ <;> rw [deriv_euclidean_apply hd]
  · exact ((hasDerivAt_coord L i 0 _).comp t hθ).deriv
  · have hl := ((contDiff_lift h).differentiable (by simp) t).hasDerivAt
    exact (((hasDerivAt_coord L i 1 _).comp t hθ).add (hl.const_mul u)).deriv
  · exact ((((hasDerivAt_coord L i 2 _).comp t hθ).add
      (((hasDerivAt_height u s).comp (h := fun x => (x - t₀) / r) t hs).const_mul d)).congr_deriv
        (by ring)).deriv

/-- The velocity of a stage is that of its arc. -/
theorem exists_deriv_stageCurve (h : IsSite L i t₀ r d) (t : ℝ) :
    ∃ k : ℤ, |t - k * (2 * π) - t₀| ≤ π ∧ ∀ u,
      stageCurve L i t₀ r d u i t = arc L i t₀ r d u (t - k * (2 * π)) ∧
      stageCurve L i t₀ r d u i =ᶠ[𝓝 t] (fun x => arc L i t₀ r d u (x - k * (2 * π))) ∧
      deriv (stageCurve L i t₀ r d u i) t = deriv (arc L i t₀ r d u) (t - k * (2 * π)) := by
  obtain ⟨k, hk, he⟩ := exists_eventually_eq_arc h t
  refine ⟨k, hk, fun u => ⟨he.self_of_nhds u, ?_, ?_⟩⟩
  · filter_upwards [he] with x hx using hx u
  · have : stageCurve L i t₀ r d u i =ᶠ[𝓝 t] fun x => arc L i t₀ r d u (x - k * (2 * π)) := by
      filter_upwards [he] with x hx using hx u
    rw [this.deriv_eq, deriv_comp_sub_const]

/-- Off the arc a stage and its velocity are those of the link. -/
theorem stageCurve_of_not_onArc (h : IsSite L i t₀ r d) (u : ℝ) {j : Fin n} {t : ℝ}
    (ho : ¬ OnArc i t₀ r j t) :
    stageCurve L i t₀ r d u j t = L j t ∧
      deriv (stageCurve L i t₀ r d u j) t = deriv (L j) t := by
  rcases eq_or_ne j i with rfl | hj
  · obtain ⟨k, -, hk⟩ := exists_deriv_stageCurve h t
    obtain ⟨hv, -, hd⟩ := hk u
    have hlt : r < |t - k * (2 * π) - t₀| := not_le.1 fun e => ho ⟨rfl, k, e⟩
    have he : arc L j t₀ r d u =ᶠ[𝓝 (t - k * (2 * π))] L j := by
      filter_upwards [(isOpen_lt continuous_const
        (continuous_abs.comp (continuous_id.sub continuous_const))).mem_nhds hlt] with x hx
      exact arc_of_lt h u hx
    rw [hv, hd, arc_of_lt h u hlt, he.deriv_eq]
    exact periodic_apply L j t k
  · have he : stageCurve L i t₀ r d u j = L j := funext fun x => if_neg hj
    rw [he]
    exact ⟨rfl, rfl⟩

/-- Stage `0` is the link. -/
theorem stageCurve_zero (h : IsSite L i t₀ r d) (j : Fin n) (t : ℝ) :
    stageCurve L i t₀ r d 0 j t = L j t := by
  rcases eq_or_ne j i with rfl | hj
  · obtain ⟨k, -, hk⟩ := exists_deriv_stageCurve h t
    rw [(hk 0).1, ← (periodic_apply L j t k).1]
    have e : ∀ x, t₀ + r * ((x - t₀) / r) = x := fun x => by
      rw [mul_div_cancel₀ _ h.pos.ne']; ring
    ext c
    fin_cases c <;> simp [arc, blend, height, e]
  · exact if_neg hj

/-- On the arc `x` takes no value twice. -/
theorem eq_of_apply_zero_eq (h : IsSite L i t₀ r d) {a b : ℝ} (ha : |a - t₀| ≤ r)
    (hb : |b - t₀| ≤ r) (e : L i a 0 = L i b 0) : a = b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this hb ha e.symm (le_of_not_ge hab)).symm
  by_contra hne
  obtain ⟨c, hc, hc'⟩ := exists_deriv_eq_zero (lt_of_le_of_ne hab hne)
    (contDiff_coord L i 0).continuous.continuousOn e
  rw [(hasDerivAt_coord L i 0 c).deriv] at hc'
  rw [abs_le] at ha hb
  exact h.regular c (abs_le.2 ⟨by linarith [hc.1], by linarith [hc.2]⟩) hc'

/-- The parameter reached on the arc at stage `u` stays on the arc. -/
theorem abs_reach_le (h : IsSite L i t₀ r d) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {s : ℝ}
    (hs : |s| ≤ 1) : |t₀ + r * blend u s - t₀| ≤ r := by
  rw [add_sub_cancel_left, abs_mul, abs_of_pos h.pos]
  exact mul_le_of_le_one_right h.pos.le ((abs_blend_le hu s).trans hs)

/-- The front of a stage has no double point on the arc. -/
theorem sameParam_of_onArc (h : IsSite L i t₀ r d) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    {j l : Fin n} {a b : ℝ}
    (h0 : stageCurve L i t₀ r d u j a 0 = stageCurve L i t₀ r d u l b 0)
    (h2 : stageCurve L i t₀ r d u j a 2 = stageCurve L i t₀ r d u l b 2)
    (hon : OnArc i t₀ r j a) : SameParam j l a b := by
  obtain ⟨rfl, k, hk⟩ := hon
  have hp : ∀ {x : ℝ}, |x| ≤ r → |x| < 2 * π - r := fun hx => by
    linarith [h.lt_one, pi_gt_three]
  rw [stageCurve_eq_arc h u (hp hk)] at h0 h2
  by_cases hb : OnArc j t₀ r l b
  · obtain ⟨rfl, m, hm⟩ := hb
    rw [stageCurve_eq_arc h u (hp hm)] at h0 h2
    simp [arc] at h0 h2
    have hs := (abs_scale_le h.pos _).2 hk
    have hs' := (abs_scale_le h.pos _).2 hm
    have e := eq_of_apply_zero_eq h (abs_reach_le h hu hs) (abs_reach_le h hu hs') h0
    rw [e, add_right_inj] at h2
    have e' := eq_of_blend_eq (mul_left_cancel₀ h.pos.ne' (add_left_cancel e))
      (mul_left_cancel₀ h.height_ne h2)
    rw [div_left_inj' h.pos.ne', sub_left_inj] at e'
    exact ⟨rfl, k - m, by push_cast; linarith⟩
  · rw [(stageCurve_of_not_onArc h u hb).1] at h0 h2
    simp [arc] at h0 h2
    exact absurd (h.apart u hu _ ((abs_scale_le h.pos _).2 hk) l b h0.symm h2.symm) hb

/-- The front of the link itself has no double point on the arc. -/
theorem sameParam_of_front (h : IsSite L i t₀ r d) {j l : Fin n} {a b : ℝ}
    (h0 : L j a 0 = L l b 0) (h2 : L j a 2 = L l b 2) (hon : OnArc i t₀ r j a) :
    SameParam j l a b :=
  sameParam_of_onArc h (left_mem_Icc.2 zero_le_one) (by simp [stageCurve_zero h, h0])
    (by simp [stageCurve_zero h, h2]) hon

/-- A double point of the front of a stage is a double point of the front of the link, off the
arc. -/
theorem front_double (h : IsSite L i t₀ r d) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {j l : Fin n}
    {a b : ℝ} (h0 : stageCurve L i t₀ r d u j a 0 = stageCurve L i t₀ r d u l b 0)
    (h2 : stageCurve L i t₀ r d u j a 2 = stageCurve L i t₀ r d u l b 2)
    (hne : ¬ SameParam j l a b) : ¬ OnArc i t₀ r j a ∧ ¬ OnArc i t₀ r l b := by
  refine ⟨fun hon => hne (sameParam_of_onArc h hu h0 h2 hon), fun hon => hne ?_⟩
  obtain ⟨rfl, k, hk⟩ := sameParam_of_onArc h hu h0.symm h2.symm hon
  exact ⟨rfl, -k, by push_cast; linarith⟩

/-- At a turn of the arc the slope moves on. -/
theorem deriv_lift_ne_zero (h : IsSite L i t₀ r d) {t : ℝ} (ht : |t - t₀| ≤ r)
    (h0 : dFold ((t - t₀) / r) = 0) : deriv (lift L i t₀ r d) t ≠ 0 := by
  have hs : HasDerivAt (fun x => (x - t₀) / r) (1 / r) t :=
    ((hasDerivAt_id t).sub_const t₀).div_const r
  have hθ : HasDerivAt (fun x => t₀ + r * fold ((x - t₀) / r)) 0 t :=
    ((((hasDerivAt_fold _).comp t hs).const_mul r).const_add t₀).congr_deriv (by simp [h0])
  have hne : r * deriv (L i) (t₀ + r * fold ((t - t₀) / r)) 0 ≠ 0 := by
    refine mul_ne_zero h.pos.ne' (h.regular _ ?_)
    have := abs_reach_le h (right_mem_Icc.2 zero_le_one) ((abs_scale_le h.pos t).2 ht)
    rwa [(blend_ends _).2] at this
  have hx : HasDerivAt (fun x => r * deriv (L i) (t₀ + r * fold ((x - t₀) / r)) 0) 0 t :=
    ((((contDiff_deriv_coord L i 0).differentiable (by simp) _).hasDerivAt.comp t hθ).const_mul
      r).congr_deriv (by ring)
  have hn := ((contDiff_slope.differentiable (by simp) _).hasDerivAt.comp t hs).const_mul d
  have he : deriv (lift L i t₀ r d) t = _ := (hn.div hx hne).deriv
  rw [he, deriv_slope_of_dFold_eq_zero h0, mul_zero, sub_zero]
  obtain ⟨-, -, -, -, hsimple⟩ := exists_dFold_eq_zero_iff
  exact div_ne_zero (mul_ne_zero (mul_ne_zero h.height_ne
    (mul_ne_zero (hsimple _ h0) (one_div_ne_zero h.pos.ne'))) hne) (pow_ne_zero 2 hne)

/-- Each stage is immersed. -/
theorem deriv_stageCurve_ne_zero (h : IsSite L i t₀ r d) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (j : Fin n) (t : ℝ) : deriv (stageCurve L i t₀ r d u j) t ≠ 0 := by
  by_cases ho : OnArc i t₀ r j t
  · obtain ⟨rfl, m, hm⟩ := ho
    obtain ⟨k, hkπ, hk⟩ := exists_deriv_stageCurve h t
    obtain rfl : m = k := turn_unique hm (by linarith [h.lt_one, pi_gt_three])
    rw [(hk u).2.2]
    intro hz
    obtain ⟨e0, e1, e2⟩ := deriv_arc h u (t - m * (2 * π))
    rw [hz] at e0 e1 e2
    simp only [PiLp.zero_apply] at e0 e1 e2
    have hsl := (abs_scale_le h.pos _).2 hm
    have hb := (mul_eq_zero.1 e0.symm).resolve_left (h.regular _ (abs_reach_le h hu hsl))
    rw [hb, mul_zero, zero_add] at e1 e2
    rcases eq_or_ne u 1 with rfl | hu1
    · exact deriv_lift_ne_zero h hm (by linarith) (by linarith)
    · exact div_ne_zero (mul_ne_zero h.height_ne (height_deriv_ne_zero hb hu1)) h.pos.ne'
        (by rw [hb]; exact e2.symm)
  · rw [(stageCurve_of_not_onArc h u ho).2]
    exact L.deriv_ne_zero j t

/-- The link at stage `u` of the stabilisation. -/
def stage (h : IsSite L i t₀ r d) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n :=
  Knot.Link.ofContDiff (stageCurve L i t₀ r d u)
    (fun j => (contDiff_stageCurve h j).comp ((contDiff_const (c := u)).prodMk contDiff_id))
    (periodic_stageCurve u) (deriv_stageCurve_ne_zero h hu) fun j l a b hab => by
      by_contra hne
      obtain ⟨ha, hb⟩ := front_double h hu (congrArg (· 0) hab) (congrArg (· 2) hab) hne
      rw [(stageCurve_of_not_onArc h u ha).1, (stageCurve_of_not_onArc h u hb).1] at hab
      exact hne (L.injective hab)

/-- The link stabilised by the zigzag. -/
def stabilised (h : IsSite L i t₀ r d) : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n :=
  stage h 1 (right_mem_Icc.2 zero_le_one)

/-- The stabilised link is smoothly isotopic to the link. -/
theorem isotopicB_stabilised (h : IsSite L i t₀ r d) : L.IsotopicB (stabilised h) := by
  refine ⟨fun u => stage h (smoothTransition u)
    ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩, fun j => ?_, ?_, ?_⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact ((contDiff_stageCurve h j).comp
      ((smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)).contMDiff
  · exact Knot.Link.ext fun j t => by simpa [stage] using stageCurve_zero h j t
  · exact Knot.Link.ext fun j t => by simp [stage, stabilised]

/-- Off the arc the stabilised link and its velocity are those of the link. -/
theorem stabilised_of_not_onArc (h : IsSite L i t₀ r d) {j : Fin n} {t : ℝ}
    (ho : ¬ OnArc i t₀ r j t) :
    stabilised h j t = L j t ∧ deriv (stabilised h j) t = deriv (L j) t :=
  stageCurve_of_not_onArc h 1 ho

/-- The stabilised link is tangent to `dz = y dx` if the link is. -/
theorem legendrian_stabilised (h : IsSite L i t₀ r d)
    (hL : ∀ j t, deriv (L j) t 2 = L j t 1 * deriv (L j) t 0) (j : Fin n) (t : ℝ) :
    deriv (stabilised h j) t 2 = stabilised h j t 1 * deriv (stabilised h j) t 0 := by
  rcases eq_or_ne j i with rfl | hj
  · obtain ⟨k, -, hk⟩ := exists_deriv_stageCurve h t
    obtain ⟨hv, -, hd⟩ := hk 1
    change deriv (stageCurve L j t₀ r d 1 j) t 2 =
      stageCurve L j t₀ r d 1 j t 1 * deriv (stageCurve L j t₀ r d 1 j) t 0
    obtain ⟨e0, -, e2⟩ := deriv_arc h 1 (t - k * (2 * π))
    rw [hd, hv, e0, e2]
    simp only [arc, (blend_ends _).2, one_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hL]
    rcases le_or_gt |t - k * (2 * π) - t₀| r with hs | hs
    · have hne := h.regular _ (abs_reach_le h (right_mem_Icc.2 zero_le_one)
        ((abs_scale_le h.pos _).2 hs))
      rw [(blend_ends _).2] at hne
      rw [lift, slope]
      generalize (t - k * (2 * π) - t₀) / r = s at hne ⊢
      generalize deriv (L j) (t₀ + r * fold s) 0 = A at hne ⊢
      field_simp [h.pos.ne']
      ring
    · have hs1 : 1 < |(t - k * (2 * π) - t₀) / r| :=
        not_le.1 fun e => absurd ((abs_scale_le h.pos _).1 e) (not_le.2 hs)
      have hsl := slope_of_one_lt hs1
      rw [slope, sub_eq_zero] at hsl
      rw [lift_eq_zero h hs, ← hsl]
      ring
  · obtain ⟨hv, hd⟩ := stabilised_of_not_onArc h (fun ho : OnArc i t₀ r j t => hj ho.1)
    rw [hv, hd, hL]

/-- The velocity in `x` of the stabilised component. -/
theorem deriv_stabilised_zero (h : IsSite L i t₀ r d) {t : ℝ} {k : ℤ}
    (hk : |t - k * (2 * π) - t₀| ≤ r) :
    deriv (stabilised h i) t 0 =
      deriv (L i) (t₀ + r * fold ((t - k * (2 * π) - t₀) / r)) 0 *
        dFold ((t - k * (2 * π) - t₀) / r) := by
  obtain ⟨m, hm, hd⟩ := exists_deriv_stageCurve h t
  obtain rfl : k = m := turn_unique hk (by linarith [h.lt_one, pi_gt_three])
  change deriv (stageCurve L i t₀ r d 1 i) t 0 = _
  rw [(hd 1).2.2, (deriv_arc h 1 _).1, (blend_ends _).2]
  ring

/-- The turning points of `x` on the stabilised link are those of the link and the two turns of
the zigzag; the two new ones are simple. -/
theorem turns_stabilised (h : IsSite L i t₀ r d) (j : Fin n) (t : ℝ)
    (ht : deriv (stabilised h j) t 0 = 0) :
    (¬ OnArc i t₀ r j t ∧ deriv (L j) t 0 = 0) ∨
      (j = i ∧ (∃ k : ℤ, |t - k * (2 * π) - t₀| ≤ r ∧ dFold ((t - k * (2 * π) - t₀) / r) = 0) ∧
        deriv (fun x => deriv (stabilised h j) x 0) t ≠ 0) := by
  by_cases ho : OnArc i t₀ r j t
  · right
    obtain ⟨rfl, k, hk⟩ := ho
    rw [deriv_stabilised_zero h hk] at ht
    have hne := h.regular _ (abs_reach_le h (right_mem_Icc.2 zero_le_one)
      ((abs_scale_le h.pos _).2 hk))
    rw [(blend_ends _).2] at hne
    have h0 := (mul_eq_zero.1 ht).resolve_left hne
    refine ⟨rfl, ⟨k, hk, h0⟩, ?_⟩
    obtain ⟨m, hmπ, hm⟩ := exists_eventually_eq_arc h t
    obtain rfl : k = m := turn_unique hk (by linarith [h.lt_one, pi_gt_three])
    have he : (fun x => deriv (stabilised h j) x 0) =ᶠ[𝓝 t] fun x =>
        deriv (L j) (t₀ + r * fold ((x - k * (2 * π) - t₀) / r)) 0 *
          dFold ((x - k * (2 * π) - t₀) / r) := by
      filter_upwards [eventually_eventually_nhds.2 hm] with x hx
      have e : stageCurve L j t₀ r d 1 j =ᶠ[𝓝 x]
          fun y => arc L j t₀ r d 1 (y - k * (2 * π)) := by
        filter_upwards [hx] with y hy using hy 1
      change deriv (stageCurve L j t₀ r d 1 j) x 0 = _
      rw [e.deriv_eq, deriv_comp_sub_const, (deriv_arc h 1 _).1, (blend_ends _).2]
      ring
    rw [he.deriv_eq]
    have hs : HasDerivAt (fun x => (x - k * (2 * π) - t₀) / r) (1 / r) t :=
      (((hasDerivAt_id t).sub_const _).sub_const t₀).div_const r
    have hθ : HasDerivAt (fun x => t₀ + r * fold ((x - k * (2 * π) - t₀) / r)) 0 t :=
      ((((hasDerivAt_fold _).comp t hs).const_mul r).const_add t₀).congr_deriv (by simp [h0])
    have hp := (((contDiff_deriv_coord L j 0).differentiable (by simp) _).hasDerivAt.comp t
      hθ).mul ((contDiff_dFold.differentiable (by simp) _).hasDerivAt.comp t hs)
    refine hp.deriv.trans_ne ?_
    obtain ⟨-, -, -, -, hsimple⟩ := exists_dFold_eq_zero_iff
    simp only [mul_zero, zero_mul, zero_add]
    exact mul_ne_zero hne (mul_ne_zero (hsimple _ h0) (one_div_ne_zero h.pos.ne'))
  · left
    exact ⟨ho, by rw [← (stabilised_of_not_onArc h ho).2]; exact ht⟩

/-- The turning points of `x` in one period become two more. -/
theorem ncard_turns_stabilised (h : IsSite L i t₀ r d)
    (hfin : {p : Fin n × ℝ | p.2 ∈ Ico 0 (2 * π) ∧ deriv (L p.1) p.2 0 = 0}.Finite) :
    {p : Fin n × ℝ | p.2 ∈ Ico 0 (2 * π) ∧ deriv (stabilised h p.1) p.2 0 = 0}.ncard =
      {p : Fin n × ℝ | p.2 ∈ Ico 0 (2 * π) ∧ deriv (L p.1) p.2 0 = 0}.ncard + 2 := by
  obtain ⟨a, ha0, ha1, hzero, -⟩ := exists_dFold_eq_zero_iff
  let q : ℝ → Fin n × ℝ := fun s => (i, toIcoMod two_pi_pos 0 (t₀ + r * s))
  have hq : ∀ s, ∃ k : ℤ, toIcoMod two_pi_pos 0 (t₀ + r * s) = t₀ + r * s - k * (2 * π) :=
    fun s => ⟨toIcoDiv two_pi_pos 0 (t₀ + r * s), by rw [toIcoMod, zsmul_eq_mul]⟩
  have hbig : ∀ s : ℝ, |s| ≤ 1 → ∀ k : ℤ,
      |(t₀ + r * s - k * (2 * π)) - (-k : ℤ) * (2 * π) - t₀| ≤ r := fun s hs k => by
    push_cast
    rw [show t₀ + r * s - k * (2 * π) - -k * (2 * π) - t₀ = r * s by ring, abs_mul,
      abs_of_pos h.pos]
    exact mul_le_of_le_one_right h.pos.le hs
  have hon : ∀ s : ℝ, |s| ≤ 1 → OnArc i t₀ r (q s).1 (q s).2 := fun s hs => by
    obtain ⟨k, hk⟩ := hq s
    exact ⟨rfl, -k, by rw [show (q s).2 = _ from hk]; exact hbig s hs k⟩
  have hset : {p : Fin n × ℝ | p.2 ∈ Ico 0 (2 * π) ∧ deriv (stabilised h p.1) p.2 0 = 0} =
      {p : Fin n × ℝ | p.2 ∈ Ico 0 (2 * π) ∧ deriv (L p.1) p.2 0 = 0} ∪ {q a, q (-a)} := by
    ext ⟨j, t⟩
    constructor
    · rintro ⟨ht, h0⟩
      rcases turns_stabilised h j t h0 with ⟨-, h0'⟩ | ⟨rfl, ⟨k, -, hk0⟩, -⟩
      · exact Or.inl ⟨ht, h0'⟩
      · right
        have hmod : ∀ s, (t - k * (2 * π) - t₀) / r = s → (j, t) = q s := fun s e => by
          rw [div_eq_iff h.pos.ne'] at e
          refine Prod.ext rfl ?_
          simp only [q]
          rw [show t₀ + r * s = t + (-k : ℤ) • (2 * π) by rw [zsmul_eq_mul]; push_cast; linarith,
            toIcoMod_add_zsmul, (toIcoMod_eq_self two_pi_pos).2 (by simpa using ht)]
        rcases (hzero _).1 hk0 with e | e
        · exact Or.inl (hmod _ e)
        · exact Or.inr (hmod _ e)
    · rintro (⟨ht, h0⟩ | hmem)
      · refine ⟨ht, ?_⟩
        rw [(stabilised_of_not_onArc h fun ho => ?_).2]
        · exact h0
        · obtain ⟨rfl, k, hk⟩ := ho
          exact h.regular _ hk (by rw [(periodic_apply L j t k).2]; exact h0)
      · have key : ∀ s, |s| ≤ 1 → dFold s = 0 →
            q s ∈ {p : Fin n × ℝ |
              p.2 ∈ Ico 0 (2 * π) ∧ deriv (stabilised h p.1) p.2 0 = 0} := fun s hs hd => by
          obtain ⟨k, hk⟩ := hq s
          refine ⟨by simpa using toIcoMod_mem_Ico two_pi_pos 0 (t₀ + r * s), ?_⟩
          simp only [q, hk]
          rw [deriv_stabilised_zero h (hbig s hs k)]
          push_cast
          rw [show t₀ + r * s - k * (2 * π) - -k * (2 * π) - t₀ = r * s by ring,
            mul_div_cancel_left₀ _ h.pos.ne', hd, mul_zero]
        rcases hmem with e | e <;> rw [e]
        · exact key a (by rw [abs_of_pos ha0]; exact ha1.le) ((hzero _).2 (Or.inl rfl))
        · exact key (-a) (by rw [abs_neg, abs_of_pos ha0]; exact ha1.le)
            ((hzero _).2 (Or.inr rfl))
  have hne : q a ≠ q (-a) := fun e => by
    obtain ⟨k, hk⟩ := hq a
    obtain ⟨m, hm⟩ := hq (-a)
    have e2 : t₀ + r * a - k * (2 * π) = t₀ + r * -a - m * (2 * π) := by
      rw [← hk, ← hm]; exact congrArg Prod.snd e
    have e3 : |r * a| ≤ r := by
      rw [abs_mul, abs_of_pos h.pos, abs_of_pos ha0]
      exact mul_le_of_le_one_right h.pos.le ha1.le
    rw [abs_le] at e3
    have := turn_unique (r := r) (t₀ := 0) (t := 2 * (r * a) - r * a) (k := 0) (m := k - m)
      (by push_cast; rw [abs_le]; constructor <;> linarith)
      (by push_cast; rw [abs_lt]; constructor <;> linarith [h.lt_one, pi_gt_three])
    rw [eq_comm, sub_eq_zero] at this
    rw [this] at e2
    nlinarith [mul_pos h.pos ha0]
  have hdisj : Disjoint {p : Fin n × ℝ | p.2 ∈ Ico 0 (2 * π) ∧ deriv (L p.1) p.2 0 = 0}
      {q a, q (-a)} := by
    refine Set.disjoint_left.2 fun p hp hp' => ?_
    have ho : OnArc i t₀ r p.1 p.2 := by
      rcases hp' with e | e <;> rw [e] <;> refine hon _ ?_
      · rw [abs_of_pos ha0]; exact ha1.le
      · rw [abs_neg, abs_of_pos ha0]; exact ha1.le
    obtain ⟨hj, k, hk⟩ := ho
    have := h.regular _ hk
    rw [(periodic_apply L i p.2 k).2, ← hj] at this
    exact this hp.2
  rw [hset, ncard_union_eq hdisj hfin (toFinite _), ncard_pair hne]

/-- The stabilised front has the crossings of the front, with the same velocities in `x`. -/
theorem crossings_stabilised (h : IsSite L i t₀ r d) :
    {q : (Fin n × ℝ) × (Fin n × ℝ) | q.1.2 ∈ Ico 0 (2 * π) ∧ q.2.2 ∈ Ico 0 (2 * π) ∧
      stabilised h q.1.1 q.1.2 0 = stabilised h q.2.1 q.2.2 0 ∧
      stabilised h q.1.1 q.1.2 2 = stabilised h q.2.1 q.2.2 2 ∧
      stabilised h q.1.1 q.1.2 1 < stabilised h q.2.1 q.2.2 1} =
    {q | q.1.2 ∈ Ico 0 (2 * π) ∧ q.2.2 ∈ Ico 0 (2 * π) ∧
      L q.1.1 q.1.2 0 = L q.2.1 q.2.2 0 ∧ L q.1.1 q.1.2 2 = L q.2.1 q.2.2 2 ∧
      L q.1.1 q.1.2 1 < L q.2.1 q.2.2 1} := by
  have hsame : ∀ (M : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) {j l : Fin n} {a b : ℝ},
      M j a 1 < M l b 1 → ¬ SameParam j l a b := by
    rintro M j l a b hlt ⟨rfl, k, hk⟩
    rw [← (periodic_apply M j a k).1, show a - k * (2 * π) = b by linarith] at hlt
    exact lt_irrefl _ hlt
  ext ⟨⟨j, a⟩, l, b⟩
  constructor
  · rintro ⟨ha, hb, h0, h2, h1⟩
    obtain ⟨na, nb⟩ := front_double (u := 1) h (right_mem_Icc.2 zero_le_one) h0 h2 (hsame _ h1)
    simp only [(stabilised_of_not_onArc h na).1, (stabilised_of_not_onArc h nb).1] at h0 h2 h1
    exact ⟨ha, hb, h0, h2, h1⟩
  · rintro ⟨ha, hb, h0, h2, h1⟩
    have na : ¬ OnArc i t₀ r j a := fun e => hsame L h1 (sameParam_of_front h h0 h2 e)
    have nb : ¬ OnArc i t₀ r l b := fun e => hsame L h1 (by
      obtain ⟨e', k, hk⟩ := sameParam_of_front h h0.symm h2.symm e
      exact ⟨e'.symm, -k, by push_cast; linarith⟩)
    exact ⟨ha, hb, by simpa [(stabilised_of_not_onArc h na).1,
      (stabilised_of_not_onArc h nb).1] using h0, by simpa [(stabilised_of_not_onArc h na).1,
      (stabilised_of_not_onArc h nb).1] using h2, by simpa [(stabilised_of_not_onArc h na).1,
      (stabilised_of_not_onArc h nb).1] using h1⟩

/-- Simple turning points of `x` stay simple when the link is stabilised. -/
theorem turns_simple_stabilised (h : IsSite L i t₀ r d)
    (hcusp : ∀ j t, deriv (L j) t 0 = 0 → deriv (fun u => deriv (L j) u 0) t ≠ 0) (j : Fin n)
    (t : ℝ) (ht : deriv (stabilised h j) t 0 = 0) :
    deriv (fun u => deriv (stabilised h j) u 0) t ≠ 0 := by
  rcases turns_stabilised h j t ht with ⟨ho, h0⟩ | ⟨-, -, hs⟩
  · rcases eq_or_ne j i with rfl | hj
    · obtain ⟨k, hkπ, hk⟩ := exists_eventually_eq_arc h t
      have hlt : r < |t - k * (2 * π) - t₀| := not_le.1 fun e => ho ⟨rfl, k, e⟩
      have hev : ∀ᶠ x in 𝓝 t, ¬ OnArc j t₀ r j x := by
        have hopen : IsOpen {x : ℝ | r < |x - k * (2 * π) - t₀| ∧
            |x - k * (2 * π) - t₀| < 2 * π - r} := by
          have hc : Continuous fun x : ℝ => |x - k * (2 * π) - t₀| :=
            continuous_abs.comp ((continuous_id.sub continuous_const).sub continuous_const)
          exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
        filter_upwards [hopen.mem_nhds ⟨hlt, by linarith [h.lt_one, pi_gt_three]⟩] with x hx
        rintro ⟨-, m, hm⟩
        obtain rfl : m = k := turn_unique hm hx.2
        exact absurd hm (not_le.2 hx.1)
      have he : (fun u => deriv (stabilised h j) u 0) =ᶠ[𝓝 t] fun u => deriv (L j) u 0 := by
        filter_upwards [hev] with x hx
        rw [(stabilised_of_not_onArc h hx).2]
      rw [he.deriv_eq]
      exact hcusp j t h0
    · have he : stabilised h j = L j := funext fun x =>
        (stabilised_of_not_onArc h (fun e : OnArc i t₀ r j x => hj e.1)).1
      rw [he]
      exact hcusp j t h0
  · exact hs

/-- The stabilised front has no double point at a turning point of `x` if the front has none. -/
theorem double_regular_stabilised (h : IsSite L i t₀ r d)
    (hd : ∀ j l a b, L j a 0 = L l b 0 → L j a 2 = L l b 2 → ¬ SameParam j l a b →
      deriv (L j) a 0 ≠ 0) (j l : Fin n) (a b : ℝ)
    (h0 : stabilised h j a 0 = stabilised h l b 0) (h2 : stabilised h j a 2 = stabilised h l b 2)
    (hne : ¬ SameParam j l a b) : deriv (stabilised h j) a 0 ≠ 0 := by
  obtain ⟨na, nb⟩ := front_double (u := 1) h (right_mem_Icc.2 zero_le_one) h0 h2 hne
  simp only [(stabilised_of_not_onArc h na).1, (stabilised_of_not_onArc h nb).1] at h0 h2
  rw [(stabilised_of_not_onArc h na).2]
  exact hd j l a b h0 h2 hne

/-- The stabilised front has no triple point if the front has none. -/
theorem no_triple_stabilised (h : IsSite L i t₀ r d)
    (ht : ∀ j l m a b c, L j a 0 = L l b 0 → L j a 2 = L l b 2 → L l b 0 = L m c 0 →
      L l b 2 = L m c 2 → SameParam j l a b ∨ SameParam l m b c ∨ SameParam j m a c)
    (j l m : Fin n) (a b c : ℝ)
    (h0 : stabilised h j a 0 = stabilised h l b 0) (h2 : stabilised h j a 2 = stabilised h l b 2)
    (h0' : stabilised h l b 0 = stabilised h m c 0)
    (h2' : stabilised h l b 2 = stabilised h m c 2) :
    SameParam j l a b ∨ SameParam l m b c ∨ SameParam j m a c := by
  by_cases e : SameParam j l a b
  · exact Or.inl e
  by_cases e' : SameParam l m b c
  · exact Or.inr (Or.inl e')
  obtain ⟨na, nb⟩ := front_double (u := 1) h (right_mem_Icc.2 zero_le_one) h0 h2 e
  obtain ⟨-, nc⟩ := front_double (u := 1) h (right_mem_Icc.2 zero_le_one) h0' h2' e'
  simp only [(stabilised_of_not_onArc h na).1, (stabilised_of_not_onArc h nb).1] at h0 h2
  simp only [(stabilised_of_not_onArc h nb).1, (stabilised_of_not_onArc h nc).1] at h0' h2'
  exact ht j l m a b c h0 h2 h0' h2'

/-- A zigzag fits at every parameter at which `x' ≠ 0` and the front passes only once, for every
small height. -/
theorem exists_isSite (hx : deriv (L i) t₀ 0 ≠ 0)
    (hsimple : ∀ j t, L j t 0 = L i t₀ 0 → L j t 2 = L i t₀ 2 → SameParam j i t t₀) :
    ∃ r D : ℝ, 0 < D ∧ ∀ d, d ≠ 0 → |d| < D → IsSite L i t₀ r d := by
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.eventually_nhds_iff.1
    ((contDiff_deriv_coord L i 0).continuous.continuousAt.eventually_ne hx)
  let σ : ℝ := min (ρ / 2) 1 / 2
  have hσ : 0 < σ := by positivity
  have hσρ : σ < ρ := by simp only [σ]; linarith [min_le_left (ρ / 2) 1]
  have hσ1 : σ < 1 := by simp only [σ]; linarith [min_le_right (ρ / 2) (1 : ℝ)]
  have hreg : ∀ t, |t - t₀| ≤ σ → deriv (L i) t 0 ≠ 0 := fun t ht =>
    hρ' (by rw [Real.dist_eq]; linarith)
  let front : Fin n → ℝ → ℝ × ℝ := fun j t => (L j t 0, L j t 2)
  let K : Set (ℝ × ℝ) := ⋃ j, front j ''
    {t | t ∈ Icc (t₀ - π) (t₀ + π) ∧ (j ≠ i ∨ σ ≤ |t - t₀|)}
  have hfc : ∀ j, Continuous (front j) := fun j =>
    (contDiff_coord L j 0).continuous.prodMk (contDiff_coord L j 2).continuous
  have hK : IsCompact K := isCompact_iUnion fun j => IsCompact.image
    (isCompact_Icc.inter_right ((isClosed_const (p := j ≠ i)).union
      (isClosed_le continuous_const (continuous_abs.comp (continuous_id.sub continuous_const)))))
    (hfc j)
  have hp : front i t₀ ∉ K := by
    simp only [K, mem_iUnion, mem_image, not_exists, not_and]
    rintro j t ⟨ht, hor⟩ e
    obtain ⟨rfl, k, hk⟩ := hsimple j t (congrArg Prod.fst e) (congrArg Prod.snd e)
    have hs : σ ≤ |t - t₀| := hor.resolve_left fun f => f rfl
    have hk0 : (k : ℝ) * (2 * π) ∈ Icc (-π) π := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have : k = 0 := by
      have h1 : -1 < k := by
        exact_mod_cast (show (-1 : ℝ) < k by nlinarith [hk0.1, pi_pos])
      have h2 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by nlinarith [hk0.2, pi_pos])
      omega
    rw [this, Int.cast_zero, zero_mul] at hk
    rw [hk, abs_zero] at hs
    linarith
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl _ hp
  obtain ⟨η, hη, hη'⟩ := Metric.continuous_iff.1 (hfc i) t₀ (ε / 2) (half_pos hε)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) contDiff_height.continuous.continuousOn
  refine ⟨min σ (η / 2), ε / 2 / (|M| + 1), by positivity, fun d hd hdD =>
    ⟨lt_min hσ (half_pos hη), (min_le_left _ _).trans_lt hσ1, hd,
      fun t ht => hreg t (ht.trans (min_le_left _ _)), ?_⟩⟩
  intro u hu s hs j t h0 h2
  have hθ : |t₀ + min σ (η / 2) * blend u s - t₀| ≤ min σ (η / 2) := by
    rw [add_sub_cancel_left, abs_mul, abs_of_pos (lt_min hσ (half_pos hη))]
    exact mul_le_of_le_one_right (lt_min hσ (half_pos hη)).le ((abs_blend_le hu s).trans hs)
  have hsmall : |d * height u s| < ε / 2 := by
    rw [abs_mul]
    have hh : |height u s| ≤ |M| := (hM (u, s) ⟨hu, abs_le.1 hs⟩).trans (le_abs_self M)
    calc |d| * |height u s| ≤ |d| * (|M| + 1) := by gcongr; linarith
      _ < ε / 2 / (|M| + 1) * (|M| + 1) := by gcongr
      _ = ε / 2 := div_mul_cancel₀ _ (by positivity)
  obtain ⟨k, -, hk⟩ := exists_turn t₀ t
  have hnear : front j (t - k * (2 * π)) ∈ Kᶜ := hball <| by
    have hc := hη' (t₀ + min σ (η / 2) * blend u s) (by
      rw [Real.dist_eq]; linarith [min_le_right σ (η / 2)])
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hc
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    simp only [front, (periodic_apply L j t k).1] at hc ⊢
    rw [h0, h2]
    refine ⟨by linarith, ?_⟩
    have := abs_add_le (L i (t₀ + min σ (η / 2) * blend u s) 2 - L i t₀ 2) (d * height u s)
    rw [add_sub_right_comm]
    linarith
  simp only [K, mem_compl_iff, mem_iUnion, mem_image, not_exists, not_and] at hnear
  have hin : j = i ∧ |t - k * (2 * π) - t₀| < σ := by
    by_contra hno
    rw [abs_le] at hk
    exact hnear j _ ⟨⟨by linarith, by linarith⟩,
      (em (j = i)).elim (fun e => Or.inr (not_lt.1 fun e' => hno ⟨e, e'⟩)) Or.inl⟩ rfl
  obtain ⟨rfl, hlt⟩ := hin
  refine ⟨rfl, k, ?_⟩
  have : t - k * (2 * π) = t₀ + min σ (η / 2) * blend u s := by
    have hθσ := hθ.trans (min_le_left σ (η / 2))
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt' | hlt'
    all_goals
      obtain ⟨c, hc, hc'⟩ := exists_deriv_eq_zero hlt'
        (contDiff_coord L j 0).continuous.continuousOn
        (by simp [(periodic_apply L j t k).1, h0])
      rw [(hasDerivAt_coord L j 0 c).deriv] at hc'
      rw [abs_le] at hθσ
      rw [abs_lt] at hlt
      exact hreg c (abs_le.2 ⟨by linarith [hc.1], by linarith [hc.2]⟩) hc'
  rw [this]
  exact hθ

end

end FurtherTheory.Legendrian
