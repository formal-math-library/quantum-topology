/-
The closed braid of a pure braid in one-bridge position.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.Braid.ClosedBraid.PathLoop
import Canon.Lemmas.Braid.ClosedBraid.Swept
import Canon.Lemmas.Knot.Bend
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.BridgePath

/-!
# The closed braid in one-bridge position

The loops of the slots of a planar open book are a loop of configurations of the closed braid.
Turned about the axis, and flattened near the page, they are a link over the plane of the page:
every component runs below the page along the image of the line below its slot, then above the page
along the line above its slot, and closes up round the axis.

## Main definitions

* `FurtherProofs.KuperbergHennings.flatCos`: the flattened cosine.

## Main results

* `FurtherProofs.KuperbergHennings.confHomotopic_strandPos_slotPath`: the closed braid runs along
  the loops of the slots.
* `FurtherProofs.KuperbergHennings.exists_bridgeLink`: the link over the page.
-/

open scoped ContDiff Topology Manifold
open Filter Set Braid Braid.ClosedBraid
open Real (smoothTransition)

noncomputable section

namespace FurtherProofs.KuperbergHennings

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {κ : Fin n → ℤ} {d : ℝ}

/-! ### The loops of configurations -/

/-- Distinct slots stay apart. -/
theorem slotPath_injective (s u : ℝ) : Function.Injective fun k => slotPath w κ d s k u :=
  fun j k h => by
    have h1 := congrArg Complex.re (pageFlow_injective _ h)
    simp only [Complex.add_re, Complex.natCast_re, Complex.re_ofReal_mul, offset_re,
      add_left_inj] at h1
    exact Fin.ext (by exact_mod_cast h1)

/-- The loops of the slots stay on one side of the axis. -/
theorem re_slotPath_lt (hd : 0 ≤ d) (hd' : d ≤ 1 / 30) (s : ℝ) (k : Fin n) (u : ℝ) :
    (slotPath w κ d s k u).re < n := by
  refine re_pageFlow_lt ?_
  rw [Complex.add_re, Complex.natCast_re, Complex.re_ofReal_mul, offset_re]
  have h1 := smoothTransition.nonneg s
  have h2 := smoothTransition.le_one s
  have h3 := side_mem (n := n) (firstTurn u)
  have h4 : smoothTransition s * (d * side n (firstTurn u)) ≤ 1 * (d * 1) :=
    mul_le_mul h2 (mul_le_mul_of_nonneg_left h3.2 hd) (mul_nonneg hd h3.1) zero_le_one
  have h5 : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  change (k.val : ℝ) + smoothTransition s * (d * side n (firstTurn u)) < n
  linarith

/-- The loops of the slots for one parameter are a loop of configurations. -/
theorem isConfLoop_slotPath (hw : strandPerm w = 1) (hd : 0 ≤ d) (hd' : d ≤ 1 / 30) (s : ℝ) :
    IsConfLoop (strandPerm w) (fun k u => (n : ℝ) - (slotPath w κ d s k u).re)
      (fun k u => -(slotPath w κ d s k u).im) where
  contDiff_r k := contDiff_const.sub (Complex.reCLM.contDiff.comp
    ((contDiff_slotPath hw hd hd' k).comp (contDiff_const.prodMk contDiff_id)))
  contDiff_z k := (Complex.imCLM.contDiff.comp
    ((contDiff_slotPath hw hd hd' k).comp (contDiff_const.prodMk contDiff_id))).neg
  pos k u := sub_pos.2 (re_slotPath_lt hd hd' s k u)
  inj u j k h1 h2 :=
    slotPath_injective s u (Complex.ext (sub_right_injective h1) (neg_injective h2))
  shift_r k u := by rw [hw, slotPath_add_two_pi, Equiv.Perm.one_apply]
  shift_z k u := by rw [hw, slotPath_add_two_pi, Equiv.Perm.one_apply]

/-- **The closed braid runs along the loops of the slots.** -/
theorem confHomotopic_strandPos_slotPath (hw : strandPerm w = 1) (hd : 0 ≤ d) (hd' : d ≤ 1 / 30) :
    ConfHomotopic (strandPerm w) (fun k u => (strandPos w k u).1) (fun k u => (strandPos w k u).2)
      (fun k u => (n : ℝ) - (slotPath w κ d 1 k u).re) (fun k u => -(slotPath w κ d 1 k u).im) := by
  have hpi := Real.pi_gt_three
  obtain ⟨Φ, hΦ, hΦs, hΦe⟩ := exists_reparam_extension
    (φ := fun θ => 2 * Real.pi * progress θ)
    (contDiff_const.mul (smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).add contDiff_const)))
    (fun θ hθ => by simp only [progress, smoothTransition.zero_of_nonpos
      (x := θ - 3 * Real.pi / 2 + 1 / 2) (by linarith), mul_zero])
    (fun θ hθ => by simp only [progress, smoothTransition.one_of_one_le
      (x := θ - 3 * Real.pi / 2 + 1 / 2) (by linarith), mul_one])
  have hp : ∀ k u, strandPos w k (Φ u) = pagePos n (slotPath w κ d 0 k u) := fun k u => by
    have h1 : Φ u = Φ (firstTurn u) + ⌊u / (2 * Real.pi)⌋ * (2 * Real.pi) := by
      rw [← Knot.Link.add_int_mul_two_pi_of_add_two_pi hΦs, firstTurn, sub_add_cancel]
    have h2 : ∀ (m : ℤ) (θ : ℝ), strandPos w k (θ + m * (2 * Real.pi)) = strandPos w k θ :=
      fun m θ => by
        rw [apply_add_int_mul_two_pi (strandPerm w) (strandPos w) (strandPos_add_two_pi w), hw,
          one_zpow, Equiv.Perm.one_apply]
    have h3 : 0 ≤ progress (firstTurn u) := smoothTransition.nonneg _
    have h4 : progress (firstTurn u) ≤ 1 := smoothTransition.le_one _
    rw [h1, h2, hΦe _ (firstTurn_mem u), strandPos_of_mem_Icc w k (by positivity)
      (mul_le_of_le_one_right (by positivity) h4), mul_div_cancel_left₀ _ (by positivity), slotPath,
      slotArc]
    simp only [smoothTransition.zero, Complex.ofReal_zero, zero_mul, add_zero]
    rw [pageFlow_slot]
  refine (ConfHomotopic.comp_reparam (isConfLoop_strandPos w) hΦ hΦs).trans
    ⟨fun s k u => (n : ℝ) - (slotPath w κ d s k u).re, fun s k u => -(slotPath w κ d s k u).im,
      fun k => contDiff_const.sub (Complex.reCLM.contDiff.comp (contDiff_slotPath hw hd hd' k)),
      fun k => (Complex.imCLM.contDiff.comp (contDiff_slotPath hw hd hd' k)).neg,
      fun s _ => isConfLoop_slotPath hw hd hd' s, ?_, ?_, rfl, rfl⟩
  · funext k u
    rw [hp]
    rfl
  · funext k u
    rw [hp]
    rfl

/-! ### Flattening the closed braid -/

/-- The cosine `c` of an angle, flattened near `1` and `-1`. -/
def flatCos (c : ℝ) : ℝ :=
  2 * smoothTransition ((1 + 4 / 3 * c) / 2) - 1

theorem contDiff_flatCos : ContDiff ℝ ∞ flatCos :=
  (contDiff_const.mul (smoothTransition.contDiff.comp
    ((contDiff_const.add (contDiff_const.mul contDiff_id)).div_const _))).sub contDiff_const

theorem flatCos_of_le {c : ℝ} (h : 3 / 4 ≤ c) : flatCos c = 1 := by
  rw [flatCos, smoothTransition.one_of_one_le (by linarith)]
  norm_num

theorem flatCos_neg (c : ℝ) : flatCos (-c) = -flatCos c := by
  rw [flatCos, flatCos, show (1 + 4 / 3 * -c) / 2 = 1 - (1 + 4 / 3 * c) / 2 by ring,
    Real.smoothTransition_one_sub]
  ring

theorem monotone_flatCos : Monotone flatCos := fun a b h => by
  have := smoothTransition.monotone (show (1 + 4 / 3 * a) / 2 ≤ (1 + 4 / 3 * b) / 2 by linarith)
  simp only [flatCos]
  linarith

theorem flatCos_pos {c : ℝ} (h : 0 < c) : 0 < flatCos c := by
  have := Real.half_lt_smoothTransition (x := (1 + 4 / 3 * c) / 2) (by linarith)
  rw [flatCos]
  linarith

theorem hasDerivAt_flatCos_zero : HasDerivAt flatCos (8 / 3) 0 := by
  have h1 : HasDerivAt (fun c : ℝ => (1 + 4 / 3 * c) / 2) (4 / 3 * 1 / 2) 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_mul (4 / 3)).const_add 1).div_const 2
  have h2 : HasDerivAt smoothTransition 2 ((1 + 4 / 3 * 0) / 2) := by
    norm_num
    simpa using Real.smoothTransition_hasDerivAt_half
  have h3 := ((h2.comp (0 : ℝ) h1).const_mul 2).sub_const 1
  rwa [show (2 : ℝ) * (2 * (4 / 3 * 1 / 2)) = 8 / 3 by norm_num] at h3

/-- Polar coordinates with a distorted cosine. -/
theorem abs_cos_le_of_cross {ψ : ℝ → ℝ} (hm : Monotone ψ) (ho : ∀ c, ψ (-c) = -ψ c)
    (hp : ∀ c, 0 < c → 0 < ψ c) {r r' u v : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hx : r * ψ (Real.cos u) = r' * ψ (Real.cos v)) (hy : r * Real.sin u = r' * Real.sin v) :
    |Real.cos u| ≤ |Real.cos v| := by
  by_contra hc
  rw [not_le] at hc
  have habs : ∀ c, |ψ c| = ψ |c| := fun c => by
    rcases lt_trichotomy c 0 with h | rfl | h
    · rw [abs_of_neg h, ho, abs_of_neg]
      linarith [hp (-c) (by linarith), ho c]
    · have h0 : ψ 0 = 0 := by linarith [neg_zero (G := ℝ) ▸ ho 0]
      rw [abs_zero, h0, abs_zero]
    · rw [abs_of_pos h, abs_of_pos (hp c h)]
  have h1 : 0 < ψ |Real.cos u| := hp _ ((abs_nonneg _).trans_lt hc)
  have h2 : r * ψ |Real.cos u| = r' * ψ |Real.cos v| := by
    have := congrArg abs hx
    rwa [abs_mul, abs_mul, abs_of_pos hr, abs_of_pos hr', habs, habs] at this
  have h3 : r * |Real.sin u| = r' * |Real.sin v| := by
    have := congrArg abs hy
    rwa [abs_mul, abs_mul, abs_of_pos hr, abs_of_pos hr'] at this
  have h4 : |Real.sin u| < |Real.sin v| := by
    rw [← sq_lt_sq, Real.sin_sq, Real.sin_sq]
    linarith [sq_lt_sq.2 hc]
  have h5 : r' < r := by
    by_contra h6
    have h7 := mul_le_mul_of_nonneg_right (not_lt.1 h6) (abs_nonneg (Real.sin u))
    have h8 := mul_lt_mul_of_pos_left h4 hr'
    linarith
  have h6 := mul_le_mul_of_nonneg_left (hm hc.le) hr'.le
  have h7 := mul_lt_mul_of_pos_right h5 h1
  linarith

/-- Polar coordinates with a distorted cosine determine the angle. -/
theorem cos_eq_and_sin_eq_of_cross {ψ : ℝ → ℝ} (hm : Monotone ψ) (ho : ∀ c, ψ (-c) = -ψ c)
    (hp : ∀ c, 0 < c → 0 < ψ c) {r r' u v : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hx : r * ψ (Real.cos u) = r' * ψ (Real.cos v)) (hy : r * Real.sin u = r' * Real.sin v) :
    Real.cos u = Real.cos v ∧ Real.sin u = Real.sin v := by
  have h1 := (abs_cos_le_of_cross hm ho hp hr hr' hx hy).antisymm
    (abs_cos_le_of_cross hm ho hp hr' hr hx.symm hy.symm)
  have h2 : Real.sin u ^ 2 = Real.sin v ^ 2 := by
    rw [Real.sin_sq, Real.sin_sq, (sq_eq_sq_iff_abs_eq_abs _ _).2 h1]
  constructor
  · rcases abs_eq_abs.1 h1 with h3 | h3
    · exact h3
    · rw [h3, ho] at hx
      have h4 : (r + r') * ψ (Real.cos v) = 0 := by linarith
      have h5 := (mul_eq_zero.1 h4).resolve_left (by linarith)
      have h6 : Real.cos v = 0 := by
        rcases lt_trichotomy (Real.cos v) 0 with h | h | h
        · linarith [hp _ (neg_pos.2 h), ho (Real.cos v)]
        · exact h
        · linarith [hp _ h]
      rw [h3, h6, neg_zero]
  · rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h3 | h3
    · exact h3
    · rw [h3] at hy
      have h4 : (r + r') * Real.sin v = 0 := by linarith
      rw [h3, (mul_eq_zero.1 h4).resolve_left (by linarith), neg_zero]

theorem slotPath_congr (s : ℝ) (k : Fin n) {u v : ℝ} {m : ℤ} (h : u - v = m * (2 * Real.pi)) :
    slotPath w κ d s k u = slotPath w κ d s k v := by
  have h1 : Function.Periodic (slotPath w κ d s k) (2 * Real.pi) := slotPath_add_two_pi s k
  rw [show u = v + m * (2 * Real.pi) by linarith]
  exact h1.int_mul m v

/-- The distortion of the cosine during the flattening. -/
theorem flat_spec {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Monotone (fun c => (1 - s) * c + s * flatCos c) ∧
      (∀ c, (1 - s) * -c + s * flatCos (-c) = -((1 - s) * c + s * flatCos c)) ∧
      ∀ c, 0 < c → 0 < (1 - s) * c + s * flatCos c := by
  refine ⟨fun a b h => add_le_add (mul_le_mul_of_nonneg_left h (by linarith [hs.2]))
    (mul_le_mul_of_nonneg_left (monotone_flatCos h) hs.1), fun c => ?_, fun c h => ?_⟩
  · rw [flatCos_neg]
    ring
  · rcases eq_or_lt_of_le hs.1 with rfl | h0
    · simpa using h
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hs.2]) h.le)
        (mul_pos h0 (flatCos_pos h))

/-- **The flattened loops are disjoint.** -/
theorem eq_of_flat_eq (hd : 0 ≤ d) (hd' : d ≤ 1 / 30) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {j k : Fin n}
    {u v : ℝ} (hx : (n - (slotPath w κ d 1 k u).re) *
      ((1 - s) * Real.cos u + s * flatCos (Real.cos u)) =
        (n - (slotPath w κ d 1 j v).re) * ((1 - s) * Real.cos v + s * flatCos (Real.cos v)))
    (hy : (n - (slotPath w κ d 1 k u).re) * Real.sin u =
      (n - (slotPath w κ d 1 j v).re) * Real.sin v)
    (hz : (slotPath w κ d 1 k u).im = (slotPath w κ d 1 j v).im) :
    k = j ∧ ∃ m : ℤ, u - v = m * (2 * Real.pi) := by
  have hr := sub_pos.2 (re_slotPath_lt (w := w) (κ := κ) hd hd' 1 k u)
  have hr' := sub_pos.2 (re_slotPath_lt (w := w) (κ := κ) hd hd' 1 j v)
  obtain ⟨hm, ho, hp⟩ := flat_spec hs
  obtain ⟨h1, h2⟩ := cos_eq_and_sin_eq_of_cross hm ho hp hr hr' hx hy
  obtain ⟨m, h3⟩ := Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq h1 h2
  refine ⟨slotPath_injective (w := w) (κ := κ) (d := d) 1 u ?_, m, h3⟩
  simp only
  rw [slotPath_congr 1 j h3]
  refine Complex.ext ?_ hz
  rcases eq_or_ne (Real.sin v) 0 with h4 | h4
  · have h5 : (1 - s) * Real.cos v + s * flatCos (Real.cos v) ≠ 0 := fun h5 => by
      rcases lt_trichotomy (Real.cos v) 0 with h | h | h
      · linarith [hp _ (neg_pos.2 h), ho (Real.cos v)]
      · have := Real.sin_sq_add_cos_sq v
        rw [h4, h] at this
        norm_num at this
      · linarith [hp _ h]
    rw [h1] at hx
    linarith [mul_right_cancel₀ h5 hx]
  · rw [h2] at hy
    linarith [mul_right_cancel₀ h4 hy]

theorem hasDerivAt_flatCos_cos (u : ℝ) : HasDerivAt (fun u => flatCos (Real.cos u))
    (deriv flatCos (Real.cos u) * -Real.sin u) u :=
  ((contDiff_flatCos.differentiable (by simp)) _).hasDerivAt.comp u (Real.hasDerivAt_cos u)

/-- **The flattened loops are immersed.** -/
theorem flat_deriv_ne_zero (hw : strandPerm w = 1) (hd : 0 ≤ d) (hd' : d ≤ 1 / 30) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (k : Fin n) (u : ℝ) :
    deriv (fun u => (n - (slotPath w κ d 1 k u).re) *
        ((1 - s) * Real.cos u + s * flatCos (Real.cos u))) u ≠ 0 ∨
      deriv (fun u => (n - (slotPath w κ d 1 k u).re) * Real.sin u) u ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hx, hy⟩ := hcon
  have hr := sub_pos.2 (re_slotPath_lt (w := w) (κ := κ) hd hd' 1 k u)
  have hq : ContDiff ℝ ∞ (slotPath w κ d 1 k) :=
    (contDiff_slotPath hw hd hd' k).comp (contDiff_const.prodMk contDiff_id)
  have hr' : HasDerivAt (fun u => n - (slotPath w κ d 1 k u).re)
      (-(deriv (slotPath w κ d 1 k) u).re) u :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt u
      ((hq.differentiable (by simp)) u).hasDerivAt).const_sub _
  have hc := ((Real.hasDerivAt_cos u).const_mul (1 - s)).fun_add
    ((hasDerivAt_flatCos_cos u).const_mul s)
  rw [HasDerivAt.deriv (hr'.fun_mul hc)] at hx
  rw [(hr'.fun_mul (Real.hasDerivAt_sin u)).deriv] at hy
  obtain ⟨-, ho, hp⟩ := flat_spec hs
  have h1 := Real.sin_sq_add_cos_sq u
  have h2 : 0 ≤ deriv flatCos (Real.cos u) := monotone_flatCos.deriv_nonneg
  have h3 : Real.sin u ^ 2 * ((1 - s) + s * deriv flatCos (Real.cos u)) +
      Real.cos u * ((1 - s) * Real.cos u + s * flatCos (Real.cos u)) = 0 := by
    refine (mul_eq_zero.1 (?_ : (n - (slotPath w κ d 1 k u).re) * _ = 0)).resolve_left hr.ne'
    linear_combination ((1 - s) * Real.cos u + s * flatCos (Real.cos u)) * hy - Real.sin u * hx
  have h4 : 0 ≤ Real.sin u ^ 2 * ((1 - s) + s * deriv flatCos (Real.cos u)) :=
    mul_nonneg (sq_nonneg _) (add_nonneg (by linarith [hs.2]) (mul_nonneg hs.1 h2))
  rcases lt_trichotomy (Real.cos u) 0 with h5 | h5 | h5
  · have h6 := hp _ (neg_pos.2 h5)
    rw [ho] at h6
    linarith [mul_pos_of_neg_of_neg h5 (neg_pos.1 h6)]
  · rw [h5, hasDerivAt_flatCos_zero.deriv, zero_mul, add_zero] at h3
    rw [h5] at h1
    nlinarith [hs.1]
  · linarith [mul_pos h5 (hp _ h5)]

/-! ### The link in one-bridge position -/

variable (w κ d) in
/-- The loop of the slot `k`, turned about the axis for `s = 0` and flattened for `s = 1`. -/
def flatCurve (s : ℝ) (k : Fin n) (u : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(n - (slotPath w κ d 1 k u).re) * ((1 - s) * Real.cos u + s * flatCos (Real.cos u)),
    (n - (slotPath w κ d 1 k u).re) * Real.sin u, -(slotPath w κ d 1 k u).im]

theorem contDiff_flatCurve (hw : strandPerm w = 1) (hd : 0 ≤ d) (hd' : d ≤ 1 / 30) (k : Fin n) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ => flatCurve w κ d x.1 k x.2 := by
  have hq : ContDiff ℝ ∞ fun x : ℝ × ℝ => slotPath w κ d 1 k x.2 :=
    (contDiff_slotPath hw hd hd' k).comp (contDiff_const.prodMk contDiff_snd)
  have hr : ContDiff ℝ ∞ fun x : ℝ × ℝ => n - (slotPath w κ d 1 k x.2).re :=
    contDiff_const.sub (Complex.reCLM.contDiff.comp hq)
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact hr.mul (((contDiff_const.sub contDiff_fst).mul (Real.contDiff_cos.comp contDiff_snd)).add
      (contDiff_fst.mul (contDiff_flatCos.comp (Real.contDiff_cos.comp contDiff_snd))))
  · exact hr.mul (Real.contDiff_sin.comp contDiff_snd)
  · exact (Complex.imCLM.contDiff.comp hq).neg

theorem periodic_flatCurve (s : ℝ) (k : Fin n) :
    Function.Periodic (flatCurve w κ d s k) (2 * Real.pi) := fun u => by
  simp only [flatCurve, slotPath_add_two_pi, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem deriv_flatCurve_ne_zero (hw : strandPerm w = 1) (hd : 0 ≤ d) (hd' : d ≤ 1 / 30) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (k : Fin n) (u : ℝ) : deriv (flatCurve w κ d s k) u ≠ 0 := by
  have hq : Differentiable ℝ (slotPath w κ d 1 k) :=
    ((contDiff_slotPath hw hd hd' k).comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp)
  have hre : Differentiable ℝ fun u => (slotPath w κ d 1 k u).re :=
    Complex.reCLM.differentiable.comp hq
  have him : Differentiable ℝ fun u => (slotPath w κ d 1 k u).im :=
    Complex.imCLM.differentiable.comp hq
  have hf : Differentiable ℝ flatCos := contDiff_flatCos.differentiable (by simp)
  exact deriv_mk3_ne_zero (by fun_prop) (by fun_prop) (by fun_prop)
    ((flat_deriv_ne_zero hw hd hd' hs k u).imp_right .inl)

theorem eq_of_flatCurve_eq (hd : 0 ≤ d) (hd' : d ≤ 1 / 30) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (j k : Fin n) (u v : ℝ)
    (h : flatCurve w κ d s j u = flatCurve w κ d s k v) :
    j = k ∧ ∃ m : ℤ, u - v = m * (2 * Real.pi) := by
  have hc := fun i : Fin 3 => congrFun (congrArg (WithLp.ofLp (p := 2)) h) i
  exact eq_of_flat_eq hd hd' hs (hc 0) (hc 1) (neg_injective (hc 2))

/-- **The closed braid in one-bridge position.**  The closed braid of a pure braid is isotopic to a
link whose component `k` runs below the page along the image under the monodromy of a line below the
slot `k`, then above the page along the line above the slot, and closes up round the axis. -/
theorem exists_bridgeLink (κ : Fin n → ℤ) (hw : strandPerm w = 1) (hd : 0 ≤ d) (hd' : d ≤ 1 / 30)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : IsClosedBraidFrom w id L) :
    ∃ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      L.IsotopicB K ∧ ∀ k u, K k u = !₂[-(slotPath w κ d 1 k u).im,
        (n - (slotPath w κ d 1 k u).re) * flatCos (Real.cos u),
        (n - (slotPath w κ d 1 k u).re) * Real.sin u] := by
  have hsm : ∀ s k, ContDiff ℝ ∞ (flatCurve w κ d s k) := fun s k => by
    have h : ContDiff ℝ ∞ fun u : ℝ => (s, u) := contDiff_const.prodMk contDiff_id
    simpa only [Function.comp_def] using (contDiff_flatCurve (κ := κ) hw hd hd' k).comp h
  let F₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n :=
    Knot.Link.ofContDiff (flatCurve w κ d 0) (hsm 0) (periodic_flatCurve 0)
      (deriv_flatCurve_ne_zero hw hd hd' ⟨le_rfl, zero_le_one⟩)
      (eq_of_flatCurve_eq hd hd' ⟨le_rfl, zero_le_one⟩)
  let F₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n :=
    Knot.Link.ofContDiff (flatCurve w κ d 1) (hsm 1) (periodic_flatCurve 1)
      (deriv_flatCurve_ne_zero hw hd hd' ⟨zero_le_one, le_rfl⟩)
      (eq_of_flatCurve_eq hd hd' ⟨zero_le_one, le_rfl⟩)
  have hper : ∀ k : Fin n, Function.minimalPeriod (strandPerm w) k = 1 := fun k => by
    rw [hw, Equiv.Perm.coe_one, Function.minimalPeriod_id]
  have h1 : L.IsotopicB F₀ := by
    refine isotopic_of_confHomotopic (confHomotopic_strandPos_slotPath (κ := κ) hw hd hd') id hL.1
      L F₀ hL.2 fun k u => ?_
    simp only [id, hper, Nat.cast_one, one_mul]
    change flatCurve w κ d 0 k u = _
    simp [flatCurve, cyl]
  have h2 : F₀.IsotopicB F₁ :=
    Knot.Link.isotopic_of_curveFamily F₀ F₁ (flatCurve w κ d) (contDiff_flatCurve hw hd hd')
      (fun s _ k => periodic_flatCurve s k)
      (fun s hs k u => deriv_flatCurve_ne_zero hw hd hd' hs k u)
      (fun s hs j k u v h => eq_of_flatCurve_eq hd hd' hs j k u v h)
      (fun _ _ => rfl) fun _ _ => rfl
  obtain ⟨K, hK, h3⟩ := F₁.exists_isotopic_cycleCoord
  refine ⟨K, (h1.trans h2).trans h3, fun k u => (hK k u).trans ?_⟩
  change !₂[flatCurve w κ d 1 k u 2, flatCurve w κ d 1 k u 0, flatCurve w κ d 1 k u 1] = _
  simp [flatCurve]

end FurtherProofs.KuperbergHennings

end
