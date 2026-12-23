/-
The linking numbers of the core circles of the twisted bands with their push-offs.
-/
import Canon.Lemmas.Knot.CassonGordon.TwistMaps
import Canon.Lemmas.Knot.GaussLinking
import Canon.Lemmas.Tangle.FramedLinking
import Canon.Lemmas.Analysis.GaussLinking.DiagonalReflection

/-!
# The linking numbers in the twisted bands

Twisting keeps the two core circles of the bands pointwise and turns their push-offs.  The
linking numbers of the core circles with the turned push-offs are computed from the value for a
curve that winds around a round circle.

## Main results

* `Knot.TwistModel.linkingIntegral_bottom_bottom`: `n` for the circle at height `-1` with its
  push-off.
* `Knot.TwistModel.linkingIntegral_side_side`: `-1` for the other circle.
* `Knot.TwistModel.linkingIntegral_side_bottom`, `Knot.TwistModel.linkingIntegral_bottom_side`:
  `-1` and `0` for the two mixed pairs.
-/

open scoped ContDiff Topology
open Real Set Filter

noncomputable section

namespace Knot.TwistModel

variable {n : ℤ} {δ κ t : ℝ}

/-! ### The angle of a turned push-off as a function of the parameter -/

/-- The part of a full turn reached along one circuit, starting with a full turn. -/
def circuitTurn (κ s : ℝ) : ℝ :=
  if s ≤ π / 2 then 1 else if s < 3 * π / 2 then smoothTransition (1 / 2 + κ * sin s) else 0

/-- A continuous choice of the angle of a push-off that is turned `n` times in a slab. -/
def turnLift (κ : ℝ) (n : ℤ) (t : ℝ) : ℝ :=
  2 * π * n * (circuitTurn κ (t - 2 * π * ⌊t / (2 * π)⌋) - ⌊t / (2 * π)⌋)

theorem half_le_sin {s : ℝ} (h1 : π / 2 ≤ s) (h2 : s ≤ 5 * π / 6) : 1 / 2 ≤ sin s := by
  rw [← sin_pi_sub, ← sin_pi_div_six]
  exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith)

theorem sin_le_neg_half {s : ℝ} (h1 : 7 * π / 6 ≤ s) (h2 : s ≤ 3 * π / 2) :
    sin s ≤ -(1 / 2) := by
  have := sin_le_sin_of_le_of_le_pi_div_two (show -(π / 2) ≤ π / 6 by linarith [pi_pos])
    (show s - π ≤ π / 2 by linarith) (show π / 6 ≤ s - π by linarith)
  rw [sin_pi_div_six, sin_sub_pi] at this
  linarith

theorem circuitTurn_of_le (hκ : 1 ≤ κ) {s : ℝ} (h : s ≤ 5 * π / 6) : circuitTurn κ s = 1 := by
  rw [circuitTurn]
  split_ifs with h1 h2
  · rfl
  · refine smoothTransition.one_of_one_le ?_
    nlinarith [half_le_sin (not_le.1 h1).le h]
  · linarith [pi_pos]

theorem circuitTurn_of_ge (hκ : 1 ≤ κ) {s : ℝ} (h : 7 * π / 6 ≤ s) : circuitTurn κ s = 0 := by
  rw [circuitTurn]
  split_ifs with h1 h2
  · linarith [pi_pos]
  · refine smoothTransition.zero_of_nonpos ?_
    nlinarith [sin_le_neg_half h h2.le]
  · rfl

theorem circuitTurn_of_mem {s : ℝ} (h1 : π / 2 < s) (h2 : s < 3 * π / 2) :
    circuitTurn κ s = smoothTransition (1 / 2 + κ * sin s) := by
  rw [circuitTurn, if_neg h1.not_ge, if_pos h2]

theorem contDiff_circuitTurn (hκ : 1 ≤ κ) : ContDiff ℝ ∞ (circuitTurn κ) := by
  rw [contDiff_iff_contDiffAt]
  intro s
  rcases lt_or_ge s (5 * π / 6) with h | h
  · exact (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Iio.mem_nhds h) fun u hu => circuitTurn_of_le hκ (le_of_lt hu))
  rcases lt_or_ge (7 * π / 6) s with h' | h'
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Ioi.mem_nhds h') fun u hu => circuitTurn_of_ge hκ (le_of_lt hu))
  exact (smoothTransition.contDiff.comp (contDiff_const.add
    (contDiff_const.mul contDiff_sin))).contDiffAt.congr_of_eventuallyEq
      (eventually_of_mem (Ioo_mem_nhds (show π / 2 < s by linarith [pi_pos])
        (show s < 3 * π / 2 by linarith [pi_pos])) fun u hu => circuitTurn_of_mem hu.1 hu.2)

theorem turnLift_eq (hκ : 1 ≤ κ) (n m : ℤ) {s : ℝ} (h1 : -(π / 2) < s) (h2 : s < 5 * π / 2) :
    turnLift κ n (2 * π * m + s) = 2 * π * n * (circuitTurn κ s - m) := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hfl : ∀ j : ℤ, (0 : ℝ) ≤ s - 2 * π * j → s - 2 * π * j < 2 * π →
      ⌊(2 * π * m + s) / (2 * π)⌋ = m + j := fun j a b => by
    rw [Int.floor_eq_iff, le_div_iff₀ h2π, div_lt_iff₀ h2π]
    push_cast
    constructor <;> linarith
  rcases lt_or_ge s 0 with h | h
  · rw [turnLift, hfl (-1) (by push_cast; linarith) (by push_cast; linarith),
      circuitTurn_of_ge hκ (by push_cast; linarith), circuitTurn_of_le hκ (by linarith)]
    push_cast; ring
  rcases lt_or_ge s (2 * π) with h' | h'
  · rw [turnLift, hfl 0 (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring_nf
  · rw [turnLift, hfl 1 (by push_cast; linarith) (by push_cast; linarith),
      circuitTurn_of_le hκ (by push_cast; linarith), circuitTurn_of_ge hκ (by linarith)]
    push_cast; ring

theorem turnLift_add_two_pi (κ : ℝ) (n : ℤ) (t : ℝ) :
    turnLift κ n (t + 2 * π) = turnLift κ n t - 2 * π * n := by
  rw [turnLift, turnLift, show (t + 2 * π) / (2 * π) = t / (2 * π) + 1 by field_simp,
    Int.floor_add_one]
  push_cast
  ring_nf

theorem exists_floor_rep (t : ℝ) :
    ∃ (m : ℤ) (s : ℝ), t = 2 * π * m + s ∧ 0 ≤ s ∧ s < 2 * π := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  refine ⟨⌊t / (2 * π)⌋, t - 2 * π * ⌊t / (2 * π)⌋, by ring, ?_, ?_⟩
  · have := (le_div_iff₀ h2π).1 (Int.floor_le (t / (2 * π)))
    linarith
  · have := (div_lt_iff₀ h2π).1 (Int.lt_floor_add_one (t / (2 * π)))
    linarith

theorem contDiff_turnLift (hκ : 1 ≤ κ) (n : ℤ) : ContDiff ℝ ∞ (turnLift κ n) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  obtain ⟨m, s, rfl, h0, h1⟩ := exists_floor_rep t
  have h : ContDiff ℝ ∞ fun u => 2 * π * n * (circuitTurn κ (u - 2 * π * m) - m) :=
    contDiff_const.mul (((contDiff_circuitTurn hκ).comp
      (contDiff_id.sub contDiff_const)).sub contDiff_const)
  refine h.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (show 2 * π * m - π / 2 < 2 * π * m + s by linarith [pi_pos])
    (show 2 * π * m + s < 2 * π * m + 5 * π / 2 by linarith [pi_pos])] with u hu
  have e := turnLift_eq hκ n m (s := u - 2 * π * m) (by linarith [hu.1]) (by linarith [hu.2])
  rwa [add_sub_cancel] at e

theorem cos_sin_two_pi_mul_sub (n m : ℤ) (x : ℝ) :
    cos (2 * π * n * (x - m)) = cos (2 * π * n * x) ∧
      sin (2 * π * n * (x - m)) = sin (2 * π * n * x) := by
  rw [show 2 * π * n * (x - m) = 2 * π * n * x - ((n * m : ℤ) : ℝ) * (2 * π) by push_cast; ring]
  exact ⟨cos_sub_int_mul_two_pi _ _, sin_sub_int_mul_two_pi _ _⟩

/-- On the half of the circle in the slab the angle is the angle of the twist, and it is a
multiple of a full turn elsewhere. -/
theorem cos_sin_turnLift (hκ : 1 ≤ κ) (n : ℤ) (t : ℝ) :
    (cos t < 0 → cos (turnLift κ n t) = cos (2 * π * n * smoothTransition (1 / 2 + κ * sin t)) ∧
      sin (turnLift κ n t) = sin (2 * π * n * smoothTransition (1 / 2 + κ * sin t))) ∧
    (0 ≤ cos t → cos (turnLift κ n t) = 1 ∧ sin (turnLift κ n t) = 0) := by
  obtain ⟨m, s, rfl, h0, h1⟩ := exists_floor_rep t
  have hp := pi_pos
  have hc : cos (2 * π * m + s) = cos s := by
    rw [add_comm, mul_comm (2 * π) (m : ℝ), cos_add_int_mul_two_pi]
  have hs : sin (2 * π * m + s) = sin s := by
    rw [add_comm, mul_comm (2 * π) (m : ℝ), sin_add_int_mul_two_pi]
  rw [hc, hs, turnLift_eq hκ n m (by linarith) (by linarith), (cos_sin_two_pi_mul_sub n m _).1,
    (cos_sin_two_pi_mul_sub n m _).2]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have a : π / 2 < s := by
      by_contra hle
      linarith [cos_nonneg_of_mem_Icc ⟨show -(π / 2) ≤ s by linarith, not_lt.1 hle⟩]
    have b : s < 3 * π / 2 := by
      by_contra hle
      have := cos_nonneg_of_mem_Icc (x := s - 2 * π)
        ⟨show -(π / 2) ≤ s - 2 * π by linarith, by linarith⟩
      rw [cos_sub_two_pi] at this
      linarith
    rw [circuitTurn_of_mem a b]
    exact ⟨rfl, rfl⟩
  · by_cases a : π / 2 < s
    · have b : 3 * π / 2 ≤ s := by
        by_contra hlt
        linarith [cos_neg_of_pi_div_two_lt_of_lt a (show s < π + π / 2 by linarith)]
      rw [circuitTurn_of_ge hκ (by linarith)]
      simp
    · rw [circuitTurn_of_le hκ (by linarith), mul_one]
      exact cos_sin_int_mul_two_pi n

/-! ### A curve winding around the plane unit circle -/

/-- The curve at distance `δ` from the plane unit circle in the direction of angle `ψ`. -/
def windingModel (ψ : ℝ → ℝ) (δ t : ℝ) : ℝ × ℝ × ℝ :=
  ((1 + δ * sin (ψ t)) * cos t, (1 + δ * sin (ψ t)) * sin t, δ * cos (ψ t))

theorem planeCircle_ne_windingModel (ψ : ℝ → ℝ) (h0 : 0 < δ) (h1 : δ ≤ 1) (s t : ℝ) :
    GaussLinking.planeCircle s ≠ windingModel ψ δ t := by
  intro h
  simp only [GaussLinking.planeCircle, windingModel, Prod.mk.injEq] at h
  obtain ⟨ha, hb, hc⟩ := h
  have hc0 : cos (ψ t) = 0 := by
    rcases mul_eq_zero.1 hc.symm with h | h
    · linarith
    · exact h
  have h2 : (1 + δ * sin (ψ t)) ^ 2 = 1 := by
    linear_combination sin_sq_add_cos_sq s - (cos s + (1 + δ * sin (ψ t)) * cos t) * ha -
      (sin s + (1 + δ * sin (ψ t)) * sin t) * hb -
      (1 + δ * sin (ψ t)) ^ 2 * sin_sq_add_cos_sq t
  rcases sq_eq_one_iff.1 (show sin (ψ t) ^ 2 = 1 by rw [sin_sq, hc0]; ring) with h | h <;>
    rw [h] at h2 <;> nlinarith

/-- A curve turning `k` times around the plane unit circle has linking integral `4πk` with it. -/
theorem gaussLinking_windingModel {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {k : ℤ}
    (hper : ∀ t, ψ (t + 2 * π) = ψ t + 2 * π * k) (h0 : 0 < δ) (h1 : δ ≤ 1) :
    GaussLinking.gaussLinking (2 * π) GaussLinking.planeCircle (windingModel ψ δ) = 4 * π * k := by
  rw [← FramedTangleB.gaussLinking_planeCircle_windingCurve k h0 h1]
  have hw : windingModel (fun t => (k : ℝ) * t) δ = FramedTangleB.windingCurve k δ := rfl
  rw [← hw]
  have hfam : ContDiff ℝ 2 fun p : ℝ × ℝ => (1 - p.1) * ψ p.2 + p.1 * ((k : ℝ) * p.2) :=
    ((contDiff_const.sub contDiff_fst).mul ((hψ.of_le ENat.LEInfty.out).comp contDiff_snd)).add
      (contDiff_fst.mul (contDiff_const.mul contDiff_snd))
  have key := GaussLinking.gaussLinking_eq_of_smooth_family (T := 2 * π)
    (g₁ := fun _ s => GaussLinking.planeCircle s)
    (g₂ := fun u t => windingModel (fun t => (1 - u) * ψ t + u * ((k : ℝ) * t)) δ t)
    (GaussLinking.contDiff_planeCircle.comp contDiff_snd)
    ((((contDiff_const.add (contDiff_const.mul hfam.sin)).mul (contDiff_snd.cos))).prodMk
      (((contDiff_const.add (contDiff_const.mul hfam.sin)).mul (contDiff_snd.sin)).prodMk
        (contDiff_const.mul hfam.cos)))
    (fun _ => GaussLinking.periodic_planeCircle)
    (fun u t => by
      have e : (1 - u) * ψ (t + 2 * π) + u * ((k : ℝ) * (t + 2 * π)) =
          (1 - u) * ψ t + u * ((k : ℝ) * t) + (k : ℝ) * (2 * π) := by rw [hper]; ring
      simp only [windingModel, e, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi, cos_add_two_pi,
        sin_add_two_pi])
    (fun u s t => planeCircle_ne_windingModel _ h0 h1 s t) 0 1
  simpa using key

/-! ### The two core circles and their push-offs -/

theorem radius_bottomPoint (z : ℝ) (t : ℝ) : radius !₂[2 * cos t, 2 * sin t, z] = 2 := by
  have hs : (2 * cos t) ^ 2 + (2 * sin t) ^ 2 = 2 ^ 2 := by
    linear_combination 4 * sin_sq_add_cos_sq t
  have h := sq_radius (p := !₂[2 * cos t, 2 * sin t, z]) (by simpa using (by rw [hs]; norm_num :
    (1 : ℝ) / 2 ≤ (2 * cos t) ^ 2 + (2 * sin t) ^ 2))
  exact (sq_eq_sq₀ (radius_pos _).le two_pos.le).1 (h.trans hs)

theorem radius_planePoint {x : ℝ} (hx : 1 ≤ x) (z : ℝ) : radius !₂[x, 0, z] = x := by
  have h := sq_radius (p := !₂[x, 0, z]) (by simpa using (by nlinarith :
    (1 : ℝ) / 2 ≤ x ^ 2))
  refine (sq_eq_sq₀ (radius_pos _).le (by linarith)).1 (h.trans ?_)
  simp

theorem normal_bottomCircle (t : ℝ) : normal (bottomCircle t) = !₂[0, 0, 1] := by
  rw [normal, bottomCircle, radius_bottomPoint]
  simp

theorem normal_sideCircle (t : ℝ) : normal (sideCircle t) = !₂[-sin t, 0, cos t] := by
  rw [normal, sideCircle, radius_planePoint (by linarith [neg_one_le_sin t])]
  have h : (2 : ℝ) + sin t ≠ 0 := by linarith [neg_one_le_sin t]
  ext i
  fin_cases i <;> simp [h]

/-- The push-off of the circle at height `-1`. -/
def bottomPush (δ t : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[2 * cos t, 2 * sin t, -1 + δ]

/-- The push-off of the circle in the plane `y = 0`. -/
def sidePush (δ t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 + (1 - δ) * sin t, 0, -((1 - δ) * cos t)]

theorem bottomCircle_add_smul (δ t : ℝ) :
    bottomCircle t + δ • normal (bottomCircle t) = bottomPush δ t := by
  rw [normal_bottomCircle]
  ext i
  fin_cases i <;> simp [bottomCircle, bottomPush]

theorem sideCircle_add_smul (δ t : ℝ) :
    sideCircle t + δ • normal (sideCircle t) = sidePush δ t := by
  rw [normal_sideCircle]
  ext i
  fin_cases i <;> simp [sideCircle, sidePush] <;> ring

theorem sideHeight_lower {x : ℝ} (h : |x - 2| < 1 / 2) : 17 / 20 ≤ sideHeight x := by
  obtain ⟨a, b⟩ := abs_lt.1 h
  refine le_sqrt_of_sq_le ?_
  nlinarith

theorem notMem_sideRegion_of_nonpos {p : EuclideanSpace ℝ (Fin 3)} (hz : p 2 ≤ 0) :
    p ∉ sideRegion := fun h => by
  have := sideHeight_lower h.1
  nlinarith [h.2, sq_nonneg (p 1)]

theorem twist_eq_self {p : EuclideanSpace ℝ (Fin 3)} (hA : p ∉ bottomRegion)
    (hB : p ∉ sideRegion) (a b : ℤ) : twist a b p = p := by
  simp [twist, hA, hB]

theorem twist_bottomCircle (a b : ℤ) (t : ℝ) : twist a b (bottomCircle t) = bottomCircle t := by
  by_cases hA : bottomCircle t ∈ bottomRegion
  · rw [twist_of_bottom hA, bottomRot, bottomRadius]
    have : radius (bottomCircle t) = 2 := radius_bottomPoint _ t
    rw [this]
    ext i
    fin_cases i <;> simp [bottomCircle]
  · exact twist_eq_self hA (notMem_sideRegion_of_nonpos (by simp [bottomCircle])) a b

theorem twist_sideCircle (a b : ℤ) (t : ℝ) : twist a b (sideCircle t) = sideCircle t := by
  have hA : sideCircle t ∉ bottomRegion := fun h => by
    have := h.1
    simp [sideCircle] at this
    linarith [neg_one_le_sin t]
  by_cases hB : sideCircle t ∈ sideRegion
  · rw [twist_of_side hB]
    have hz : 0 < -cos t := not_le.1 fun h => notMem_sideRegion_of_nonpos
      (by simpa [sideCircle] using h) hB
    have hW : sideHeight (sideCircle t 0) = -cos t := by
      rw [sideHeight, show sideCircle t 0 = 2 + sin t from rfl, add_sub_cancel_left,
        show 1 - sin t ^ 2 = (-cos t) ^ 2 by rw [neg_sq, cos_sq'], sqrt_sq hz.le]
    ext i
    fin_cases i <;> simp [sideRot, sideCircle] <;> simp [sideCircle] at hW <;> simp [hW]
  · exact twist_eq_self hA hB a b

/-- The turned push-off of the circle at height `-1`. -/
theorem twist_bottomPush (h0 : 0 < δ) (h1 : δ < 1 / 10) (a b : ℤ) (t : ℝ) :
    twist a b (bottomPush δ t) =
      !₂[(2 - δ * sin (turnLift 1 a t)) * cos t, (2 - δ * sin (turnLift 1 a t)) * sin t,
        -1 + δ * cos (turnLift 1 a t)] := by
  have hr : radius (bottomPush δ t) = 2 := radius_bottomPoint _ t
  obtain ⟨hn, hp⟩ := cos_sin_turnLift (le_refl (1 : ℝ)) a t
  rcases lt_or_ge (cos t) 0 with h | h
  · have hA : bottomPush δ t ∈ bottomRegion := by
      refine ⟨?_, ?_⟩
      · simp [bottomPush]; linarith
      · rw [hr]; simp [bottomPush, abs_lt]; constructor <;> linarith
    have hα : bottomAngle a (bottomPush δ t) =
        2 * π * a * smoothTransition (1 / 2 + 1 * sin t) := by
      rw [bottomAngle, hr, show bottomPush δ t 1 = 2 * sin t from rfl]
      ring_nf
    rw [twist_of_bottom hA, (hn h).1, (hn h).2, bottomRot, bottomRadius, hα, hr]
    ext i
    fin_cases i <;> simp [bottomPush] <;> ring
  · have hA : bottomPush δ t ∉ bottomRegion := fun hA => by
      have := hA.1
      simp [bottomPush] at this
      linarith
    rw [twist_eq_self hA (notMem_sideRegion_of_nonpos (by simp [bottomPush]; linarith)), (hp h).1,
      (hp h).2]
    simp [bottomPush]

theorem linkingIntegral_bottom_bottom (h0 : 0 < δ) (h1 : δ < 1 / 10) (n b : ℤ) :
    linkingIntegral bottomCircle (fun t => twist n b (bottomPush δ t)) = 4 * π * n := by
  have e := gaussLinking_windingModel (ψ := fun t => -turnLift 1 n t) (k := n) (δ := δ / 2)
    (contDiff_turnLift le_rfl n).neg (fun t => by rw [turnLift_add_two_pi]; ring)
    (by linarith) (by linarith)
  rw [← e, ← GaussLinking.gaussLinking_const_smul (k := 2) two_pos,
    ← GaussLinking.gaussLinking_add_const _ _ _ ((0, 0, -1) : ℝ × ℝ × ℝ)]
  unfold linkingIntegral
  congr 1
  · funext t
    simp only [coords3_apply, bottomCircle, GaussLinking.planeCircle, Prod.smul_mk, Prod.mk_add_mk,
      smul_eq_mul, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
  · funext t
    show coords3 (twist n b (bottomPush δ t)) = _
    rw [twist_bottomPush h0 h1]
    simp only [coords3_apply, windingModel, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
      Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, sin_neg,
      cos_neg]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring

/-- The model of the turned push-off of the circle in the plane `y = 0`. -/
def sideModel (δ t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 + (1 - δ * cos (turnLift (5 * (1 - δ)) (-1) t)) * sin t,
    δ * sin (turnLift (5 * (1 - δ)) (-1) t),
    -((1 - δ * cos (turnLift (5 * (1 - δ)) (-1) t)) * cos t)]

/-- The turned push-off of the circle in the plane `y = 0`: either it is not moved, or it is
turned about a point above it by the angle of the model. -/
theorem twist_sidePush (h0 : 0 < δ) (h1 : δ < 1 / 10) (a : ℤ) (t : ℝ) :
    (twist a (-1) (sidePush δ t) = sidePush δ t ∧ sidePush δ t = sideModel δ t) ∨
    ∃ c w : ℝ, 0 < w ∧ cos t < 0 ∧ |(1 - δ) * sin t| < 1 / 2 ∧
      c = -((1 - δ) * cos t) + w ∧ -cos t ≤ c ∧
      twist a (-1) (sidePush δ t) = !₂[2 + (1 - δ) * sin t,
        w * sin (turnLift (5 * (1 - δ)) (-1) t),
        c - w * cos (turnLift (5 * (1 - δ)) (-1) t)] := by
  have hA : sidePush δ t ∉ bottomRegion := fun h => by
    have := h.1
    simp [sidePush] at this
    nlinarith [neg_one_le_sin t, sin_le_one t]
  obtain ⟨hn, hp⟩ := cos_sin_turnLift (show 1 ≤ 5 * (1 - δ) by linarith) (-1) t
  have still : cos (turnLift (5 * (1 - δ)) (-1) t) = 1 →
      sin (turnLift (5 * (1 - δ)) (-1) t) = 0 → sidePush δ t = sideModel δ t := fun a b => by
    simp [sidePush, sideModel, a, b]
  rcases le_or_gt 0 (cos t) with h | h
  · left
    refine ⟨twist_eq_self hA (notMem_sideRegion_of_nonpos ?_) a (-1), still (hp h).1 (hp h).2⟩
    simp [sidePush]
    nlinarith
  rcases le_or_gt (1 / 2) |(1 - δ) * sin t| with hs | hs
  · left
    refine ⟨twist_eq_self hA (fun hB => hs.not_gt ?_) a (-1), ?_⟩
    · simpa [sidePush] using hB.1
    · have hσ : cos (2 * π * ((-1 : ℤ) : ℝ) * smoothTransition (1 / 2 + 5 * (1 - δ) * sin t)) = 1 ∧
          sin (2 * π * ((-1 : ℤ) : ℝ) * smoothTransition (1 / 2 + 5 * (1 - δ) * sin t)) = 0 := by
        rcases le_abs.1 hs with h' | h'
        · rw [smoothTransition.one_of_one_le (by linarith), mul_one]
          exact cos_sin_int_mul_two_pi _
        · rw [smoothTransition.zero_of_nonpos (by linarith), mul_zero]
          simp
      exact still ((hn h).1.trans hσ.1) ((hn h).2.trans hσ.2)
  right
  set ρ := 1 - δ with hρ
  set c := sideHeight (2 + ρ * sin t) with hc
  have hbd : |2 + ρ * sin t - 2| < 1 / 2 := by rwa [add_sub_cancel_left]
  have hc0 : 17 / 20 ≤ c := sideHeight_lower hbd
  have hc2 : c ^ 2 = 1 - (ρ * sin t) ^ 2 := by
    rw [hc, sideHeight, sq_sqrt (by nlinarith [sq_lt_sq' (abs_lt.1 hs).1 (abs_lt.1 hs).2]),
      add_sub_cancel_left]
  have hρ0 : 0 ≤ ρ := by linarith
  have hle : -cos t ≤ c := by
    refine (le_sqrt (by linarith) (by nlinarith [sq_lt_sq' (abs_lt.1 hs).1 (abs_lt.1 hs).2])).2 ?_
    rw [add_sub_cancel_left]
    nlinarith [sin_sq_add_cos_sq t, mul_le_mul_of_nonneg_right
      (show ρ ^ 2 ≤ 1 by nlinarith) (sq_nonneg (sin t))]
  have hw : 0 < c + ρ * cos t := by nlinarith [neg_one_le_cos t]
  have hB : sidePush δ t ∈ sideRegion := by
    refine ⟨by simpa [sidePush] using hs, ?_⟩
    simp only [sidePush, PiLp.toLp_apply, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, ← hρ, ← hc]
    have e : (c + ρ * cos t) * (c - ρ * cos t) = 1 - ρ ^ 2 := by
      linear_combination hc2 - ρ ^ 2 * sin_sq_add_cos_sq t
    have e2 : c + ρ * cos t ≤ 1 / 4 := by
      nlinarith [mul_le_mul_of_nonneg_left (show 17 / 20 ≤ c - ρ * cos t by nlinarith) hw.le]
    nlinarith
  refine ⟨c, c + ρ * cos t, hw, h, hs, by ring, hle, ?_⟩
  have hα : sideAngle (-1 : ℤ) (sidePush δ t) =
      2 * π * ((-1 : ℤ) : ℝ) * smoothTransition (1 / 2 + 5 * ρ * sin t) := by
    rw [sideAngle]
    simp only [sidePush, ← hρ, PiLp.toLp_apply, Matrix.cons_val_zero]
    ring_nf
  rw [twist_of_side hB, sideRot, hα, (hn h).1, (hn h).2]
  ext i
  fin_cases i <;> simp [sidePush, ← hρ, ← hc] <;> ring

theorem periodic_sidePush (δ : ℝ) : Function.Periodic (sidePush δ) (2 * π) := fun t => by
  simp [sidePush]

theorem periodic_bottomCircle : Function.Periodic bottomCircle (2 * π) := fun t => by
  simp [bottomCircle]

theorem periodic_sideCircle : Function.Periodic sideCircle (2 * π) := fun t => by
  simp [sideCircle]

theorem contDiff_bottomCircle : ContDiff ℝ ∞ bottomCircle := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [bottomCircle] <;> fun_prop

theorem contDiff_sideCircle : ContDiff ℝ ∞ sideCircle := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [sideCircle] <;> fun_prop

theorem contDiff_sidePush (δ : ℝ) : ContDiff ℝ ∞ (sidePush δ) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [sidePush] <;> fun_prop

theorem contDiff_bottomPush (δ : ℝ) : ContDiff ℝ ∞ (bottomPush δ) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [bottomPush] <;> fun_prop

theorem sidePush_mem_twistDomain (h0 : 0 < δ) (h1 : δ < 1 / 10) (t : ℝ) :
    sidePush δ t ∈ twistDomain := by
  by_cases hB : sidePush δ t ∈ sideRegion
  · exact Or.inl (Or.inr hB)
  refine Or.inr ⟨Or.inl ?_, ?_⟩
  · simp [sidePush]; nlinarith [neg_one_le_sin t, sin_le_one t]
  rcases le_or_gt |sidePush δ t 0 - 2| (1 / 10) with h | h
  · right
    refine lt_of_le_of_ne (not_lt.1 fun hh => hB ⟨by linarith, hh⟩) fun he => ?_
    rcases le_or_gt 0 (cos t) with hc | hc
    · have := sideHeight_lower (show |sidePush δ t 0 - 2| < 1 / 2 by linarith)
      simp [sidePush] at he this
      nlinarith [mul_nonneg (show 0 ≤ 1 - δ by linarith) hc]
    · have hc0 := sideHeight_lower (show |sidePush δ t 0 - 2| < 1 / 2 by linarith)
      simp [sidePush] at he hc0 h
      rw [← abs_mul] at h
      have hc1 : sideHeight (2 + (1 - δ) * sin t) ≤ 1 :=
        sqrt_le_one.2 (by linarith [sq_nonneg (2 + (1 - δ) * sin t - 2)])
      have h2 : ((1 - δ) * sin t) ^ 2 ≤ 1 / 100 := by
        have := sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
        norm_num at this ⊢
        linarith
      have hρ : 4 / 5 ≤ (1 - δ) ^ 2 := by nlinarith
      have hS : sin t ^ 2 ≤ 1 / 50 := by
        nlinarith [mul_le_mul_of_nonneg_right hρ (sq_nonneg (sin t))]
      have hC : 19 / 20 ≤ -cos t := by nlinarith [sin_sq_add_cos_sq t]
      nlinarith [mul_le_mul_of_nonneg_left hC (show 0 ≤ 1 - δ by linarith),
        mul_le_mul_of_nonneg_left (show -cos t ≤ 1 by linarith [neg_one_le_cos t])
          (show 0 ≤ 1 - δ by linarith)]
  · exact Or.inl h

theorem bottomPush_mem_twistDomain (h0 : 0 < δ) (h1 : δ < 1 / 10) (t : ℝ) :
    bottomPush δ t ∈ twistDomain := by
  have hr : radius (bottomPush δ t) = 2 := radius_bottomPoint _ t
  by_cases hA : bottomPush δ t ∈ bottomRegion
  · exact Or.inl (Or.inl hA)
  refine Or.inr ⟨?_, ?_⟩
  · rcases lt_trichotomy (cos t) 0 with h | h | h
    · refine absurd ⟨?_, ?_⟩ hA
      · simp [bottomPush]; linarith
      · rw [hr]; simp [bottomPush, abs_lt]; constructor <;> linarith
    · refine Or.inr (Or.inr ?_)
      rw [hr]
      have : |sin t| = 1 := by
        rw [← sqrt_sq_eq_abs, sin_sq, h]; simp
      simp [bottomPush, abs_mul, this]
    · exact Or.inl (by simp [bottomPush]; linarith)
  · rcases le_or_gt |bottomPush δ t 0 - 2| (1 / 10) with h | h
    · right
      have := sideHeight_lower (show |bottomPush δ t 0 - 2| < 1 / 2 by linarith)
      simp [bottomPush] at this ⊢
      nlinarith [sq_nonneg (sin t)]
    · exact Or.inl h

theorem contDiff_twist_sidePush (h0 : 0 < δ) (h1 : δ < 1 / 10) (a b : ℤ) :
    ContDiff ℝ ∞ fun t => twist a b (sidePush δ t) :=
  (contDiffOn_twist a b).comp_contDiff (contDiff_sidePush δ) (sidePush_mem_twistDomain h0 h1)

theorem contDiff_twist_bottomPush (h0 : 0 < δ) (h1 : δ < 1 / 10) (a b : ℤ) :
    ContDiff ℝ ∞ fun t => twist a b (bottomPush δ t) :=
  (contDiffOn_twist a b).comp_contDiff (contDiff_bottomPush δ) (bottomPush_mem_twistDomain h0 h1)

theorem periodic_sideModel (δ : ℝ) : Function.Periodic (sideModel δ) (2 * π) := fun t => by
  simp only [sideModel, turnLift_add_two_pi, cos_add_two_pi, sin_add_two_pi]
  rw [mul_comm (2 * π) ((-1 : ℤ) : ℝ), cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]

theorem contDiff_sideModel (h1 : δ < 1 / 10) : ContDiff ℝ ∞ (sideModel δ) := by
  have h := contDiff_turnLift (show 1 ≤ 5 * (1 - δ) by linarith) (-1)
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [sideModel] <;> fun_prop

theorem linkingIntegral_sideModel (h0 : 0 < δ) (h1 : δ < 1 / 10) :
    linkingIntegral sideCircle (sideModel δ) = -(4 * π) := by
  set ψ : ℝ → ℝ := fun θ => -turnLift (5 * (1 - δ)) (-1) (θ + π / 2) - π / 2 with hψd
  have hψ : ContDiff ℝ ∞ ψ :=
    (((contDiff_turnLift (by linarith) (-1)).comp (contDiff_id.add contDiff_const)).neg).sub
      contDiff_const
  have hψp : ∀ t, ψ (t + 2 * π) = ψ t + 2 * π * ((-1 : ℤ) : ℝ) := fun t => by
    simp only [hψd]
    rw [show t + 2 * π + π / 2 = t + π / 2 + 2 * π by ring, turnLift_add_two_pi]
    ring
  have e := gaussLinking_windingModel hψ hψp h0 (by linarith)
  have hper : Function.Periodic (windingModel ψ δ) (2 * π) := fun t => by
    simp only [windingModel, hψp, cos_add_two_pi, sin_add_two_pi]
    rw [mul_comm (2 * π) ((-1 : ℤ) : ℝ), cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  have hsm : ContDiff ℝ 2 (windingModel ψ δ) := by
    have := hψ.of_le (ENat.LEInfty.out : (2 : WithTop ℕ∞) ≤ ∞)
    unfold windingModel
    fun_prop
  rw [show -(4 * π) = 4 * π * ((-1 : ℤ) : ℝ) by push_cast; ring, ← e,
    ← FramedTangleB.gaussLinking_quarterTurn GaussLinking.contDiff_planeCircle hsm
      GaussLinking.periodic_planeCircle hper
      (planeCircle_ne_windingModel ψ h0 (by linarith)),
    ← GaussLinking.gaussLinking_add_const _ _ _ ((2, 0, 0) : ℝ × ℝ × ℝ),
    ← GaussLinking.gaussLinking_comp_add (fun s => by
        simp only [GaussLinking.periodic_planeCircle s]) (fun t => by simp only [hper t])
      (-(π / 2)) (-(π / 2))]
  unfold linkingIntegral
  congr 1
  · funext t
    simp only [coords3_apply, sideCircle, GaussLinking.planeCircle, FramedTangleB.quarterTurn,
      Prod.mk_add_mk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
      ← sub_eq_add_neg, cos_sub_pi_div_two, sin_sub_pi_div_two]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring
  · funext t
    simp only [coords3_apply, sideModel, windingModel, FramedTangleB.quarterTurn, hψd,
      Prod.mk_add_mk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
      ← sub_eq_add_neg, cos_sub_pi_div_two, sin_sub_pi_div_two, sub_add_cancel, sin_neg, cos_neg]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> first | ring1 | (left; ring)

theorem linkingIntegral_side_side (h0 : 0 < δ) (h1 : δ < 1 / 10) (a : ℤ) :
    linkingIntegral sideCircle (fun t => twist a (-1) (sidePush δ t)) = -(4 * π) := by
  rw [← linkingIntegral_sideModel h0 h1]
  have hσ2 : ContDiff ℝ 2 fun p : ℝ × ℝ => smoothTransition p.1 :=
    smoothTransition.contDiff.comp contDiff_fst
  have key := linkingIntegral_eq_of_contDiff_family (g₁ := fun _ s => sideCircle s)
    (g₂ := fun u t => (1 - smoothTransition u) • twist a (-1) (sidePush δ t) +
      smoothTransition u • sideModel δ t)
    ((contDiff_sideCircle.comp contDiff_snd).of_le ENat.LEInfty.out)
    (((contDiff_const.sub hσ2).smul (((contDiff_twist_sidePush h0 h1 a (-1)).comp
      contDiff_snd).of_le ENat.LEInfty.out)).add
      (hσ2.smul (((contDiff_sideModel h1).comp contDiff_snd).of_le ENat.LEInfty.out)))
    (fun _ => periodic_sideCircle)
    (fun u t => by simp only [periodic_sidePush δ t, periodic_sideModel δ t])
    (fun u s t h => by
      set v := smoothTransition u
      have hv0 : 0 ≤ v := smoothTransition.nonneg _
      have hv1 : v ≤ 1 := smoothTransition.le_one _
      rcases twist_sidePush h0 h1 a t with ⟨e1, e2⟩ | ⟨c, w, hw, hc, hs, hcw, hle, e1⟩
      · rw [e1, ← e2, ← add_smul, sub_add_cancel, one_smul] at h
        have a0 : 2 + sin s = 2 + (1 - δ) * sin t :=
          congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
        have a2 : -cos s = -((1 - δ) * cos t) :=
          congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
        have : (1 - δ) ^ 2 = 1 := by
          linear_combination sin_sq_add_cos_sq s - (sin s + (1 - δ) * sin t) * a0 +
            (cos s + (1 - δ) * cos t) * a2 - (1 - δ) ^ 2 * sin_sq_add_cos_sq t
        nlinarith
      rw [e1] at h
      set φ := turnLift (5 * (1 - δ)) (-1) t with hφ
      have a0 : 2 + sin s = (1 - v) * (2 + (1 - δ) * sin t) +
          v * (2 + (1 - δ * cos φ) * sin t) :=
        congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
      have a1 : 0 = (1 - v) * (w * sin φ) + v * (δ * sin φ) :=
        congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
      have a2 : -cos s = (1 - v) * (c - w * cos φ) + v * -((1 - δ * cos φ) * cos t) :=
        congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
      have hpos : 0 < (1 - v) * w + v * δ := by
        rcases hv0.eq_or_lt with hv | hv
        · rw [← hv]; linarith
        · nlinarith [mul_pos hv h0, mul_nonneg (sub_nonneg.2 hv1) hw.le]
      have hsin : sin φ = 0 := by
        have : sin φ * ((1 - v) * w + v * δ) = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right hpos.ne'
      have hs2 := sin_sq_add_cos_sq s
      have ht2 := sin_sq_add_cos_sq t
      rcases sq_eq_one_iff.1 (show cos φ ^ 2 = 1 by rw [cos_sq', hsin]; ring) with hcφ | hcφ
      · rw [hcφ] at a0 a2
        have b0 : sin s = (1 - δ) * sin t := by linarith
        have b2 : -cos s = -((1 - δ) * cos t) := by rw [a2, hcw]; ring
        have : (1 - δ) ^ 2 = 1 := by
          linear_combination hs2 - (sin s + (1 - δ) * sin t) * b0 +
            (cos s + (1 - δ) * cos t) * b2 - (1 - δ) ^ 2 * ht2
        nlinarith
      · rw [hcφ] at a0 a2
        have hcs : sin t ^ 2 < cos t ^ 2 := by
          have hρ : 4 / 5 ≤ (1 - δ) ^ 2 := by nlinarith only [h0, h1]
          have hsq := sq_lt_sq' (abs_lt.1 hs).1 (abs_lt.1 hs).2
          nlinarith only [hsq, mul_le_mul_of_nonneg_right hρ (sq_nonneg (sin t)), ht2]
        have dot : 1 < sin t * sin s + -cos t * -cos s := by
          have b0 : sin s = (1 - v) * ((1 - δ) * sin t) + v * ((1 + δ) * sin t) := by linarith
          have b2 : -cos s = (1 - v) * (c + w) + v * ((1 + δ) * -cos t) := by linarith
          rw [b0, b2]
          have e0 : (1 + δ) * -cos t ≤ c + w := by
            rw [show w = c + (1 - δ) * cos t by linarith only [hcw]]
            linarith only [hle]
          have e1 := mul_le_mul_of_nonneg_left e0 (show 0 ≤ -cos t by linarith only [hc])
          have e2 := mul_pos h0 (sub_pos.2 hcs)
          have d1 : 1 < (1 - δ) * sin t ^ 2 + -cos t * (c + w) := by
            linarith only [e1, e2, ht2]
          have e : sin t * ((1 - v) * ((1 - δ) * sin t) + v * ((1 + δ) * sin t)) +
              -cos t * ((1 - v) * (c + w) + v * ((1 + δ) * -cos t)) =
              (1 - v) * ((1 - δ) * sin t ^ 2 + -cos t * (c + w)) + v * (1 + δ) := by
            linear_combination (v * (1 + δ)) * ht2
          rw [e]
          rcases hv0.eq_or_lt with hv | hv
          · rw [← hv]; linarith only [d1]
          · have e3 := mul_le_mul_of_nonneg_left d1.le (sub_nonneg.2 hv1)
            have e4 := mul_pos hv h0
            linarith only [e3, e4]
        nlinarith only [dot, hs2, ht2, sq_nonneg (sin s - sin t), sq_nonneg (cos s - cos t)])
    0 1
  simpa [smoothTransition.zero, smoothTransition.one] using key

/-- A circle about `(2, 0, 0)` in the plane `y = 0`. -/
def sideCircleOf (R t : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[2 + R * sin t, 0, -(R * cos t)]

theorem contDiff_sideCircleOf {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 fun p : ℝ × ℝ => sideCircleOf (f p.1) p.2 := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [sideCircleOf] <;> fun_prop

theorem periodic_sideCircleOf (R : ℝ) : Function.Periodic (sideCircleOf R) (2 * π) := fun t => by
  simp [sideCircleOf]

theorem linkingIntegral_side_bottom (h0 : 0 < δ) (h1 : δ < 1 / 10) (a b : ℤ) :
    linkingIntegral sideCircle (fun t => twist a b (bottomPush δ t)) = -(4 * π) := by
  have hσ : ContDiff ℝ 2 fun p : ℝ × ℝ => smoothTransition p.1 :=
    smoothTransition.contDiff.comp contDiff_fst
  have hvm : ∀ u : ℝ, smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩
  have k1 := linkingIntegral_eq_of_contDiff_family (g₁ := fun _ s => sideCircle s)
    (g₂ := fun u t => (1 - smoothTransition u) • twist a b (bottomPush δ t) +
      smoothTransition u • bottomPush δ t)
    ((contDiff_sideCircle.comp contDiff_snd).of_le ENat.LEInfty.out)
    (((contDiff_const.sub hσ).smul (((contDiff_twist_bottomPush h0 h1 a b).comp
      contDiff_snd).of_le ENat.LEInfty.out)).add
      (hσ.smul (((contDiff_bottomPush δ).comp contDiff_snd).of_le ENat.LEInfty.out)))
    (fun _ => periodic_sideCircle)
    (fun u t => by
      have : bottomPush δ (t + 2 * π) = bottomPush δ t := by simp [bottomPush]
      simp only [this])
    (fun u s t h => by
      obtain ⟨hn, hp⟩ := cos_sin_turnLift (le_refl (1 : ℝ)) a t
      rw [twist_bottomPush h0 h1] at h
      set φ := turnLift 1 a t
      set v := smoothTransition u
      have a0 : 2 + sin s = (1 - v) * ((2 - δ * sin φ) * cos t) + v * (2 * cos t) :=
        congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
      rcases lt_or_ge (cos t) 0 with hc | hc
      · have hd : 0 ≤ 2 - δ * sin φ - 1 := by nlinarith [sin_le_one φ]
        have : 0 < (1 - v) * (2 - δ * sin φ) + v * 2 := by
          nlinarith [mul_nonneg (show 0 ≤ 1 - v by linarith [(hvm u).2]) hd, (hvm u).1]
        nlinarith [neg_one_le_sin s]
      · have a1 : 0 = (1 - v) * ((2 - δ * sin φ) * sin t) + v * (2 * sin t) :=
          congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
        have a2 : -cos s = (1 - v) * (-1 + δ * cos φ) + v * (-1 + δ) :=
          congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
        rw [(hp hc).1] at a2
        rw [(hp hc).2] at a0 a1
        have ht : sin t = 0 := by linarith
        have hct : cos t = 1 := by nlinarith [sin_sq_add_cos_sq t]
        rw [hct] at a0
        have : sin s = 0 := by linarith
        have : cos s = 1 - δ := by linarith
        nlinarith [sin_sq_add_cos_sq s])
    0 1
  simp only [smoothTransition.zero, smoothTransition.one, sub_zero, one_smul, zero_smul, add_zero,
    sub_self, zero_add] at k1
  have k2 := linkingIntegral_eq_of_contDiff_family
    (g₁ := fun u s => sideCircleOf (1 + smoothTransition u) s)
    (g₂ := fun u t => (!₂[2 * cos t, 2 * sin t, (1 - smoothTransition u) * (-1 + δ)] :
      EuclideanSpace ℝ (Fin 3)))
    (contDiff_sideCircleOf (contDiff_const.add smoothTransition.contDiff))
    (by
      rw [contDiff_euclidean]
      intro i
      fin_cases i <;> simp <;> fun_prop)
    (fun u => periodic_sideCircleOf _) (fun u t => by simp)
    (fun u s t h => by
      have hv := hvm u
      set v := smoothTransition u
      have a0 : 2 + (1 + v) * sin s = 2 * cos t :=
        congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
      have a1 : 0 = 2 * sin t := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
      have a2 : -((1 + v) * cos s) = (1 - v) * (-1 + δ) :=
        congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
      have ht : sin t = 0 := by linarith
      rcases sq_eq_one_iff.1 (show cos t ^ 2 = 1 by rw [cos_sq', ht]; ring) with hct | hct
      · rw [hct] at a0
        have : sin s = 0 := by
          have : (1 + v) * sin s = 0 := by linarith
          exact (mul_eq_zero.1 this).resolve_left (by linarith [hv.1])
        rcases sq_eq_one_iff.1 (show cos s ^ 2 = 1 by rw [cos_sq', this]; ring) with hcs | hcs <;>
          rw [hcs] at a2 <;> nlinarith [hv.1, hv.2]
      · rw [hct] at a0
        nlinarith [neg_one_le_sin s, hv.1, hv.2])
    0 1
  simp only [smoothTransition.zero, smoothTransition.one, sub_zero, one_mul, sub_self, zero_mul,
    add_zero] at k2
  have e1 : sideCircleOf 1 = sideCircle := by funext t; simp [sideCircleOf, sideCircle]
  have e2 : (fun t => (!₂[2 * cos t, 2 * sin t, -1 + δ] : EuclideanSpace ℝ (Fin 3))) =
      bottomPush δ := rfl
  rw [e1, e2] at k2
  rw [k1, k2]
  have hne : ∀ s t, hopfCurve 1 s ≠ hopfCurve 0 t := fun s t h => by
    simpa using (hopfCurve_injective h).1
  have hd := linkingIntegral_hopfCurve (show (1 : Fin 2) ≠ 0 by decide)
  rw [← hd]
  unfold linkingIntegral
  rw [← GaussLinking.gaussLinking_const_smul (k := 2) two_pos (2 * π) (fun s => coords3 (hopfCurve 1 s))
      (fun t => coords3 (hopfCurve 0 t)),
    ← GaussLinking.gaussLinking_comp_add_left
      (c₁ := fun s => (2 : ℝ) • coords3 (hopfCurve 1 s)) _
      (fun s => by simp only [periodic_hopfCurve 1 s]) (-(π / 2))]
  congr 1
  · funext t
    simp only [coords3_apply, sideCircleOf, hopfCurve, ← sub_eq_add_neg]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp [cos_sub_pi_div_two, sin_sub_pi_div_two] <;> first | ring1 | (left; ring)
  · funext t
    simp only [coords3_apply, hopfCurve]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp

theorem linkingIntegral_bottom_side (h0 : 0 < δ) (h1 : δ < 1 / 10) (a : ℤ) :
    linkingIntegral bottomCircle (fun t => twist a (-1) (sidePush δ t)) = 0 := by
  have hσ : ContDiff ℝ 2 fun p : ℝ × ℝ => smoothTransition p.1 :=
    smoothTransition.contDiff.comp contDiff_fst
  have hb : ContDiff ℝ 2 fun p : ℝ × ℝ => bottomCircle p.2 :=
    (contDiff_bottomCircle.comp contDiff_snd).of_le ENat.LEInfty.out
  have k1 := linkingIntegral_eq_of_contDiff_family (g₁ := fun _ s => bottomCircle s)
    (g₂ := fun u t => (1 - smoothTransition u) • twist a (-1) (sidePush δ t) +
      smoothTransition u • sidePush δ t)
    hb (((contDiff_const.sub hσ).smul (((contDiff_twist_sidePush h0 h1 a (-1)).comp
      contDiff_snd).of_le ENat.LEInfty.out)).add
      (hσ.smul (((contDiff_sidePush δ).comp contDiff_snd).of_le ENat.LEInfty.out)))
    (fun _ => periodic_bottomCircle)
    (fun u t => by simp only [periodic_sidePush δ t])
    (fun u s t h => by
      set v := smoothTransition u
      have hv0 : 0 ≤ v := smoothTransition.nonneg _
      have hv1 : v ≤ 1 := smoothTransition.le_one _
      rcases twist_sidePush h0 h1 a t with ⟨e1, -⟩ | ⟨c, w, hw, hc, hs, hcw, -, e1⟩
      · rw [e1, ← add_smul, sub_add_cancel, one_smul] at h
        have a2 : -1 = -((1 - δ) * cos t) :=
          congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
        nlinarith [cos_le_one t]
      · rw [e1] at h
        set φ := turnLift (5 * (1 - δ)) (-1) t
        have a2 : -1 = (1 - v) * (c - w * cos φ) + v * -((1 - δ) * cos t) :=
          congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
        have b : -((1 - δ) * cos t) ≤ c - w * cos φ := by nlinarith [cos_le_one φ]
        nlinarith [mul_le_mul_of_nonneg_left b (sub_nonneg.2 hv1)])
    0 1
  simp only [smoothTransition.zero, smoothTransition.one, sub_zero, one_smul, zero_smul, add_zero,
    sub_self, zero_add] at k1
  have k2 := linkingIntegral_eq_of_contDiff_family (g₁ := fun _ s => bottomCircle s)
    (g₂ := fun u t => sideCircleOf ((1 - δ) * (1 - smoothTransition u)) t) hb
    (contDiff_sideCircleOf (contDiff_const.mul (contDiff_const.sub smoothTransition.contDiff)))
    (fun _ => periodic_bottomCircle) (fun u => periodic_sideCircleOf _)
    (fun u s t h => by
      set v := smoothTransition u
      have hv0 : 0 ≤ v := smoothTransition.nonneg _
      have hv1 : v ≤ 1 := smoothTransition.le_one _
      have a2 : -1 = -((1 - δ) * (1 - v) * cos t) :=
        congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
      nlinarith [cos_le_one t, mul_nonneg (sub_nonneg.2 hv1) (show 0 ≤ 1 - δ by linarith)])
    0 1
  simp only [smoothTransition.zero, smoothTransition.one, sub_zero, mul_one, sub_self,
    mul_zero] at k2
  rw [k1, show sidePush δ = sideCircleOf (1 - δ) from rfl, k2]
  unfold linkingIntegral
  rw [show (fun t => coords3 (sideCircleOf 0 t)) = fun _ => ((2, 0, 0) : ℝ × ℝ × ℝ) by
    funext t; simp [coords3_apply, sideCircleOf]]
  simp [GaussLinking.gaussLinking, GaussLinking.gaussIntegrand, GaussLinking.det3]

end Knot.TwistModel
