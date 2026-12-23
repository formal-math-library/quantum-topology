/-
Profiles for opening corners.
-/
import Canon.Lemmas.HandleCalculus.Corner.AngleFamily
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Profiles for opening corners

`HandleCalculus.stairs a w` climbs by `1` on each interval `[a + 2πn, a + 2πn + w]` and is flat
elsewhere.  Adding multiples of it to a linear function gives profiles which are linear on
prescribed arcs: one opens a half plane onto a third of the plane.

* `HandleCalculus.sectorProfile`: takes `[0, π]` linearly onto the sector `c`.
-/

open Set Function
open scoped ContDiff Real Topology

noncomputable section

namespace HandleCalculus

/-- The smooth staircase with steps `[a + 2πn, a + 2πn + w]`, as a function of the start, the
width and the angle. -/
def stairs (p : ℝ × ℝ × ℝ) : ℝ :=
  ⌊(p.2.2 - p.1) / (2 * π)⌋ +
    Real.smoothTransition ((p.2.2 - p.1 - 2 * π * ⌊(p.2.2 - p.1) / (2 * π)⌋) / p.2.1)

/-- The staircase over two turns, without the floor. -/
def stairsLocal (n : ℤ) (p : ℝ × ℝ × ℝ) : ℝ :=
  (n - 1 : ℝ) + Real.smoothTransition ((p.2.2 - p.1 - 2 * π * (n - 1 : ℝ)) / p.2.1) +
    Real.smoothTransition ((p.2.2 - p.1 - 2 * π * n) / p.2.1)

theorem stairs_eq_local {n : ℤ} {p : ℝ × ℝ × ℝ} (hw : 0 < p.2.1) (hw' : p.2.1 ≤ 2 * π)
    (h : p.2.2 - p.1 ∈ Ico (2 * π * (n - 1 : ℝ)) (2 * π * (n + 1 : ℝ))) :
    stairs p = stairsLocal n p := by
  obtain ⟨h1, h2⟩ := h
  have hπ := Real.two_pi_pos
  rcases lt_or_ge (p.2.2 - p.1) (2 * π * n) with h3 | h3
  · have hf : ⌊(p.2.2 - p.1) / (2 * π)⌋ = n - 1 := by
      rw [Int.floor_eq_iff, le_div_iff₀ hπ, div_lt_iff₀ hπ]
      push_cast
      exact ⟨by linarith, by linarith⟩
    have h0 : Real.smoothTransition ((p.2.2 - p.1 - 2 * π * n) / p.2.1) = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le)
    rw [stairs, stairsLocal, hf, h0]
    push_cast
    ring
  · have hf : ⌊(p.2.2 - p.1) / (2 * π)⌋ = n := by
      rw [Int.floor_eq_iff, le_div_iff₀ hπ, div_lt_iff₀ hπ]
      exact ⟨by linarith, by linarith⟩
    have h0 : Real.smoothTransition ((p.2.2 - p.1 - 2 * π * (n - 1 : ℝ)) / p.2.1) = 1 :=
      Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hw]; linarith)
    rw [stairs, stairsLocal, hf, h0]
    ring

/-- The staircase is smooth in all three variables where the width is in `(0, 2π)`. -/
theorem contDiffAt_stairs {p : ℝ × ℝ × ℝ} (hw : 0 < p.2.1) (hw' : p.2.1 < 2 * π) :
    ContDiffAt ℝ ∞ stairs p := by
  set n := ⌊(p.2.2 - p.1) / (2 * π)⌋ with hn
  have hπ := Real.two_pi_pos
  have h1 : (n : ℝ) * (2 * π) ≤ p.2.2 - p.1 := (le_div_iff₀ hπ).1 (Int.floor_le _)
  have h2 : p.2.2 - p.1 < ((n : ℝ) + 1) * (2 * π) := (div_lt_iff₀ hπ).1 (Int.lt_floor_add_one _)
  have hl : ContDiffAt ℝ ∞ (stairsLocal n) p := by
    have hx : ∀ a : ℝ, ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => (q.2.2 - q.1 - a) / q.2.1) p :=
      fun a => ((contDiff_snd.snd.sub contDiff_fst).sub contDiff_const).contDiffAt.div
        contDiff_snd.fst.contDiffAt hw.ne'
    exact (contDiffAt_const.add (Real.smoothTransition.contDiffAt.comp p (hx _))).add
      (Real.smoothTransition.contDiffAt.comp p (hx _))
  refine hl.congr_of_eventuallyEq ?_
  filter_upwards [continuous_snd.fst.isOpen_preimage _ isOpen_Ioo |>.mem_nhds
      (show p.2.1 ∈ Ioo 0 (2 * π) from ⟨hw, hw'⟩),
    ((continuous_snd.snd.sub continuous_fst).isOpen_preimage _ isOpen_Ioo).mem_nhds
      (show p.2.2 - p.1 ∈ Ioo (2 * π * ((n : ℝ) - 1)) (2 * π * ((n : ℝ) + 1)) from
        ⟨by linarith, by linarith⟩)] with q hq hq'
  exact stairs_eq_local hq.1 hq.2.le ⟨hq'.1.le, hq'.2⟩

theorem stairs_add_two_pi (a w θ : ℝ) : stairs (a, w, θ + 2 * π) = stairs (a, w, θ) + 1 := by
  have h : (θ + 2 * π - a) / (2 * π) = (θ - a) / (2 * π) + 1 := by field_simp; ring
  simp only [stairs, h, Int.floor_add_one]
  push_cast
  rw [show θ + 2 * π - a - 2 * π * ((⌊(θ - a) / (2 * π)⌋ : ℝ) + 1) =
    θ - a - 2 * π * ⌊(θ - a) / (2 * π)⌋ by ring]
  ring

theorem stairs_monotone {a w : ℝ} (hw : 0 < w) :
    Monotone fun θ => stairs (a, w, θ) := by
  intro x y hxy
  have hπ := Real.two_pi_pos
  simp only [stairs]
  set m := ⌊(x - a) / (2 * π)⌋
  set n := ⌊(y - a) / (2 * π)⌋
  have hmn : m ≤ n := Int.floor_mono (by gcongr)
  rcases hmn.eq_or_lt with h | h
  · rw [h]
    gcongr
    exact Real.smoothTransition.monotone (by gcongr)
  · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
    linarith [Real.smoothTransition.le_one ((x - a - 2 * π * m) / w),
      Real.smoothTransition.nonneg ((y - a - 2 * π * n) / w)]

/-- On the flat part before the step the staircase is `0`, at the step `0`. -/
theorem stairs_eq_zero {a w θ : ℝ} (hw : 0 < w) (hw' : w ≤ 2 * π) (h1 : a + w - 2 * π ≤ θ)
    (h2 : θ ≤ a) : stairs (a, w, θ) = 0 := by
  rw [stairs_eq_local (n := 0) hw hw' ⟨by simp; linarith, by simp; linarith [Real.pi_pos]⟩]
  have e1 : Real.smoothTransition ((θ - a - 2 * π * (((0 : ℤ) : ℝ) - 1)) / w) = 1 :=
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hw]; simp; linarith)
  have e2 : Real.smoothTransition ((θ - a - 2 * π * ((0 : ℤ) : ℝ)) / w) = 0 :=
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by simp; linarith) hw.le)
  simp only [stairsLocal] at e1 e2 ⊢
  rw [e1, e2]
  simp

/-- On the flat part after the step the staircase is `1`. -/
theorem stairs_eq_one {a w θ : ℝ} (hw : 0 < w) (hw' : w ≤ 2 * π) (h1 : a + w ≤ θ)
    (h2 : θ ≤ a + 2 * π) : stairs (a, w, θ) = 1 := by
  have h := stairs_add_two_pi a w (θ - 2 * π)
  rw [sub_add_cancel] at h
  rw [h, stairs_eq_zero hw hw' (by linarith) (by linarith), zero_add]

/-- A linear function plus two staircases is a profile, if the total rise over a turn is `2π`. -/
theorem isProfile_linear_add_stairs {c l A a v B b w : ℝ} (hl : 0 < l) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hv : 0 < v) (hv' : v < 2 * π) (hw : 0 < w) (hw' : w < 2 * π)
    (h : l * (2 * π) + A + B = 2 * π) :
    AngleFamily.IsProfile fun θ =>
      c + l * θ + A * stairs (a, v, θ) + B * stairs (b, w, θ) := by
  have hs : ∀ (e u : ℝ), 0 < u → u < 2 * π → ContDiff ℝ ∞ fun θ => stairs (e, u, θ) :=
    fun e u hu hu' => contDiff_iff_contDiffAt.2 fun θ =>
      (contDiffAt_stairs (p := (e, u, θ)) hu hu').comp θ
        (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffAt
  refine ⟨((contDiff_const.add (contDiff_const.mul contDiff_id)).add
    (contDiff_const.mul (hs a v hv hv'))).add (contDiff_const.mul (hs b w hw hw')), fun θ => ?_,
    fun θ => ?_⟩
  · have d : ∀ (e u : ℝ), 0 < u → u < 2 * π → HasDerivAt (fun t => stairs (e, u, t))
        (deriv (fun t => stairs (e, u, t)) θ) θ := fun e u hu hu' =>
      ((hs e u hu hu').differentiable (by simp) θ).hasDerivAt
    have ha := (stairs_monotone (a := a) hv).deriv_nonneg (x := θ)
    have hb := (stairs_monotone (a := b) hw).deriv_nonneg (x := θ)
    have hd := ((((hasDerivAt_const θ c).add ((hasDerivAt_id θ).const_mul l))).add
      ((d a v hv hv').const_mul A)).add ((d b w hw hw').const_mul B)
    rw [(show HasDerivAt (fun θ => c + l * θ + A * stairs (a, v, θ) + B * stairs (b, w, θ)) _ θ
      from hd).deriv]
    nlinarith [mul_nonneg hA ha, mul_nonneg hB hb]
  · simp only [stairs_add_two_pi]
    linear_combination h

/-- The profile which takes `[0, π]` linearly onto the sector from `2πc/3` to `2π(c+1)/3`. -/
def sectorProfile (c : Fin 3) (θ : ℝ) : ℝ :=
  2 * π * (c : ℝ) / 3 + 2 / 3 * θ + 2 * π / 3 * stairs (π, π, θ) + 0 * stairs (π, π, θ)

theorem isProfile_sectorProfile (c : Fin 3) : AngleFamily.IsProfile (sectorProfile c) :=
  isProfile_linear_add_stairs (by norm_num) (by positivity) le_rfl Real.pi_pos
    (by linarith [Real.pi_pos]) Real.pi_pos (by linarith [Real.pi_pos]) (by ring)

theorem sectorProfile_eq (c : Fin 3) {θ : ℝ} (h : θ ∈ Icc 0 π) :
    sectorProfile c θ = 2 * π * (c : ℝ) / 3 + 2 * θ / 3 := by
  rw [sectorProfile, stairs_eq_zero Real.pi_pos (by linarith [Real.pi_pos]) (by linarith [h.1])
    h.2]
  ring

end HandleCalculus

end
