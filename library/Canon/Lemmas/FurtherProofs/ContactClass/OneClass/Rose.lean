/-
One closed curve that runs through finitely many loops at a point.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Roses

Finitely many loops at a point are joined to one closed curve.  It rests at the point for a while
before and after each loop, so it is smooth.

## Main definitions

* `FurtherProofs.ContactClass.restTime r`: a smooth time from `0` to `1` that rests at the ends.
* `FurtherProofs.ContactClass.rose r F`: the closed curve that runs through the loops `F i`.
* `FurtherProofs.ContactClass.restSet r m`: the parameters at which a rose with `m` loops rests.

## Main results

* `FurtherProofs.ContactClass.contMDiff_rose`: roses are smooth.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

/-- A time that rests at `0` up to `r / 2`, is `u` between `r` and `1 - r`, and rests at `1` from
`1 - r / 2` on. -/
def restTime (r u : ℝ) : ℝ :=
  u * Real.smoothTransition ((2 * u - r) / r) +
    (1 - u) * (1 - Real.smoothTransition ((2 * (1 - u) - r) / r))

/-- The closed curve of period `2π` that runs through the loops `F i` one after the other. -/
def rose {X : Type*} {m : ℕ} (r : ℝ) (F : ZMod m → ℝ → X) (x : ℝ) : X :=
  F (⌊m * x / (2 * π)⌋ : ℤ) (restTime r (Int.fract (m * x / (2 * π))))

/-- The parameters at which a rose with `m` loops rests. -/
def restSet (r : ℝ) (m : ℕ) : Set ℝ :=
  {x | Int.fract (m * x / (2 * π)) ≤ r / 2 ∨ 1 - r / 2 ≤ Int.fract (m * x / (2 * π))}

/-- The time is smooth. -/
theorem contDiff_restTime {r : ℝ} : ContDiff ℝ ∞ (restTime r) := by
  have h : ContDiff ℝ ∞ fun u : ℝ => Real.smoothTransition ((2 * u - r) / r) :=
    Real.smoothTransition.contDiff.comp (((contDiff_const.mul contDiff_id).sub
      contDiff_const).div_const r)
  exact (contDiff_id.mul h).add ((contDiff_const.sub contDiff_id).mul (contDiff_const.sub
    (h.comp (contDiff_const.sub contDiff_id))))

section

variable {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 2) {u : ℝ}

include hr hr'

/-- The time rests at zero. -/
theorem restTime_eq_zero (hu : u ≤ r / 2) : restTime r u = 0 := by
  rw [restTime, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
    hr.le), Real.smoothTransition.one_of_one_le ((one_le_div hr).2 (by linarith))]
  ring

/-- The time rests at one. -/
theorem restTime_eq_one (hu : 1 - r / 2 ≤ u) : restTime r u = 1 := by
  rw [restTime, Real.smoothTransition.one_of_one_le ((one_le_div hr).2 (by linarith)),
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le)]
  ring

omit hr' in
/-- In between it is the parameter. -/
theorem restTime_eq_self (hu : u ∈ Icc r (1 - r)) : restTime r u = u := by
  rw [restTime, Real.smoothTransition.one_of_one_le ((one_le_div hr).2 (by linarith [hu.1])),
    Real.smoothTransition.one_of_one_le ((one_le_div hr).2 (by linarith [hu.2]))]
  ring

/-- Where it does not rest it grows. -/
theorem deriv_restTime_pos (hu : u ∈ Ioo (r / 2) (1 - r / 2)) : 0 < deriv (restTime r) u := by
  have hs (x : ℝ) : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition x) x :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero x).hasDerivAt
  have h1 : HasDerivAt (fun u : ℝ => (2 * u - r) / r) (2 / r) u := by
    simpa using (((hasDerivAt_id u).const_mul 2).sub_const r).div_const r
  have h2 : HasDerivAt (fun u : ℝ => (2 * (1 - u) - r) / r) (-2 / r) u := by
    simpa using ((((hasDerivAt_id u).const_sub 1).const_mul 2).sub_const r).div_const r
  have h := ((hasDerivAt_id u).mul ((hs _).comp u h1)).add (((hasDerivAt_id u).const_sub 1).mul
    (((hs _).comp u h2).const_sub 1))
  have h3 : deriv (restTime r) u = _ := h.deriv
  have hn (x : ℝ) := Real.smoothTransition.monotone.deriv_nonneg (x := x)
  have hu0 : 0 ≤ u := by linarith [hu.1]
  have hu1 : 0 ≤ 1 - u := by linarith [hu.2]
  have h4 := mul_nonneg (mul_nonneg hu0 (hn ((2 * u - r) / r))) (div_pos two_pos hr).le
  have h5 := mul_nonneg (mul_nonneg hu1 (hn ((2 * (1 - u) - r) / r))) (div_pos two_pos hr).le
  have h6 := Real.smoothTransition.pos_of_pos (div_pos (by linarith [hu.1] : 0 < 2 * u - r) hr)
  have h7 := Real.smoothTransition.pos_of_pos
    (div_pos (by linarith [hu.2] : 0 < 2 * (1 - u) - r) hr)
  have h8 : Real.smoothTransition ((2 * u - r) / r) = 1 ∨
      Real.smoothTransition ((2 * (1 - u) - r) / r) = 1 := by
    rcases le_total r u with h | h
    · exact .inl (Real.smoothTransition.one_of_one_le ((one_le_div hr).2 (by linarith)))
    · exact .inr (Real.smoothTransition.one_of_one_le ((one_le_div hr).2 (by linarith)))
  rw [h3]
  simp only [id, Function.comp_apply, neg_div]
  rcases h8 with h8 | h8 <;> rw [h8] at * <;> linarith

/-- The time grows. -/
theorem strictMonoOn_restTime : StrictMonoOn (restTime r) (Icc (r / 2) (1 - r / 2)) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) contDiff_restTime.continuous.continuousOn fun _ hx =>
    deriv_restTime_pos hr hr' (interior_Icc (a := r / 2) ▸ hx)

/-- The time lies between zero and one. -/
theorem restTime_mem (u : ℝ) : restTime r u ∈ Icc (0 : ℝ) 1 := by
  rcases le_total u (r / 2) with h0 | h0
  · simp [restTime_eq_zero hr hr' h0]
  rcases le_total (1 - r / 2) u with h1 | h1
  · simp [restTime_eq_one hr hr' h1]
  have h := (strictMonoOn_restTime hr hr').monotoneOn
  exact ⟨(restTime_eq_zero hr hr' le_rfl).ge.trans (h (left_mem_Icc.2 (h0.trans h1)) ⟨h0, h1⟩ h0),
    (h ⟨h0, h1⟩ (right_mem_Icc.2 (h0.trans h1)) h1).trans (restTime_eq_one hr hr' le_rfl).le⟩

/-- The time rests only near the ends. -/
theorem restTime_eq_zero_or_one_iff :
    restTime r u = 0 ∨ restTime r u = 1 ↔ u ≤ r / 2 ∨ 1 - r / 2 ≤ u := by
  refine ⟨fun h => ?_, .imp (restTime_eq_zero hr hr') (restTime_eq_one hr hr')⟩
  by_contra! hu
  have hm : u ∈ Icc (r / 2) (1 - r / 2) := ⟨hu.1.le, hu.2.le⟩
  have h1 := strictMonoOn_restTime hr hr' (left_mem_Icc.2 (hm.1.trans hm.2)) hm hu.1
  have h2 := strictMonoOn_restTime hr hr' hm (right_mem_Icc.2 (hm.1.trans hm.2)) hu.2
  rw [restTime_eq_zero hr hr' le_rfl] at h1
  rw [restTime_eq_one hr hr' le_rfl] at h2
  exact h.elim h1.ne' h2.ne

variable {X : Type*} {m : ℕ} {w : X} {F : ZMod m → ℝ → X}

omit hr hr' in
/-- A rose is closed. -/
theorem rose_add (x : ℝ) : rose r F (x + 2 * π) = rose r F x := by
  have h : m * (x + 2 * π) / (2 * π) = m * x / (2 * π) + m := by
    field_simp
  rw [rose, h, Int.floor_add_natCast, Int.fract_add_natCast]
  simp [rose]

/-- **A rose near a parameter** is one of the loops. -/
theorem exists_eventually_rose_eq (x : ℝ) : ∃ k : ℤ, m * x / (2 * π) - k ∈ Ico (0 : ℝ) 1 ∧
    ∀ {X : Type*} {w : X} {F : ZMod m → ℝ → X}, (∀ i, F i 0 = w) → (∀ i, F i 1 = w) →
      ∀ᶠ y in 𝓝 x, rose r F y = F k (restTime r (m * y / (2 * π) - k)) := by
  refine ⟨⌊m * x / (2 * π)⌋, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, fun h0 h1 => ?_⟩
  set k := ⌊m * x / (2 * π)⌋
  have hc : ContinuousAt (fun y : ℝ => m * y / (2 * π) - k) x := by fun_prop
  filter_upwards [hc.eventually (Ioo_mem_nhds ((neg_lt_zero.2 (half_pos hr)).trans_le
    (Int.fract_nonneg _)) (Int.fract_lt_one _))] with y hy
  rcases le_or_gt 0 (m * y / (2 * π) - k) with h | h
  · have hk : ⌊m * y / (2 * π)⌋ = k := Int.floor_eq_iff.2 ⟨by linarith, by linarith [hy.2]⟩
    rw [rose, Int.fract, hk]
  · have hk : ⌊m * y / (2 * π)⌋ = k - 1 :=
      Int.floor_eq_iff.2 ⟨by push_cast; linarith [hy.1], by push_cast; linarith⟩
    rw [rose, Int.fract, hk, restTime_eq_one hr hr' (by push_cast; linarith [hy.1]), h1,
      restTime_eq_zero hr hr' (by linarith), h0]

/-- A rose runs through its loops. -/
theorem rose_apply [NeZero m] (h0 : ∀ i, F i 0 = w) (h1 : ∀ i, F i 1 = w) (k : ℤ)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    rose r F (2 * π * (k + u) / m) = F k (restTime r u) := by
  have hm : (m : ℝ) ≠ 0 := NeZero.ne _
  have h : m * (2 * π * (k + u) / m) / (2 * π) = k + u := by
    field_simp
  rw [rose, h, Int.floor_intCast_add, Int.fract_intCast_add]
  rcases hu.2.lt_or_eq with h2 | rfl
  · rw [Int.floor_eq_zero_iff.2 ⟨hu.1, h2⟩, Int.fract_eq_self.2 ⟨hu.1, h2⟩, add_zero]
  · rw [Int.fract_one, restTime_eq_zero hr hr' (half_pos hr).le, h0,
      restTime_eq_one hr hr' (by linarith), h1]

/-- **Roses are smooth.** -/
theorem contMDiff_rose {E K M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace K]
    {I : ModelWithCorners ℝ E K} [TopologicalSpace M] [ChartedSpace K M] {F : ZMod m → ℝ → M}
    {w : M} (h0 : ∀ i, F i 0 = w) (h1 : ∀ i, F i 1 = w)
    (hF : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (F i) u) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ (rose r F) := by
  intro x
  obtain ⟨k, -, h⟩ := exists_eventually_rose_eq (m := m) hr hr' x
  refine ContMDiffAt.congr_of_eventuallyEq ?_ (h h0 h1)
  have h : ContDiff ℝ ∞ fun y : ℝ => restTime r (m * y / (2 * π) - k) := contDiff_restTime.comp
    (((contDiff_const.mul contDiff_id).div_const _).sub contDiff_const)
  exact ContMDiffAt.comp (f := fun y : ℝ => restTime r (m * y / (2 * π) - k)) x
    (hF k _ (restTime_mem hr hr' _)) h.contMDiff.contMDiffAt

end

end FurtherProofs.ContactClass
