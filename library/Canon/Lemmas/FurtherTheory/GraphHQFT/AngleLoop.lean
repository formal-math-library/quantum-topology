/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Maps to the target by way of an angle

The circle of angles maps to a pointed space such that one quarter of a turn runs through a given
loop and the rest of the circle rests at the base point.  Then a space with an angle maps there,
too, and a loop along which the angle rises by a full turn goes to the given loop, up to homotopy.

## Main definitions

* `FurtherTheory.GraphHQFT.angleLoop`: the map of the circle of angles.
* `FurtherTheory.GraphHQFT.restAngles`: the angles at which it rests.
* `FurtherTheory.GraphHQFT.Rises`: an angle rises between two numbers along a path.

## Main results

* `FurtherTheory.GraphHQFT.homotopic_of_rises`: loops with a full turn.
-/

open Set
open scoped unitInterval Real

universe v' w'

noncomputable section

namespace FurtherTheory.GraphHQFT

section

variable {X : Type v'} [TopologicalSpace X] {x : X} (p : Path x x)

/-- The map of the circle of angles that runs through the loop `p` in the first quarter of a turn
and then rests. -/
def angleLoop : C(Real.Angle, X) :=
  haveI : Fact (0 < 2 * π) := ⟨by positivity⟩
  ⟨AddCircle.liftIco (2 * π) 0 fun θ => p.extend (θ / (π / 2)), by
    refine AddCircle.liftIco_continuous ?_ (by fun_prop)
    rw [zero_div, p.extend_zero, p.extend_of_one_le]
    rw [zero_add, one_le_div (by positivity)]
    linarith [Real.pi_pos]⟩

theorem angleLoop_coe {θ : ℝ} (h : θ ∈ Icc 0 (2 * π)) :
    angleLoop p θ = p.extend (θ / (π / 2)) := by
  have : Fact (0 < 2 * π) := ⟨by positivity⟩
  have key : ∀ {θ : ℝ}, θ ∈ Ico 0 (0 + 2 * π) → angleLoop p θ = p.extend (θ / (π / 2)) :=
    fun h => AddCircle.liftIco_coe_apply (f := fun θ => p.extend (θ / (π / 2))) h
  rcases h.2.eq_or_lt with rfl | h'
  · have h₀ : ((2 * π : ℝ) : Real.Angle) = ((0 : ℝ) : Real.Angle) := by simp
    rw [h₀, key ⟨le_rfl, by positivity⟩, zero_div, p.extend_zero, p.extend_of_one_le]
    rw [one_le_div (by positivity)]
    linarith [Real.pi_pos]
  · exact key ⟨h.1, by rwa [zero_add]⟩

/-- The angles outside the first quarter of a turn. -/
def restAngles : Set Real.Angle :=
  (fun θ : ℝ => (θ : Real.Angle)) '' Icc (-(3 * π / 2)) 0

/-- The loop rests at its base point outside the first quarter of a turn. -/
theorem angleLoop_of_mem {θ : Real.Angle} (h : θ ∈ restAngles) : angleLoop p θ = x := by
  obtain ⟨θ, h, rfl⟩ := h
  have e : ((θ + 2 * π : ℝ) : Real.Angle) = (θ : Real.Angle) := by simp
  dsimp only
  rw [← e, angleLoop_coe p ⟨by linarith [Real.pi_pos, h.1], by linarith [h.2]⟩, p.extend_of_one_le]
  exact (one_le_div (by positivity)).2 (by linarith [h.1])

/-- A complex number outside the open first quadrant has such an angle. -/
theorem arg_mem_restAngles {z : ℂ} (hz : z.re ≤ 0 ∨ z.im ≤ 0) :
    (z.arg : Real.Angle) ∈ restAngles := by
  have hπ := Real.pi_pos
  have h₁ := Complex.neg_pi_lt_arg z
  have h₂ := Complex.arg_le_pi z
  rcases le_or_gt z.arg 0 with h | h
  · exact ⟨z.arg, ⟨by linarith, h⟩, rfl⟩
  refine ⟨z.arg - 2 * π, ⟨?_, by linarith⟩, by simp⟩
  suffices h : π / 2 ≤ z.arg by linarith
  rcases hz with hz | hz
  · by_contra h'
    have h₀ := Complex.abs_arg_lt_pi_div_two_iff.1
      (abs_lt.2 ⟨by linarith, not_le.1 h'⟩)
    rcases h₀ with h₀ | rfl
    · linarith
    · simp at h
  · rcases hz.lt_or_eq with hz | hz
    · exact absurd h (Complex.arg_neg_iff.2 hz).not_gt
    · rcases le_or_gt 0 z.re with h' | h'
      · exact absurd h (Complex.arg_eq_zero_iff.2 ⟨h', hz⟩).le.not_gt
      · rw [Complex.arg_eq_pi_iff.2 ⟨h', hz⟩]
        linarith

/-- A path that turns once, from a resting angle to a resting angle, is homotopic to the loop. -/
theorem homotopic_of_turn {q : Path x x} {θ : I → ℝ} (hθ : Continuous θ)
    (h₀ : θ 0 ∈ Icc (-(3 * π / 2)) 0) (h₁ : θ 1 ∈ Icc (π / 2) (2 * π))
    (hq : ∀ s : I, q s = angleLoop p (θ s)) : q.Homotopic p := by
  have hπ := Real.pi_pos
  have hr : ∀ {θ : ℝ}, θ ∈ Icc (π / 2) (2 * π) → angleLoop p θ = x := fun {θ} h =>
    angleLoop_of_mem p ⟨θ - 2 * π, ⟨by linarith [h.1], by linarith [h.2]⟩, by simp⟩
  refine ⟨⟨⟨⟨fun a => angleLoop p
    (((1 - a.1) * θ a.2 + a.1 * (a.2 * (π / 2)) : ℝ) : Real.Angle), ?_⟩, fun s => ?_,
      fun s => ?_⟩, fun t s hs => ?_⟩⟩
  · exact (map_continuous _).comp (Real.Angle.continuous_coe.comp (by fun_prop))
  · simp [hq]
  · have h := s.2
    have e : (1 - ((1 : I) : ℝ)) * θ s + ((1 : I) : ℝ) * (s * (π / 2)) = s * (π / 2) := by
      simp
    refine (congrArg (fun a : ℝ => angleLoop p a) e).trans ?_
    rw [angleLoop_coe p ⟨by nlinarith [h.1], by nlinarith [h.2]⟩,
      mul_div_cancel_right₀ _ (by positivity)]
    simp
  · obtain ⟨ht₀, ht₁⟩ := t.2
    rcases hs with rfl | rfl
    · refine (angleLoop_of_mem p ⟨_, ?_, rfl⟩).trans q.source.symm
      simp only [Icc.coe_zero, zero_mul, mul_zero, add_zero]
      constructor <;> nlinarith [h₀.1, h₀.2]
    · refine (hr ?_).trans q.target.symm
      simp only [Icc.coe_one, one_mul]
      constructor <;> nlinarith [h₁.1, h₁.2]

end

section Rises

variable {Y : Type*} [TopologicalSpace Y]

/-- The angle `α` rises from the number `a` to the number `b` along the path `γ`. -/
def Rises (α : C(Y, Real.Angle)) {y z : Y} (γ : Path y z) (a b : ℝ) : Prop :=
  ∃ u : Path a b, ∀ s, (u s : Real.Angle) = α (γ s)

variable {α : C(Y, Real.Angle)} {y z w : Y} {γ : Path y z} {δ : Path z w} {a b c : ℝ}

theorem Rises.trans (h : Rises α γ a b) (h' : Rises α δ b c) : Rises α (γ.trans δ) a c := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := h'
  refine ⟨u.trans v, fun s => ?_⟩
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  exacts [hu _, hv _]

theorem Rises.trans_cast {z' : Y} {δ : Path z' w} (hz : z = z') (h : Rises α γ a b)
    (h' : Rises α δ b c) : Rises α (γ.trans (δ.cast hz rfl)) a c := by
  subst hz
  exact h.trans h'

theorem Rises.symm (h : Rises α γ a b) : Rises α γ.symm b a := by
  obtain ⟨u, hu⟩ := h
  exact ⟨u.symm, fun s => hu _⟩

theorem Rises.add (h : Rises α γ a b) (k : ℤ) :
    Rises α γ (a + k * (2 * π)) (b + k * (2 * π)) := by
  obtain ⟨u, hu⟩ := h
  refine ⟨(u.map (f := fun t => t + k * (2 * π)) (by fun_prop)), fun s => ?_⟩
  rw [← hu]
  exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨k, by simp [mul_comm]⟩

/-- Along every path the angle rises from a given number to some number. -/
theorem exists_rises (γ : Path y z) (ha : (a : Real.Angle) = α y) : ∃ b, Rises α γ a b := by
  have hc : IsCoveringMap ((↑) : ℝ → AddCircle (2 * π)) := AddCircle.isCoveringMap_coe (2 * π)
  have h₀ : (α.comp γ.toContinuousMap) 0 = (a : Real.Angle) := by
    simp [ha]
  exact ⟨_, ⟨hc.liftPath (α.comp γ.toContinuousMap) a h₀, hc.liftPath_zero _ a h₀, rfl⟩,
    fun s => congrFun (hc.liftPath_lifts (α.comp γ.toContinuousMap) a h₀) s⟩

/-- Along homotopic paths the angle rises by the same number. -/
theorem Rises.sub_eq_of_homotopic {γ' : Path y z} {a' b' : ℝ} (h : Rises α γ a b)
    (h' : Rises α γ' a' b') (hγ : γ.Homotopic γ') : b - a = b' - a' := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, a - a' = 2 * π * k := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (by
    obtain ⟨u, hu⟩ := h
    obtain ⟨v, hv⟩ := h'
    simpa using (hu 0).trans (by simpa using (hv 0).symm))
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := h'.add k
  have hc : IsCoveringMap ((↑) : ℝ → AddCircle (2 * π)) := AddCircle.isCoveringMap_coe (2 * π)
  have ha : a' + k * (2 * π) = a := by linarith
  have h₀ : (α.comp γ.toContinuousMap) 0 = (a : Real.Angle) := by simpa using (hu 0).symm
  have h₁ : (α.comp γ'.toContinuousMap) 0 = (a : Real.Angle) := by simpa [← ha] using (hv 0).symm
  have e₀ := (hc.eq_liftPath_iff' (Γ := u.toContinuousMap) (γ_0 := h₀)).2 ⟨funext hu, u.source⟩
  have e₁ := (hc.eq_liftPath_iff' (Γ := v.toContinuousMap) (γ_0 := h₁)).2
    ⟨funext hv, v.source.trans ha⟩
  have h := hc.liftPath_apply_one_eq_of_homotopicRel (e := a) (hγ.map α) h₀ h₁
  have h : b = b' + k * (2 * π) := u.target.symm.trans ((DFunLike.congr_fun e₀ 1).trans
    (h.trans ((DFunLike.congr_fun e₁ 1).symm.trans v.target)))
  linarith

variable {X : Type v'} [TopologicalSpace X] {x : X} (p : Path x x)

/-- **A loop along which the angle rises by a full turn**, from a resting angle, goes to the given
loop. -/
theorem homotopic_of_rises {γ : Path y y} (h : Rises α γ a (a + 2 * π)) (hy : α y ∈ restAngles)
    {q : Path x x} (hq : ∀ s, q s = angleLoop p (α (γ s))) : q.Homotopic p := by
  obtain ⟨θ, hθ, e⟩ := hy
  obtain ⟨u, hu⟩ := h
  obtain ⟨k, hk⟩ : ∃ k : ℤ, θ - a = 2 * π * k := by
    refine Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (e.trans ?_)
    simpa using (hu 0).symm
  refine homotopic_of_turn p (θ := fun s => u s + 2 * π * k) (by fun_prop) ?_ ?_ fun s => ?_
  · simpa [← hk] using hθ
  · have : a + 2 * π + 2 * π * k = θ + 2 * π := by linarith
    rw [u.target, this]
    exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  · rw [hq, ← hu]
    refine congrArg _ (Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨-k, ?_⟩)
    push_cast
    ring

/-- A loop along which the angle returns goes to a loop that can be contracted. -/
theorem homotopic_refl_of_rises {γ : Path y y} (h : Rises α γ a a) {q : Path x x}
    (hq : ∀ s, q s = angleLoop p (α (γ s))) : q.Homotopic (.refl x) := by
  obtain ⟨u, hu⟩ := h
  have ha : angleLoop p (a : Real.Angle) = x := by
    have h := (hq 0).symm.trans q.source
    rwa [← hu, u.source] at h
  have ha' : ∀ t : ℝ, angleLoop p (((1 - t) * a + t * a : ℝ) : Real.Angle) = x := fun t => by
    rwa [← add_mul, sub_add_cancel, one_mul]
  refine ⟨⟨⟨⟨fun b => angleLoop p (((1 - b.1) * u b.2 + b.1 * a : ℝ) : Real.Angle), ?_⟩,
    fun s => ?_, fun s => ?_⟩, fun t s hs => ?_⟩⟩
  · exact (map_continuous _).comp (Real.Angle.continuous_coe.comp (by fun_prop))
  · simp [hq, hu]
  · simp [ha]
  · obtain ⟨h₁, h₂⟩ : u s = a ∧ q s = x := by
      rcases hs with rfl | rfl
      exacts [⟨u.source, q.source⟩, ⟨u.target, q.target⟩]
    change angleLoop p (((1 - (t : ℝ)) * u s + t * a : ℝ) : Real.Angle) = q s
    rw [h₁, h₂]
    exact ha' t

end Rises

end FurtherTheory.GraphHQFT
