/-
Loops of nonzero vectors in a real normed space: one turn in the plane of two independent vectors.
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Topology.Homotopy.Path

/-!
# One turn around the origin

For two linearly independent vectors `v`, `w` of a real normed space `E`, the vectors
`cos (2πt) v + sin (2πt) w`, `t ∈ [0, 1]`, form a loop at `v` in the space `{u : E // u ≠ 0}` of
nonzero vectors.  This file gives the homotopies between such loops that are straight in `E`.

## Main definitions and results

* `Path.homotopic_of_segment_ne_zero`: two paths of nonzero vectors with the same end points are
  homotopic when the segments between their points at equal times avoid the origin.
* `Path.turn v w hw`: the loop `t ↦ cos (2πt) v + sin (2πt) w` of nonzero vectors.
* `Path.turn_symm`: the loop run backwards is the loop of `v` and `-w`.
* `Path.turn_homotopic_of_pos`: the class of the loop does not change when `w` is replaced by
  `a v + b w` with `b > 0`.
* `Path.turn_homotopic_refl`: the loop is homotopic to the constant loop when a third vector is
  independent of `v` and `w`.
-/

open unitInterval

noncomputable section

namespace Path

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two paths of nonzero vectors with the same end points are homotopic when, at each time, the
segment between their points avoids the origin. -/
theorem homotopic_of_segment_ne_zero {x y : {u : E // u ≠ 0}} (γ₁ γ₂ : Path x y)
    (h : ∀ t s : I, (1 - (s : ℝ)) • (γ₁ t).1 + (s : ℝ) • (γ₂ t).1 ≠ 0) : γ₁.Homotopic γ₂ := by
  refine ⟨{ toFun := fun q => ⟨(1 - (q.1 : ℝ)) • (γ₁ q.2).1 + (q.1 : ℝ) • (γ₂ q.2).1, h q.2 q.1⟩
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · refine Continuous.subtype_mk ?_ _
    fun_prop
  · intro t
    apply Subtype.ext
    simp
  · intro t
    apply Subtype.ext
    simp
  · intro s t ht
    rcases ht with rfl | rfl
    · apply Subtype.ext
      simp [← add_smul]
    · apply Subtype.ext
      simp [← add_smul]

/-- A combination of two linearly independent vectors with coefficients `cos θ`, `sin θ` is not
zero. -/
theorem cos_smul_add_sin_smul_ne_zero {v w : E} (hw : LinearIndependent ℝ ![v, w]) (θ : ℝ) :
    Real.cos θ • v + Real.sin θ • w ≠ 0 := fun h => by
  obtain ⟨hc, hs⟩ := LinearIndependent.pair_iff.1 hw _ _ h
  have h1 := Real.cos_sq_add_sin_sq θ
  rw [hc, hs] at h1
  norm_num at h1

/-- The first of two linearly independent vectors is not zero. -/
theorem ne_zero_of_linearIndependent_pair {v w : E} (hw : LinearIndependent ℝ ![v, w]) : v ≠ 0 :=
  hw.ne_zero 0

/-- One turn around the origin in the plane of two linearly independent vectors `v`, `w`: the
loop `t ↦ cos (2πt) v + sin (2πt) w` of nonzero vectors, from `v` to `v`. -/
def turn (v w : E) (hw : LinearIndependent ℝ ![v, w]) :
    Path (⟨v, ne_zero_of_linearIndependent_pair hw⟩ : {u : E // u ≠ 0})
      ⟨v, ne_zero_of_linearIndependent_pair hw⟩ where
  toFun t := ⟨Real.cos (2 * Real.pi * t) • v + Real.sin (2 * Real.pi * t) • w,
    cos_smul_add_sin_smul_ne_zero hw _⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

/-- The vectors of the loop `turn v w hw`. -/
theorem turn_apply (v w : E) (hw : LinearIndependent ℝ ![v, w]) (t : I) :
    (turn v w hw t).1 = Real.cos (2 * Real.pi * t) • v + Real.sin (2 * Real.pi * t) • w :=
  rfl

/-- If `v`, `w` are linearly independent, so are `v`, `a v + b w` for `b ≠ 0`. -/
theorem linearIndependent_pair_add_smul {v w : E} (hw : LinearIndependent ℝ ![v, w]) (a : ℝ)
    {b : ℝ} (hb : b ≠ 0) : LinearIndependent ℝ ![v, a • v + b • w] := by
  rw [LinearIndependent.pair_iff] at hw ⊢
  intro s t h
  have h1 : (s + t * a) • v + (t * b) • w = 0 := by
    rw [← h, smul_add, smul_smul, smul_smul, add_smul, add_assoc]
  obtain ⟨h2, h3⟩ := hw _ _ h1
  have ht : t = 0 := by
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact h4
    · exact absurd h4 hb
  rw [ht, zero_mul, add_zero] at h2
  exact ⟨h2, ht⟩

/-- If `v`, `w` are linearly independent, so are `v`, `-w`. -/
theorem linearIndependent_pair_neg {v w : E} (hw : LinearIndependent ℝ ![v, w]) :
    LinearIndependent ℝ ![v, -w] := by
  have h := linearIndependent_pair_add_smul hw 0 (b := -1) (by norm_num)
  rwa [zero_smul, zero_add, neg_one_smul] at h

/-- The loop `turn v w hw` run backwards is the loop of `v` and `-w`. -/
theorem turn_symm (v w : E) (hw : LinearIndependent ℝ ![v, w]) :
    (turn v w hw).symm = turn v (-w) (linearIndependent_pair_neg hw) := by
  ext t
  show (turn v w hw (σ t)).1 = (turn v (-w) (linearIndependent_pair_neg hw) t).1
  rw [turn_apply, turn_apply, coe_symm_eq]
  have h1 : 2 * Real.pi * (1 - (t : ℝ)) = 2 * Real.pi - 2 * Real.pi * t := by ring
  rw [h1, Real.cos_two_pi_sub, Real.sin_two_pi_sub, smul_neg, neg_smul]

/-- The class of the loop `turn v w hw` depends only on the side of `w`: the loops of `v`, `w`
and of `v`, `a v + b w` with `b > 0` are homotopic. -/
theorem turn_homotopic_of_pos {v w : E} (hw : LinearIndependent ℝ ![v, w]) (a : ℝ) {b : ℝ}
    (hb : 0 < b) :
    (turn v w hw).Homotopic
      (turn v (a • v + b • w) (linearIndependent_pair_add_smul hw a hb.ne')) := by
  refine homotopic_of_segment_ne_zero _ _ fun t s h => ?_
  rw [turn_apply, turn_apply] at h
  set c := Real.cos (2 * Real.pi * t) with hc
  set d := Real.sin (2 * Real.pi * t) with hd
  have h1 : (c + (s : ℝ) * d * a) • v + (d * (1 - (s : ℝ) + (s : ℝ) * b)) • w = 0 := by
    rw [← h]
    simp only [smul_add, smul_smul, add_smul]
    module
  obtain ⟨h2, h3⟩ := LinearIndependent.pair_iff.1 hw _ _ h1
  have hpos : 0 < 1 - (s : ℝ) + (s : ℝ) * b := by
    have h0 := s.2.1
    have h1' := s.2.2
    rcases eq_or_lt_of_le h0 with h4 | h4
    · rw [← h4]
      norm_num
    · have : 0 < (s : ℝ) * b := mul_pos h4 hb
      linarith
  have hd0 : d = 0 := by
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact h4
    · exact absurd h4 hpos.ne'
  rw [hd0, mul_zero, zero_mul, add_zero] at h2
  have h5 := Real.cos_sq_add_sin_sq (2 * Real.pi * t)
  rw [← hc, ← hd, h2, hd0] at h5
  norm_num at h5

/-- The loop `turn v w hw` is homotopic to the constant loop when there is a third vector `u`
with `v`, `w`, `u` linearly independent. -/
theorem turn_homotopic_refl {v w u : E} (hw : LinearIndependent ℝ ![v, w])
    (hu : LinearIndependent ℝ ![v, w, u]) :
    (turn v w hw).Homotopic (Path.refl _) := by
  have key : ∀ c₁ c₂ c₃ : ℝ, c₁ • v + c₂ • w + c₃ • u = 0 → c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
    intro c₁ c₂ c₃ h
    have h1 := Fintype.linearIndependent_iff.1 hu ![c₁, c₂, c₃] (by
      simpa [Fin.sum_univ_three, add_assoc] using h)
    exact ⟨h1 0, h1 1, h1 2⟩
  -- the loop pushed off the plane of `v`, `w` in the direction of `u`
  let lift : Path (⟨v, ne_zero_of_linearIndependent_pair hw⟩ : {u : E // u ≠ 0})
      ⟨v, ne_zero_of_linearIndependent_pair hw⟩ :=
    { toFun := fun t => ⟨Real.cos (2 * Real.pi * t) • v + Real.sin (2 * Real.pi * t) • w +
          (1 - Real.cos (2 * Real.pi * t)) • u, fun h => by
        obtain ⟨h1, h2, -⟩ := key _ _ _ h
        have h5 := Real.cos_sq_add_sin_sq (2 * Real.pi * t)
        rw [h1, h2] at h5
        norm_num at h5⟩
      continuous_toFun := Continuous.subtype_mk (by fun_prop) _
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }
  have hlift : ∀ t : I, (lift t).1 = Real.cos (2 * Real.pi * t) • v +
      Real.sin (2 * Real.pi * t) • w + (1 - Real.cos (2 * Real.pi * t)) • u := fun _ => rfl
  have step1 : (turn v w hw).Homotopic lift := by
    refine homotopic_of_segment_ne_zero _ _ fun t s h => ?_
    rw [turn_apply, hlift] at h
    set c := Real.cos (2 * Real.pi * t) with hc
    set d := Real.sin (2 * Real.pi * t) with hd
    have h1 : c • v + d • w + ((s : ℝ) * (1 - c)) • u = 0 := by
      rw [← h]
      module
    obtain ⟨h2, h3, -⟩ := key _ _ _ h1
    have h5 := Real.cos_sq_add_sin_sq (2 * Real.pi * t)
    rw [← hc, ← hd, h2, h3] at h5
    norm_num at h5
  have step2 : lift.Homotopic (Path.refl _) := by
    refine homotopic_of_segment_ne_zero _ _ fun t s h => ?_
    rw [hlift] at h
    set c := Real.cos (2 * Real.pi * t) with hc
    set d := Real.sin (2 * Real.pi * t) with hd
    have h1 : ((1 - (s : ℝ)) * c + (s : ℝ)) • v + ((1 - (s : ℝ)) * d) • w +
        ((1 - (s : ℝ)) * (1 - c)) • u = 0 := by
      rw [← h]
      simp only [Path.refl_apply]
      module
    obtain ⟨h2, -, h4⟩ := key _ _ _ h1
    rcases mul_eq_zero.1 h4 with h6 | h6
    · have hs : (s : ℝ) = 1 := by linarith
      rw [hs] at h2
      norm_num at h2
    · have hc1 : c = 1 := by linarith
      rw [hc1] at h2
      norm_num at h2
  exact step1.trans step2

end Path
