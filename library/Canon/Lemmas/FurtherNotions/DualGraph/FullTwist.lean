/-
The framing of one ribbon of a diagram is turned once around the ribbon.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.Tangle.Unfolding
import Canon.RibbonGraph.Diagram
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Full twists of the ribbons of a diagram

On a part of a ribbon its framing is turned once around the ribbon.  This changes neither the curves
nor the coupons of the diagram.

## Main definitions

* `FurtherNotions.DualGraph.turnedFraming`: a framing of a curve with a full turn.
* `FurtherNotions.DualGraph.twistDiagram`: a diagram with a full twist in one ribbon.
-/

open scoped ContDiff Topology
open CategoryTheory RibbonGraphB Set

noncomputable section

universe v u

namespace FurtherNotions.DualGraph

/-! ### Turned framings -/

section Framings

variable {γ ν : ℝ → ℝ × ℝ × ℝ} {a b : ℝ}

/-- The angle of a full turn between `a` and `b`. -/
def turn (a b u : ℝ) : ℝ :=
  2 * Real.pi * Real.smoothTransition ((u - a) / (b - a))

/-- The framing `ν` of the curve `γ` with a full turn around the curve between `a` and `b`. -/
def turnedFraming (γ ν : ℝ → ℝ × ℝ × ℝ) (a b u : ℝ) : ℝ × ℝ × ℝ :=
  Real.cos (turn a b u) • ν u + Real.sin (turn a b u) • TangleB.cross (deriv γ u) (ν u)

/-- The framing does not change before or after the turn. -/
theorem turnedFraming_eq (h : a < b) {u : ℝ} (hu : u ∉ Ioo a b) :
    turnedFraming γ ν a b u = ν u := by
  have hab := sub_pos.2 h
  by_cases h1 : u ≤ a
  · have : turn a b u = 0 := by
      rw [turn, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hab.le), mul_zero]
    simp [turnedFraming, this]
  · have h2 : b ≤ u := by
      by_contra h3
      exact hu ⟨not_le.1 h1, not_le.1 h3⟩
    have : turn a b u = 2 * Real.pi := by
      rw [turn, Real.smoothTransition.one_of_one_le ((one_le_div hab).2 (by linarith)), mul_one]
    simp [turnedFraming, this]

/-- In the middle of the turn the framing is the opposite one. -/
theorem turnedFraming_middle (h : a < b) :
    turnedFraming γ ν a b ((a + b) / 2) = -ν ((a + b) / 2) := by
  have e : ((a + b) / 2 - a) / (b - a) = 1 / 2 := by
    field_simp [(sub_pos.2 h).ne']
    ring
  have : turn a b ((a + b) / 2) = Real.pi := by
    rw [turn, e, Real.smoothTransition_half]
    ring
  simp [turnedFraming, this]

/-- A turned framing is smooth. -/
theorem contDiff_turnedFraming (hγ : ContDiff ℝ ∞ γ) (hν : ContDiff ℝ ∞ ν) :
    ContDiff ℝ ∞ (turnedFraming γ ν a b) := by
  have hd : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.1 hγ).2
  have ht : ContDiff ℝ ∞ (turn a b) := contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))
  have hc : ContDiff ℝ ∞ fun u => TangleB.cross (deriv γ u) (ν u) := by
    unfold TangleB.cross
    fun_prop
  exact ((Real.contDiff_cos.comp ht).smul hν).add ((Real.contDiff_sin.comp ht).smul hc)

/-- A turned framing is nowhere tangent to its curve. -/
theorem linearIndependent_turnedFraming {u : ℝ} (h : LinearIndependent ℝ ![deriv γ u, ν u]) :
    LinearIndependent ℝ ![deriv γ u, turnedFraming γ ν a b u] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro x y hxy
  have hpos := TangleB.dotL_cross_self_pos (LinearIndependent.pair_iff.2 h)
  have h1 := congrArg (TangleB.dotL (TangleB.cross (deriv γ u) (ν u))) hxy
  simp only [turnedFraming, map_add, map_smul, TangleB.dotL_cross_left, TangleB.dotL_cross_right,
    smul_eq_mul, mul_zero, zero_add, map_zero, mul_eq_zero, hpos.ne', or_false] at h1
  rcases h1 with h1 | h1
  · obtain ⟨h2, -⟩ := h x 0 (by simpa [h1] using hxy)
    exact ⟨h2, h1⟩
  · have h2 : Real.cos (turn a b u) ≠ 0 := fun h2 => by
      simpa [h1, h2] using Real.sin_sq_add_cos_sq (turn a b u)
    obtain ⟨h3, h4⟩ := h x (y * Real.cos (turn a b u)) (by
      simpa [turnedFraming, h1, smul_smul] using hxy)
    exact ⟨h3, (mul_eq_zero.1 h4).resolve_right h2⟩

end Framings

/-! ### Twisted ribbons -/

section Twist

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Near the ends of the unit interval one is outside a smaller interval. -/
theorem notMem_Ioo_nhds {a b : ℝ} (ha : 0 < a) (hb : b < 1) (e : Bool) :
    ∀ᶠ s in 𝓝 (level e), s ∉ Ioo a b := by
  cases e
  · filter_upwards [Iio_mem_nhds ha] with s hs h using lt_asymm hs h.1
  · filter_upwards [Ioi_mem_nhds hb] with s hs h using lt_asymm hs h.2

/-- The framings do not change outside the turn. -/
theorem update_turnedFraming_eq {n : ℕ} {γ ν : Fin n → ℝ → ℝ × ℝ × ℝ} {r r' : Fin n} {a b s : ℝ}
    (hab : a < b) (hs : s ∉ Ioo a b) :
    Function.update ν r (turnedFraming (γ r) (ν r) a b) r' s = ν r' s := by
  obtain rfl | h := eq_or_ne r' r
  · rw [Function.update_self, turnedFraming_eq hab hs]
  · rw [Function.update_of_ne h]

/-- The diagram `X` with a full twist in the ribbon `r` between its parameters `a` and `b`. -/
def twistDiagram {A B : Boundary C} (X : Diagram A B) (r : Fin X.graph.ribbons) {a b : ℝ}
    (hr : X.graph.annular r = false) (ha : 0 < a) (hab : a < b) (hb : b < 1) : Diagram A B where
  __ := X
  framing := Function.update X.framing r (turnedFraming (X.strand r) (X.framing r) a b)
  framing_contDiff r' := by
    obtain rfl | h := eq_or_ne r' r
    · rw [Function.update_self]
      exact contDiff_turnedFraming (X.strand_contDiff r') (X.framing_contDiff r')
    · rw [Function.update_of_ne h]
      exact X.framing_contDiff r'
  framing_independent r' s hs := by
    obtain rfl | h := eq_or_ne r' r
    · rw [Function.update_self]
      exact linearIndependent_turnedFraming (X.framing_independent r' s hs)
    · rw [Function.update_of_ne h]
      exact X.framing_independent r' s hs
  annular_periodic r' hr' := by
    rw [Function.update_of_ne (by rintro rfl; simp [hr] at hr')]
    exact X.annular_periodic r' hr'
  legs_attached c top := by
    obtain ⟨xs, h1, h2, h3⟩ := X.legs_attached c top
    refine ⟨xs, h1, h2, h3.imp fun p x h => ⟨h.1, h.2.1, ?_⟩⟩
    rw [update_turnedFraming_eq hab (notMem_Ioo_nhds ha hb p.2).self_of_nhds]
    exact h.2.2
  free_end p hp := by
    obtain ⟨top, q, hq, h1, h2, h3, h4, h5⟩ := X.free_end p hp
    have he := update_turnedFraming_eq (γ := X.strand) (ν := X.framing) (r := r) (r' := p.1) hab
      (notMem_Ioo_nhds ha hb p.2).self_of_nhds
    refine ⟨top, q, hq, h1, h2, h3, he.trans h4, ?_⟩
    filter_upwards [h5, nhdsWithin_le_nhds (notMem_Ioo_nhds ha hb p.2)] with s hs hs'
    exact ⟨hs.1, hs.2.1, (update_turnedFraming_eq hab hs').trans (hs.2.2.trans he.symm)⟩

end Twist

end FurtherNotions.DualGraph
