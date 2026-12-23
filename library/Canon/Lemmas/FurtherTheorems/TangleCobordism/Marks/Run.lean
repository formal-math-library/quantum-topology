/-
Running along curves from one point to the next.
-/
import Mathlib.Algebra.Group.Action.Hom
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith

/-!
# Running along curves

The points of finitely many curves form a set `Q` on which the real numbers act by running along
the curves: `θ +ᵥ x` is the point at the time `θ` after the point `x`.  This file says when a
point is the next one of a set of points.

## Main definitions

* `FurtherTheorems.TangleCobordism.Runs S x y`: running on from `x`, one comes to `y` and meets no
  point of `S` before.

## Main results

* `FurtherTheorems.TangleCobordism.Runs.right_unique`,
  `FurtherTheorems.TangleCobordism.Runs.left_unique`: the next point and the point before are unique.
-/

namespace FurtherTheorems.TangleCobordism

variable {Q : Type*} [AddAction ℝ Q] {S S' : Set Q} {x x' y y' : Q}

/-- Running on from the point `x` one comes, after a positive time, to the point `y`, and meets no
point of the set `S` in between. -/
def Runs (S : Set Q) (x y : Q) : Prop :=
  ∃ δ > (0 : ℝ), δ +ᵥ x = y ∧ ∀ θ ∈ Set.Ioo 0 δ, θ +ᵥ x ∉ S

/-- If one comes from two points to the same point, one comes from the first to the second in the
difference of the times. -/
theorem sub_vadd_of_eq {s t : ℝ} (h : s +ᵥ x = t +ᵥ y) : (s - t) +ᵥ x = y := by
  rw [sub_eq_neg_add, ← vadd_vadd, h, vadd_vadd, neg_add_cancel, zero_vadd]

/-- Running on between two times from one point, if there is no point of the set in between. -/
theorem runs_of_lt {s t : ℝ} (h : s < t) (hS : ∀ θ ∈ Set.Ioo s t, θ +ᵥ x ∉ S) :
    Runs S (s +ᵥ x) (t +ᵥ x) := by
  refine ⟨t - s, by linarith, by rw [vadd_vadd, sub_add_cancel], fun θ hθ => ?_⟩
  rw [vadd_vadd]
  exact hS _ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩

/-- One meets no point of a smaller set. -/
theorem Runs.mono (h : Runs S x y) (hS : S' ⊆ S) : Runs S' x y := by
  obtain ⟨δ, hδ, e, h⟩ := h
  exact ⟨δ, hδ, e, fun θ hθ h' => h θ hθ (hS h')⟩

/-- The next point of a set is unique. -/
theorem Runs.right_unique (h : Runs S x y) (h' : Runs S x y') (hy : y ∈ S) (hy' : y' ∈ S) :
    y = y' := by
  obtain ⟨δ, hδ, rfl, h⟩ := h
  obtain ⟨δ', hδ', rfl, h'⟩ := h'
  rcases lt_trichotomy δ δ' with hlt | rfl | hlt
  · exact absurd hy (h' δ ⟨hδ, hlt⟩)
  · rfl
  · exact absurd hy' (h δ' ⟨hδ', hlt⟩)

/-- The point of a set from which one comes next to a point is unique. -/
theorem Runs.left_unique (h : Runs S x y) (h' : Runs S x' y) (hx : x ∈ S) (hx' : x' ∈ S) :
    x = x' := by
  obtain ⟨δ, hδ, rfl, h⟩ := h
  obtain ⟨δ', hδ', e, h'⟩ := h'
  rcases lt_trichotomy δ δ' with hlt | rfl | hlt
  · refine absurd hx ?_
    rw [← sub_vadd_of_eq e]
    exact h' _ ⟨by linarith, by linarith⟩
  · rw [← sub_vadd_of_eq e, sub_self, zero_vadd]
  · refine absurd hx' ?_
    rw [← sub_vadd_of_eq e.symm]
    exact h _ ⟨by linarith, by linarith⟩

/-- One runs on from a point at which one does not stop. -/
theorem Runs.trans {z : Q} (h : Runs S x y) (hy : y ∉ S) (h' : Runs S y z) : Runs S x z := by
  obtain ⟨δ, hδ, rfl, h⟩ := h
  obtain ⟨δ', hδ', rfl, h'⟩ := h'
  refine ⟨δ' + δ, by linarith, (vadd_vadd _ _ _).symm, fun θ hθ => ?_⟩
  rcases lt_trichotomy θ δ with hlt | rfl | hlt
  · exact h θ ⟨hθ.1, hlt⟩
  · exact hy
  · rw [← sub_add_cancel θ δ, ← vadd_vadd]
    exact h' _ ⟨by linarith, by linarith [hθ.2]⟩

/-- The points of curves that are run backwards. -/
def Backwards (Q : Type*) : Type _ := Q

instance : AddAction ℝ (Backwards Q) :=
  AddAction.compHom Q (AddEquiv.neg ℝ : ℝ →+ ℝ)

/-- Backwards one runs from the end to the start. -/
theorem runs_backwards_iff : Runs (Q := Backwards Q) S x y ↔ Runs S y x := by
  have key : ∀ {s t : ℝ} {x y : Q}, t +ᵥ x = y → s +ᵥ y = (s + t) +ᵥ x := by
    rintro s t x _ rfl
    rw [vadd_vadd]
  constructor
  · rintro ⟨δ, hδ, e, h⟩
    have e : -δ +ᵥ x = y := e
    refine ⟨δ, hδ, by rw [key e, add_neg_cancel, zero_vadd], fun θ hθ h' => ?_⟩
    refine h (δ - θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩ ?_
    rw [key e] at h'
    have e' : θ + -δ = -(δ - θ) := by linarith
    rwa [e'] at h'
  · rintro ⟨δ, hδ, e, h⟩
    refine ⟨δ, hδ, ?_, fun θ hθ h' => ?_⟩
    · show -δ +ᵥ x = y
      rw [key e, neg_add_cancel, zero_vadd]
    · have h' : -θ +ᵥ x ∈ S := h'
      rw [key e] at h'
      exact h _ ⟨by linarith [hθ.2], by linarith [hθ.1]⟩ h'

end FurtherTheorems.TangleCobordism
