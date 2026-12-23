/-
Ellipses in vertical planes as crossing circles.
-/
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Diagram.PlaneDet
import Canon.Lemmas.Diagram.VertEllipse
import Canon.Published2.CrossingCircle

/-!
# Ellipses as crossing circles

A crossing circle is an ellipse in a vertical plane.

## Main results

* `Published2.CrossingCircle.isCrossingCircle_ellipse`: an ellipse around the two strands of a
  crossing is a crossing circle.
* `Published2.CrossingCircle.IsCrossingCircle.ellipse`: the converse.
-/

open Diagram Real Set
open scoped Manifold

namespace Published2.CrossingCircle

variable {p u : EuclideanSpace ℝ (Fin 2)} {c r : ℝ} {n k : ℕ} {D : PlaneDiagram n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- A crossing without bigons is a string of bigons. -/
theorem isBigonString_single (hp : p ∈ D.crossings) : IsBigonString D ![p] ![] :=
  ⟨fun m => by rwa [Fin.fin_one_eq_zero m], fun m => m.elim0, fun l => l.elim0⟩

/-- An ellipse around the two strands of a crossing of a string of bigons is a crossing circle. -/
theorem isCrossingCircle_ellipse (hD : D.IsProjectionOf L)
    {v : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)} {B : Fin k → Set (EuclideanSpace ℝ (Fin 2))}
    (hv : IsBigonString D v B) (m : Fin (k + 1)) (hr : 0 < r)
    (hB : ∀ l, ∀ a : ℝ, |a| ≤ 1 → v m + a • u ∉ B l)
    (h : ∀ i t, D i t = v m → planeDet (deriv (D i) t) u ≠ 0 ∧ |L i t 2 - c| < r)
    (hthin : ∀ i t (a : ℝ), |a| ≤ 1 → D i t = v m + a • u → a = 0) :
    IsCrossingCircle D L v B (range (vertEllipse (v m) u c r)) := by
  refine ⟨hD, hv, m, u, c, r, rfl, fun l => disjoint_right.2 fun q hq => ?_, fun i t hit => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := mem_image_vertProj_vertEllipse.1 hq
    exact hB l a ha
  · obtain ⟨a, ha, hit⟩ := mem_image_vertProj_vertEllipse.1 hit
    obtain rfl := hthin i t a ha hit
    rw [zero_smul, add_zero] at hit
    obtain ⟨h1, h2⟩ := h i t hit
    have hu : u ≠ 0 := fun h0 => h1 (by simp [h0, planeDet])
    exact ⟨hit, (mem_convexHull_vertEllipse_diff_iff hu hr ((hD.1 i t).symm.trans hit)).2 h2,
      linearIndependent_of_planeDet_ne_zero h1⟩

/-- An ellipse over a crossing without bigons is a crossing circle only if it lies transverse to the
two strands and goes around them. -/
theorem IsCrossingCircle.ellipse (hr : 0 < r)
    (h : IsCrossingCircle D L ![p] ![] (range (vertEllipse p u c r))) :
    p ∈ D.crossings ∧ ∀ i t, D i t = p → planeDet (deriv (D i) t) u ≠ 0 ∧ |L i t 2 - c| < r := by
  obtain ⟨hD, hv, m, u', c', r', hC, -, hL⟩ := h
  refine ⟨hv.1 0, fun i t hit => ?_⟩
  obtain rfl := Fin.fin_one_eq_zero m
  obtain ⟨-, h2, h3⟩ := hL i t (mem_image_vertProj_vertEllipse.2 ⟨0, by simp, by simpa using hit⟩)
  have hu : ∃ a : ℝ, a • u = u' := by
    have : vertEllipse p u' c' r' 0 ∈ range (vertEllipse p u c r) :=
      hC ▸ mem_range_self 0
    obtain ⟨θ, hθ⟩ := this
    have := congrArg vertProj hθ
    rw [vertProj_vertEllipse, vertProj_vertEllipse, cos_zero, one_smul, add_right_inj] at this
    exact ⟨_, this⟩
  obtain ⟨a, rfl⟩ := hu
  have h4 := planeDet_ne_zero_of_linearIndependent h3
  have h5 : planeDet (deriv (D i) t) u ≠ 0 := fun h0 => h4 (by
    simp only [planeDet, PiLp.smul_apply, smul_eq_mul] at h0 ⊢
    linear_combination a * h0)
  have hu : u ≠ 0 := fun h0 => h5 (by simp [h0, planeDet])
  exact ⟨h5, (mem_convexHull_vertEllipse_diff_iff hu hr ((hD.1 i t).symm.trans hit)).1 h2⟩

end Published2.CrossingCircle
