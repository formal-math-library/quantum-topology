/-
Stretches of a surface round finitely many points.
-/
import Canon.Lemmas.Lasagna.SphereSquare.Position.Combine
import Canon.Lemmas.Lasagna.SphereSquare.Position.Implant
import Canon.Lemmas.Manifold.RadialPush
import Mathlib.Analysis.Complex.Basic

/-!
# Stretches of a surface

An isotopy of a surface fixes finitely many points and everything outside discs round them, and
pushes the points of these discs that are not close to the centres towards the boundary.

## Main results

* `FurtherNotions.PointAction.exists_surfaceStretch`
-/

open Function Metric Set Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.PointAction

/-- **A radial stretch of the plane.**  It is supported in the disc of radius `r` without its
centre, and moves the points of norm at least `ρ` beyond the circle of radius `s`. -/
theorem exists_radialStretch {ρ s r : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (hs : s < r) :
    ∃ T : ℝ → ℂ → ℂ, IsSupportedFamily {v | 0 < ‖v‖ ∧ ‖v‖ < r} T ∧ ∀ v, ρ ≤ ‖v‖ → s < ‖T 1 v‖ := by
  have hb : 0 < min (1 / 2) (ρ / (2 * r)) := by positivity
  obtain ⟨T, hT, h⟩ := exists_supportedFamily_radialPush (Q := closedBall (0 : ℂ) r)
    (N := {v | s < ‖v‖}) (P := {v | ρ ≤ ‖v‖ ∧ ‖v‖ ≤ r}) (b := min (1 / 2) (ρ / (2 * r)))
    (c := ρ / r) (isCompact_closedBall 0 r) (convex_closedBall 0 r)
    (by rw [interior_closedBall _ hr.ne']; exact mem_ball_self hr)
    (isOpen_lt continuous_const continuous_norm)
    (by
      rw [frontier_closedBall _ hr.ne']
      exact fun v hv => hs.trans_eq (mem_sphere_zero_iff_norm.1 hv).symm)
    (fun v hv => mem_closedBall_zero_iff.2 hv.2) hb.le
    ((min_le_left _ _).trans_lt one_half_lt_one)
    ((min_le_right _ _).trans_lt (div_lt_div_of_pos_left hρ hr (by linarith)))
    fun v hv => by
      rw [gauge_closedBall hr.le]
      exact div_le_div_of_nonneg_right hv.1 hr.le
  have hT' : IsSupportedFamily {v : ℂ | 0 < ‖v‖ ∧ ‖v‖ < r} T := hT.mono fun v hv => by
    rw [interior_closedBall _ hr.ne'] at hv
    have h1 : 0 < ‖v‖ / r := hb.trans (by simpa [gauge_closedBall hr.le] using hv.2)
    exact ⟨(div_pos_iff_of_pos_right hr).1 h1, mem_ball_zero_iff.1 hv.1⟩
  refine ⟨T, hT', fun v hv => ?_⟩
  rcases le_or_gt ‖v‖ r with h1 | h1
  · exact (h ⟨v, ⟨hv, h1⟩, rfl⟩).1
  · rw [hT'.eq_of_notMem 1 fun h2 => h2.2.not_gt h1]
    exact hs.trans h1

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {ι : Type*} [Finite ι] {E : ι → ℂ → S}

/-- **A stretch of a surface** round the centres of finitely many disjoint charts.  It fixes them
and everything outside the discs of radius `r`, and moves the points of norm at least `ρ` in the
charts beyond the circles of radius `s`. -/
theorem exists_surfaceStretch (hE : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (E i))
    (hEi : ∀ i, Injective (E i)) (hEd : Pairwise fun i j => Disjoint (range (E i)) (range (E j)))
    {ρ s r : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (hs : s < r) :
    ∃ F : ℝ → S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S, Lasagna.IsFixingIsotopy F ∧
      (∀ t x, (∀ i v, E i v = x → v = 0 ∨ r ≤ ‖v‖) → F t x = x) ∧
      ∀ i v, ρ ≤ ‖v‖ → ∃ w, s < ‖w‖ ∧ F 1 (E i v) = E i w := by
  obtain ⟨T, hT, hT1⟩ := exists_radialStretch hρ hr hs
  have hO : IsOpen {v : ℂ | 0 < ‖v‖ ∧ ‖v‖ < r} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  choose θ hθ hoff hon using fun i => hT.exists_isFixingIsotopy hO (fun v _ => hE i v)
    (hEi i).injOn fun v _ => BoundarylessManifold.isInteriorPoint
  obtain ⟨F, h1, h2, h3⟩ := Lasagna.exists_isFixingIsotopy_combine
    (fun i => E i '' {v : ℂ | 0 < ‖v‖ ∧ ‖v‖ < r})
    (fun i j hij => (hEd hij).mono (image_subset_range _ _) (image_subset_range _ _)) θ hθ hoff
  have hfix : ∀ t x, (∀ i v, E i v = x → v = 0 ∨ r ≤ ‖v‖) → F t x = x := fun t x hx =>
    h2 t x fun i ⟨v, hv, h⟩ => (hx i v h).elim (norm_pos_iff.1 hv.1) hv.2.not_ge
  refine ⟨F, h1, hfix, fun i v hv => ?_⟩
  by_cases h : ‖v‖ < r
  · exact ⟨T 1 v, hT1 v hv, (h3 i 1 _ ⟨v, ⟨hρ.trans_le hv, h⟩, rfl⟩).trans
      (hon i 1 v ⟨hρ.trans_le hv, h⟩)⟩
  · refine ⟨v, hs.trans_le (not_lt.1 h), hfix 1 _ fun j w hw => ?_⟩
    obtain rfl : i = j := by_contra fun hij =>
      disjoint_left.1 (hEd hij) (mem_range_self v) (hw ▸ mem_range_self w)
    exact hEi i hw ▸ Or.inr (not_lt.1 h)

end FurtherNotions.PointAction
