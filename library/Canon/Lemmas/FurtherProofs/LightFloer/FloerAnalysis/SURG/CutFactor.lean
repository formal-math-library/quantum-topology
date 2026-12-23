/-
Lemmas of `CutFactor`, with lighter imports.
-/
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Order.CompletePartialOrder

/-!
# Cut triangles as factors

The lemmas of `FloerAnalysis.SURG.Proofs.CutFactor` that the proofs of the Floer groups use.

## Main results

* `FloerAnalysis.exists_mem_sphere_of_open_image'`
-/

open scoped Topology Real

open Set Function Filter Metric

noncomputable section

namespace FloerAnalysis

/-- A map of the disc into a region that is open inside, with no boundary point in the interior,
takes every other point of the region on the circle, if the region is a closed cell. -/
theorem exists_mem_sphere_of_open_image' {X : Type*} [TopologicalSpace X] [T2Space X]
    {w Ψ : ℂ → X} {T : Set X} (hw : ContinuousOn w (closedBall 0 1))
    (hwT : MapsTo w (closedBall 0 1) T) (hopen : IsOpen (w '' ball 0 1))
    (hΨc : ContinuousOn Ψ (closedBall 0 1)) (hΨ : Ψ '' closedBall 0 1 = T)
    (hΨi : Ψ '' ball 0 1 = interior T) (hsphere : ∀ z : ℂ, ‖z‖ = 1 → w z ∉ interior T)
    {q : X} (hq : q ∈ T) (hqi : q ∉ interior T) : ∃ z : ℂ, ‖z‖ = 1 ∧ w z = q := by
  set K := w '' closedBall 0 1
  have hK : IsClosed K := ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hw).isClosed
  have hUK : w '' ball 0 1 ⊆ K := image_mono ball_subset_closedBall
  have hUi : w '' ball 0 1 ⊆ interior T :=
    interior_maximal ((image_mono ball_subset_closedBall).trans hwT.image_subset) hopen
  have hconn : IsPreconnected (interior T) := hΨi ▸
    (convex_ball (0 : ℂ) 1).isPreconnected.image Ψ (hΨc.mono ball_subset_closedBall)
  have hin : interior T ⊆ w '' ball 0 1 := by
    refine hconn.subset_left_of_subset_union hopen hK.isOpen_compl
      (disjoint_left.2 fun p h h' => h' (hUK h)) (fun p hp => ?_)
      ⟨w 0, hUi (mem_image_of_mem w (mem_ball_self one_pos)),
        mem_image_of_mem w (mem_ball_self one_pos)⟩
    refine (em (p ∈ K)).imp ?_ id
    rintro ⟨z, hz, rfl⟩
    exact ⟨z, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).lt_of_ne fun h =>
      hsphere z h hp), rfl⟩
  have hTK : T ⊆ K := by
    rw [← hΨ, ← closure_ball (0 : ℂ) one_ne_zero]
    refine (ContinuousOn.image_closure (by rwa [closure_ball _ one_ne_zero])).trans ?_
    exact (closure_mono (hΨi ▸ hin.trans hUK)).trans hK.closure_eq.subset
  obtain ⟨z, hz, rfl⟩ := hTK hq
  exact ⟨z, (mem_closedBall_zero_iff.1 hz).eq_of_not_lt fun h =>
    hqi (hUi (mem_image_of_mem w (mem_ball_zero_iff.2 h))), rfl⟩

end FloerAnalysis

end
