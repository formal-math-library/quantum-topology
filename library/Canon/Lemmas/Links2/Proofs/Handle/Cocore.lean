import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.SweepFamily
import Canon.Published2.Handle.Cocore

/-!
# The discs through the centres of the boxes

The boxes round the critical points of index two on a four-manifold are handles `D² × D²`.  The disc
of a box that comes from its centre is the interior of the cocore of radius `2`.

## Main results

* `Published2.Links.Handle.axisDisc_eq_iUnion`: the disc is the union of the smaller cocores.
* `Published2.Links.Handle.closure_axisDisc`: the cocore of radius `2` is the closure of the disc.
-/

open Set Metric HandleCalculus.Cerf

namespace Published2.Links.Handle

variable {M : Type*}

/-- **The disc through the centre of a box is the union of the cocores of radius less than `2`.** -/
theorem axisDisc_eq_iUnion (d : ℂ × ℂ → M) :
    axisDisc d = ⋃ r < (2 : ℝ), Published2.Handle.cocore d r := by
  ext x
  simp only [axisDisc, Published2.Handle.cocore, mem_image, mem_iUnion, mem_prod, mem_singleton_iff,
    mem_ball_zero_iff, mem_closedBall_zero_iff, exists_prop, Prod.exists]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨‖y‖, hy, 0, y, ⟨rfl, le_rfl⟩, rfl⟩
  · rintro ⟨r, hr, _, y, ⟨rfl, hy⟩, rfl⟩
    exact ⟨y, hy.trans_lt hr, rfl⟩

/-- **The cocore of radius `2` is the closure of the disc** when the box is continuous and lies in a
Hausdorff space. -/
theorem closure_axisDisc [TopologicalSpace M] [T2Space M] {d : ℂ × ℂ → M} (hd : Continuous d) :
    closure (axisDisc d) = Published2.Handle.cocore d 2 := by
  have h1 : Published2.Handle.cocore d 2 = (fun y : ℂ => d (0, y)) '' closedBall 0 2 := by
    rw [Published2.Handle.cocore, singleton_prod, image_image]
  rw [h1, axisDisc, ← closure_ball (0 : ℂ) two_ne_zero]
  refine (image_closure_of_isCompact ?_ ?_).symm
  · rw [closure_ball (0 : ℂ) two_ne_zero]
    exact isCompact_closedBall 0 2
  · exact (hd.comp (Continuous.prodMk_right 0)).continuousOn

end Published2.Links.Handle
