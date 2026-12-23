/-
Surfaces pushed into the 4-ball and the ball cut along their traces.
-/
import Canon.Lemmas.GordonLitherland.Branched.CutBall
import Canon.Published3.Knot.PushIn

/-!
# Pushed surfaces in the proof of the theorem of Gordon and Litherland

The proof pushes a surface `F` in `ℝ³` with boundary a link into the 4-ball to a depth `f`.  For the
depth of a push its sets are the official ones.

* `Published3.Links.isDepth_depth`: the depth of a push is a depth in the proof.
* `Published3.Links.branchSet_eq_pushIn`: the pushed surface.
* `Published3.Links.cutSet_eq_pushTrace`: the trace of the push.
* `Published3.Links.cutBall_eq_cutBall`: the ball cut along the trace.
-/

open Set Knot.GordonLitherland
open scoped Manifold

namespace Published3.Links

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} (P : Push L F)

/-- The depth of a push of `F` is a depth for pushing `F` off the link. -/
theorem isDepth_depth (hL : L.carrier ⊆ F) : IsDepth F L.carrier P.depth :=
  ⟨hL, P.contDiff_depth.continuous, P.depth_eq_zero, P.depth_mem_Ioo⟩

/-- The surface pushed into the ball is the official one. -/
theorem branchSet_eq_pushIn : branchSet F P.depth = pushIn P :=
  rfl

/-- **The trace of the push.**  The points between the pushed surface and the boundary sphere are
the points that the surface meets on its way. -/
theorem cutSet_eq_pushTrace : cutSet F P.depth = pushTrace P := by
  have hP : ∀ x ∈ F, 0 ≤ P.depth x := fun x hx => by
    by_cases h : x ∈ L.carrier
    · exact (P.depth_eq_zero x h).ge
    · exact (P.depth_mem_Ioo x ⟨hx, h⟩).1.le
  ext y
  simp only [cutSet, pushTrace, mem_image, mem_iUnion, Prod.exists]
  constructor
  · rintro ⟨x, ρ, ⟨hx, h1, h2⟩, rfl⟩
    rcases (hP x hx).eq_or_lt with h0 | h0
    · obtain rfl : ρ = 1 := le_antisymm h2 (by simpa [← h0] using h1)
      exact ⟨0, by simp, x, hx, by simp⟩
    · refine ⟨(1 - ρ) / P.depth x, ⟨div_nonneg (by linarith) h0.le, ?_⟩, x, hx, ?_⟩
      · rw [div_le_one h0]
        linarith
      · simp [div_mul_cancel₀ _ h0.ne']
  · rintro ⟨t, ht, x, hx, rfl⟩
    refine ⟨x, 1 - t * P.depth x, ⟨hx, ?_, ?_⟩, rfl⟩
    · nlinarith [hP x hx, ht.2]
    · nlinarith [hP x hx, ht.1]

/-- **The cut ball.**  The ball without the trace of the push is the official one. -/
theorem cutBall_eq_cutBall : Knot.GordonLitherland.cutBall F P.depth = Published3.cutBall P := by
  rw [Knot.GordonLitherland.cutBall, Published3.cutBall, cutSet_eq_pushTrace]

end Published3.Links
