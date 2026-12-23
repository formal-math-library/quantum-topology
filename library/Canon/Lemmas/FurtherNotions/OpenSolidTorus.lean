/-
The open part of an embedded solid torus is open in a 3-manifold.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.TopManifold.Boundary

/-!
# Open solid tori in 3-manifolds

An embedding of the closed solid torus `D² × S¹` into a 3-manifold without boundary carries the open
solid torus to an open set, by invariance of domain
(`FurtherNotions.isOpen_image_openSolidTorus`).
-/

open Set Metric Topology

namespace FurtherNotions

/-- In a 3-manifold without boundary the open part of an embedded solid torus is open. -/
theorem isOpen_image_openSolidTorus {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {f : closedBall (0 : ℂ) 1 × Circle → M}
    (hf : Continuous f) (hi : Function.Injective f) : IsOpen (f '' {x | ‖(x.1 : ℂ)‖ < 1}) := by
  have hsub : ∀ z : ball (0 : ℂ) 1, (z : ℂ) ∈ closedBall (0 : ℂ) 1 := fun z =>
    ball_subset_closedBall z.2
  let g : ball (0 : ℂ) 1 × Circle → M := fun x => f (⟨x.1, hsub x.1⟩, x.2)
  have hg : IsOpenMap g := by
    refine Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin (2 + 1)))
      (F := EuclideanSpace ℝ (Fin 3)) rfl continuous_id Function.injective_id
      (fun a => TopManifold.exists_chart_prod ?_ (TopManifold.exists_chart_circle a.2))
      (fun q => ⟨chartAt _ q, mem_chart_source _ q⟩) (hf.comp (by fun_prop)) fun x y h => ?_
    · have : Nonempty (ball (0 : ℂ) 1) := ⟨a.1⟩
      refine ⟨(isOpen_ball.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans
        Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph, by simp⟩
    · have h' := hi h
      exact Prod.ext
        (Subtype.ext (congrArg (fun b : closedBall (0 : ℂ) 1 × Circle => (b.1 : ℂ)) h'))
        (congrArg (fun b : closedBall (0 : ℂ) 1 × Circle => b.2) h')
  convert hg.isOpen_range using 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(⟨x.1, mem_ball_zero_iff.2 hx⟩, x.2), rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, mem_ball_zero_iff.1 x.1.2, rfl⟩

end FurtherNotions
