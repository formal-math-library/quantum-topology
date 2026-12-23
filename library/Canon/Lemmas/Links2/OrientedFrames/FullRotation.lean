/-
The full rotations of frames generate the fundamental group of a fibre of the frame bundle.
-/
import Canon.Lemmas.Manifold.SpinTorsor
import Canon.Published2.OrientedFrames.Principal

/-!
# Full rotations generate

A loop of frames over one point of the manifold is, up to homotopy, a product of full rotations and
their inverses.  So the classes of the full rotations generate the kernel of the projection of the
oriented frame bundle on fundamental groups.
-/

open scoped Manifold
open Manifold Module

noncomputable section

namespace Published2.OrientedFrames

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Manifold.Orientation I M}

/-- The classes of the full rotations generate the kernel of the projection of the frame bundle on
fundamental groups, that is, the classes of the loops of frames over one point. -/
theorem closure_isFullRotation (p₀ : OrientedFrameBundle o) :
    Subgroup.closure {g : FundamentalGroup (OrientedFrameBundle o) p₀ |
      ∃ (i j : Fin (finrank ℝ E)) (h : i ≠ j) (γ : C(Circle, OrientedFrameBundle o)),
        IsFullRotation i j h γ ∧ FundamentalGroup.RepresentsLoop g γ} =
      (FundamentalGroup.map (projection o) p₀).ker := by
  refine le_antisymm ((Subgroup.closure_le _).2 ?_) fun g hg => ?_
  · rintro g ⟨i, j, h, γ, ⟨p, rfl⟩, hg⟩
    exact SpinStructureB.map_proj_eq_one hg
  obtain ⟨ℓ, hℓ, rfl⟩ := FundamentalGroup.exists_path_fiber_of_map_eq_one
    OrientedFrameBundle.proj (OrientedFrameBundle.exists_isOpen_transport o) p₀ g hg
  obtain ⟨μ, hμ⟩ := OrientedFrameBundle.exists_path_frameOfMatrix_eq p₀ ℓ hℓ
  have h1 := OrientedFrameBundle.frameOfMatrix_one p₀
  have h3 : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ) =
      FundamentalGroup.mapOfEq (OrientedFrameBundle.frameOfMatrix p₀) h1
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ)) := by
    rw [FundamentalGroup.mapOfEq_apply]
    change Path.Homotopic.Quotient.mk ℓ = (Path.Homotopic.Quotient.map
      (Path.Homotopic.Quotient.mk μ) (OrientedFrameBundle.frameOfMatrix p₀)).cast _ _
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    congr 1
    exact Path.ext (funext fun t => (hμ t).symm)
  rw [h3]
  have hm : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ) ∈ Subgroup.closure (Set.range
      fun q : {q : Fin (finrank ℝ E) × Fin (finrank ℝ E) // q.1 ≠ q.2} =>
        Matrix.rotationClass q.1.1 q.1.2 q.2) := by
    rw [Matrix.DetPos.closure_rotationClass]
    exact Subgroup.mem_top _
  refine Subgroup.closure_induction (p := fun x _ =>
    FundamentalGroup.mapOfEq (OrientedFrameBundle.frameOfMatrix p₀) h1 x ∈ Subgroup.closure _)
    ?_ ?_ ?_ ?_ hm
  · rintro x ⟨q, rfl⟩
    refine Subgroup.subset_closure ⟨q.1.1, q.1.2, q.2,
      OrientedFrameBundle.rotationLoop p₀ q.1.1 q.1.2 q.2, ⟨p₀, rfl⟩, ?_⟩
    have h2 : FundamentalGroup.mapOfEq (OrientedFrameBundle.frameOfMatrix p₀) h1
        (Matrix.rotationClass q.1.1 q.1.2 q.2) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          ((FundamentalGroup.circleLoop
            (OrientedFrameBundle.rotationLoop p₀ q.1.1 q.1.2 q.2)).cast
              (OrientedFrameBundle.rotationLoop_one p₀ q.1.1 q.1.2 q.2).symm
              (OrientedFrameBundle.rotationLoop_one p₀ q.1.1 q.1.2 q.2).symm)) := by
      rw [FundamentalGroup.mapOfEq_apply]
      change (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk _)
        (OrientedFrameBundle.frameOfMatrix p₀)).cast _ _ = Path.Homotopic.Quotient.mk _
      rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
      congr 1
      refine Path.ext (funext fun t => ?_)
      exact OrientedFrameBundle.frameOfMatrix_rotationLoop p₀ q.1.1 q.1.2 q.2 _
    rw [h2]
    exact FundamentalGroup.representsLoop_cast_circleLoop _ _
  · rw [map_one]
    exact one_mem _
  · intro x y _ _ hx hy
    rw [map_mul]
    exact mul_mem hx hy
  · intro x _ hx
    rw [map_inv]
    exact inv_mem hx

end Published2.OrientedFrames
