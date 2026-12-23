import Canon.Lemmas.TopManifold.Boundary
import Canon.TopManifold.FlatDisc
import Canon.TopologicalFour.Immersion.DiscWithNormalBundle
import Mathlib.Analysis.Complex.Isometry

/-!
# The two versions of a flat disc with a normal bundle

An open embedding of the product of the disc and the plane in a 4-manifold takes exactly the points
over the circle to the boundary, by invariance of domain.  So the flat discs, parametrised by the
closed ball of the plane, and the discs with normal bundles, parametrised by the smooth closed disc,
are the same.

## Main results

* `Published2.Links.FlatDisc.isFlatDiscEmbedding_iff`
* `Published2.Links.FlatDisc.isDiscWithNormalBundle_iff`
-/

open Metric Topology TopologicalFour
open scoped Manifold

noncomputable section

namespace Published2.Links.FlatDisc

/-- The plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The identification of the plane with the complex numbers. -/
def toComplex : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

/-- The closed ball of the plane is the closed disc. -/
def disc : closedBall (0 : Plane) 1 ≃ₜ ClosedDisc where
  toFun x := .mk (toComplex x) ((toComplex.norm_map x).trans_le (mem_closedBall_zero_iff.1 x.2))
  invFun x := ⟨toComplex.symm x.val, by simpa using x.norm_val_le⟩
  left_inv x := by simp
  right_inv x := by ext; simp
  continuous_toFun := Continuous.subtype_mk (toComplex.continuous.comp continuous_subtype_val) _
  continuous_invFun :=
    (toComplex.symm.continuous.comp ClosedDisc.continuous_val).subtype_mk
      fun x => by simpa using x.norm_val_le

theorem norm_val_disc (x : closedBall (0 : Plane) 1) : ‖(disc x).val‖ = ‖(x : Plane)‖ :=
  toComplex.norm_map x

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]

/-- An open embedding of the product of the closed ball and the plane in a 4-manifold is a flat
disc: the points over the circle are those that go to the boundary. -/
theorem isFlatDiscEmbedding_iff {e : closedBall (0 : Plane) 1 × Plane → M} :
    TopManifold.IsFlatDiscEmbedding e ↔ IsOpenEmbedding e := by
  refine ⟨fun h => h.1, fun h => ⟨h, fun p => ?_⟩⟩
  have hd := TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 4)
    (disc.prodCongr (.refl Plane)).isOpenEmbedding p
  rw [← TopManifold.boundary_eq_modelBoundary, TopManifold.mem_boundary_iff_of_isOpenEmbedding h,
    ← hd]
  refine (TopManifold.mem_boundary_prod_iff (k := 2) (m := 2)
    ⟨chartAt _ (disc p.1), mem_chart_source _ _⟩ ⟨chartAt _ p.2, mem_chart_source _ _⟩).trans ?_
  rw [TopManifold.boundary_eq_modelBoundary]
  exact (ClosedDisc.isBoundaryPoint_iff _).trans (by rw [← norm_val_disc])

/-- The discs with a normal bundle are the flat discs together with their cores. -/
theorem isDiscWithNormalBundle_iff {d : ClosedDisc → M} {e : ClosedDisc × Plane → M} :
    IsDiscWithNormalBundle d e ↔
      TopManifold.IsFlatDiscEmbedding (e ∘ disc.prodCongr (.refl Plane)) ∧
        ∀ x, e (x, 0) = d x := by
  rw [isFlatDiscEmbedding_iff, IsDiscWithNormalBundle]
  refine and_congr_left fun _ => ⟨fun h => h.comp (Homeomorph.isOpenEmbedding _), fun h => ?_⟩
  have h' := h.comp (disc.prodCongr (.refl Plane)).symm.isOpenEmbedding
  rwa [Function.comp_assoc, Homeomorph.self_comp_symm] at h'

end Published2.Links.FlatDisc
