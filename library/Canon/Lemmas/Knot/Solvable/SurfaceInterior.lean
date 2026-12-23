/-
Framed surfaces in a four-manifold.
-/
import Canon.TopManifold.FramedSurface
import Canon.Lemmas.SingularHomology.SurfaceClass
import Canon.Lemmas.Surface.StandardModel
import Canon.Lemmas.TopManifold.Boundary

/-!
# Framed surfaces in a four-manifold

* `TopManifold.IsFramedSurface.subset_compl_boundary`: by invariance of domain, a framed surface
  of a space contains no boundary point of dimension four.
* `TopManifold.MeetOnceTransversely.symm`: meeting transversely in one point is symmetric.
-/

open Set Topology

namespace TopManifold

/-- **A framed surface lies in the interior.**  Its tubular neighbourhood is covered by charts
into `ℝ⁴`, so none of its points is a boundary point. -/
theorem IsFramedSurface.subset_compl_boundary {W : Type*} [TopologicalSpace W] {S : Set W}
    {N : ∀ x : W, Subgroup (FundamentalGroup W x)} (h : IsFramedSurface N S) : S ⊆
        (boundary 4 W)ᶜ := by
  intro s hs
  obtain ⟨⟨g, D, P, -, -, -, hP, ⟨Φ⟩⟩, ⟨ν, hν, hν₀⟩, -⟩ := h
  have huniv : ((⋃ j, D j '' Metric.ball 0 1) ∪ (P : Set (Surface.standard g)))ᶜ = univ := by
    rw [Finset.card_eq_zero.1 hP, Finset.coe_empty, union_empty, iUnion_of_empty, compl_empty]
  obtain ⟨c, hc⟩ := AlgebraicTopology.exists_planeChart_of_homeomorph
    ((Homeomorph.Set.univ (Surface.standard g)).symm.trans
      ((Homeomorph.setCongr huniv.symm).trans Φ.symm))
    (Surface.StandardModel.exists_chart g) ⟨s, hs⟩
  have : Nonempty (S × EuclideanSpace ℝ (Fin 2)) := ⟨(⟨s, hs⟩, 0)⟩
  let L : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  refine notMem_boundary_of_mem_source ((hν.toOpenPartialHomeomorph ν).symm.trans
    ((c.prod (OpenPartialHomeomorph.refl _)).trans L.toHomeomorph.toOpenPartialHomeomorph)) ?_
  rw [show s = ν (⟨s, hs⟩, 0) from (hν₀ ⟨s, hs⟩).symm]
  simp [hν.toOpenPartialHomeomorph_left_inv, hc]

/-- The relation of meeting transversely in one point is symmetric. -/
theorem MeetOnceTransversely.symm {W : Type*} [TopologicalSpace W] {S T : Set W}
    (h : MeetOnceTransversely S T) : MeetOnceTransversely T S := by
  obtain ⟨p, hp, Φ, hps, hS, hT⟩ := h
  let P : EuclideanSpace ℝ (Fin 4) ≃ₜ EuclideanSpace ℝ (Fin 4) :=
    { toFun := fun y => !₂[y 2, y 3, y 0, y 1]
      invFun := fun y => !₂[y 2, y 3, y 0, y 1]
      left_inv := fun y => PiLp.ext fun i => by fin_cases i <;> rfl
      right_inv := fun y => PiLp.ext fun i => by fin_cases i <;> rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨p, by rw [inter_comm, hp], Φ.transHomeomorph P, hps, ?_, ?_⟩
  · show (P ∘ Φ) '' (Φ.source ∩ T) = P.symm ⁻¹' Φ.target ∩ _
    rw [image_comp, hT, Homeomorph.image_eq_preimage_symm, preimage_inter]
    rfl
  · show (P ∘ Φ) '' (Φ.source ∩ S) = P.symm ⁻¹' Φ.target ∩ _
    rw [image_comp, hS, Homeomorph.image_eq_preimage_symm, preimage_inter]
    rfl

end TopManifold
