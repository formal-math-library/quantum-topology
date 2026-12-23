/-
An open cell of a surface is a smooth plane.
-/
import Canon.Lemmas.Port.Manifold.Surface.SmoothDiscParam
import Canon.Lemmas.Skein.StripGraph.Cells
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Open cells are planes

The image of the open disc under a map of the closed disc into a surface, continuous and injective,
is the domain of smooth coordinates with values in all of `ℂ`.

## Main results

* `FurtherTheory.ColouredRelUnique.exists_cellChart`.
-/

open Set Metric Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.ColouredRelUnique

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F]

/-- **An open cell is a plane.** -/
theorem exists_cellChart {φ : ℂ → F} (hφ : ContinuousOn φ (closedBall 0 1))
    (hinj : InjOn φ (closedBall 0 1)) :
    ∃ ψ : OpenPartialHomeomorph F ℂ, ψ.source = φ '' ball 0 1 ∧ ψ.target = univ ∧
      ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ ψ ψ.source ∧ ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ ψ.symm univ := by
  obtain ⟨G, hGc, -, hGi, hGim, hGd⟩ := Port.exists_smooth_disc (I := 𝓡 2) hφ
    (hinj.mono ball_subset_closedBall) fun z _ => BoundarylessManifold.isInteriorPoint
  have hopen : IsOpenMap ((ball (0 : ℂ) 1).domRestrict G) := by
    intro W hW
    rw [Set.domRestrict_eq, image_comp]
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    have hzb : z ∈ ball (0 : ℂ) 1 := by
      obtain ⟨w, -, rfl⟩ := hz
      exact w.2
    obtain ⟨Φ, hzΦ, heq⟩ := hGd z hzb
    have hW' : IsOpen (Subtype.val '' W : Set ℂ) := isOpen_ball.isOpenMap_subtype_val W hW
    refine Filter.mem_of_superset
      ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
        (hW'.inter Φ.open_source) inter_subset_right).mem_nhds ⟨z, ⟨hz, hzΦ⟩, (heq hzΦ).symm⟩) ?_
    rintro _ ⟨y, ⟨hy, hyΦ⟩, rfl⟩
    exact ⟨y, hy, heq hyΦ⟩
  let g : OpenPartialHomeomorph ℂ F :=
    OpenPartialHomeomorph.ofContinuousOpenRestrict (hGi.toPartialEquiv G (ball 0 1))
      (hGc.mono ball_subset_closedBall) hopen isOpen_ball
  have hgapp : ∀ z, g z = G z := fun _ => rfl
  have hgsrc : g.source = ball 0 1 := rfl
  have hgt : g.target = G '' ball 0 1 := rfl
  have hgs : ∀ x ∈ g.target, ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ g.symm x := by
    intro x hx
    have hz : g.symm x ∈ ball (0 : ℂ) 1 := hgsrc ▸ g.map_target hx
    obtain ⟨Φ, hzΦ, heq⟩ := hGd _ hz
    have hxΦ : Φ (g.symm x) = x := (heq hzΦ).symm.trans ((hgapp _).symm.trans (g.right_inv hx))
    have hxt : x ∈ Φ.target := hxΦ ▸ Φ.map_source hzΦ
    refine (Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds hxt)).congr_of_eventuallyEq ?_
    have hΦx : Φ.symm x = g.symm x := by
      conv_lhs => rw [← hxΦ]
      exact Φ.toPartialEquiv.left_inv hzΦ
    filter_upwards [Φ.open_target.mem_nhds hxt, g.open_target.mem_nhds hx,
      (Φ.toOpenPartialHomeomorph.continuousAt_symm hxt).preimage_mem_nhds
        (isOpen_ball.mem_nhds (hΦx.symm ▸ hz : Φ.symm x ∈ ball (0 : ℂ) 1))] with y hy hyt hyb
    apply hGi (hgsrc ▸ g.map_target hyt) hyb
    exact ((hgapp _).symm.trans (g.right_inv hyt)).trans
      ((heq (Φ.toPartialEquiv.map_target hy)).trans (Φ.toPartialEquiv.right_inv hy)).symm
  let u := OpenPartialHomeomorph.univUnitBall (E := ℂ)
  have hu : u.source = univ := OpenPartialHomeomorph.univUnitBall_source
  have hut : u.target = ball 0 1 := OpenPartialHomeomorph.univUnitBall_target
  let ψ : OpenPartialHomeomorph F ℂ := g.symm.trans u.symm
  have hψs : ψ.source = g.target := by
    ext x
    simp only [ψ, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, hut,
      mem_inter_iff, mem_preimage, and_iff_left_iff_imp]
    exact fun h => hgsrc ▸ g.map_target h
  refine ⟨ψ, hψs.trans (hgt.trans hGim), ?_, ?_, ?_⟩
  · ext x
    simp only [ψ, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target, hu,
      OpenPartialHomeomorph.symm_symm, mem_inter_iff, mem_preimage, mem_univ, true_and, iff_true]
    exact hgsrc ▸ hut ▸ u.map_source (hu ▸ mem_univ x)
  · rw [hψs]
    intro x hx
    exact (((OpenPartialHomeomorph.contDiffOn_univUnitBall_symm (E := ℂ)).contMDiffOn.contMDiffAt
      (isOpen_ball.mem_nhds (hgsrc ▸ g.map_target hx))).comp x (hgs x hx)).contMDiffWithinAt
  · intro z _
    exact ((hGd _ (hut ▸ u.map_source (hu ▸ mem_univ z))).contMDiffAt.comp z
      (OpenPartialHomeomorph.contDiff_univUnitBall (E := ℂ)).contMDiff.contMDiffAt).contMDiffWithinAt

end FurtherTheory.ColouredRelUnique
