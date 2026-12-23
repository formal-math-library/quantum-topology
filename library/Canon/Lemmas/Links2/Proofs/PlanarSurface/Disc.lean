/-
The disc with marked points of the proofs, and the official one.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Marked.Disc
import Canon.Other.Proofs.Lemmas.Skein.Bigon.Cut.Coordinates
import Canon.Lemmas.Links2.Proofs.PlanarSurface.Plane
import Canon.Published2.PlanarSurface

/-!
# The disc with marked points

The closed unit disc of the proofs (`Canon.SmoothDisc`) and the official one
(`TopologicalFour.ClosedDisc`) consist of the same points of the plane.  This identification is an
orientation-preserving diffeomorphism, so for every finite set of marked points the marked disc of
the proofs (`Canon.discSurface`) is isomorphic to the official one
(`Published2.PlanarSurface.markedDisc`).
-/

noncomputable section

open Set Filter Topology Module
open scoped Manifold ContDiff
open TopologicalFour (ClosedDisc)
open Surface.CircleDomain (planeEquiv)
open Canon (SmoothDisc)
open Canon.SmoothDisc (chartFun chartInv chartIndex)

namespace Published2.Links.PlanarSurface

/-- The differential of the inclusion of the disc, in the preferred chart. -/
theorem differential_val (z : SmoothDisc) :
    Canon.differential (𝓡∂ 2) (𝓡 2) SmoothDisc.val z =
      fderiv ℝ (chartInv (chartIndex z)) (chartFun (chartIndex z) z.val) := by
  have hz := Canon.SmoothDisc.mem_chartDomain_chartIndex z
  have hw := Canon.SmoothDisc.chartFun_mem hz
  have h₀ : 0 ≤ chartFun (chartIndex z) z.val 0 := Canon.SmoothDisc.chartFun_nonneg hz
  have hI : chartFun (chartIndex z) z.val ∈ range (𝓡∂ 2) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact h₀
  have hd : MDifferentiableAt (𝓡∂ 2) (𝓡 2) SmoothDisc.val z :=
    Canon.Skein.Bigon.contMDiff_discVal.contMDiffAt.mdifferentiableAt (by simp)
  have he : writtenInExtChartAt (𝓡∂ 2) (𝓡 2) z SmoothDisc.val
      =ᶠ[𝓝[range (𝓡∂ 2)] chartFun (chartIndex z) z.val] chartInv (chartIndex z) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((Canon.SmoothDisc.isOpen_chartImage _).mem_nhds hw), self_mem_nhdsWithin] with u hu hu₀
    rw [range_modelWithCornersEuclideanHalfSpace] at hu₀
    exact Canon.SmoothDisc.chart_symm_val hu hu₀
  rw [Canon.differential, hd.mfderiv, Canon.SmoothDisc.coe_extChartAt hz]
  exact (he.fderivWithin_eq_of_mem hI).trans
    ((Canon.SmoothDisc.hasUnitJacobian_chartInv hw).1.fderivWithin
      ((𝓡∂ 2).uniqueDiffOn.uniqueDiffWithinAt hI))

/-- The inclusion of the disc in the plane preserves orientation. -/
theorem preserves_val : (Manifold.Orientation.ofOther SmoothDisc.orientation).Preserves
    (Manifold.Orientation.euclidean 2) SmoothDisc.val := by
  rw [← Manifold.Orientation.preserves_toOther_iff, Manifold.Orientation.toOther_euclidean]
  intro z
  show Canon.PreservesOrientation
    (Canon.differential (𝓡∂ 2) (𝓡 2) SmoothDisc.val z).toLinearMap (Canon.euclideanOrientation 2)
    (Canon.euclideanOrientation 2)
  rw [Canon.preservesOrientation_self_iff_det_pos, differential_val]
  exact (Canon.SmoothDisc.hasUnitJacobian_chartInv (Canon.SmoothDisc.chartFun_mem
    (Canon.SmoothDisc.mem_chartDomain_chartIndex z))).2.symm ▸ one_pos

/-- A map from a manifold into the disc is smooth when it is smooth as a map into the plane. -/
theorem contMDiff_of_val {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
    {f : X → SmoothDisc} (hf : ContMDiff J (𝓡 2) ∞ (SmoothDisc.val ∘ f)) :
    ContMDiff J (𝓡∂ 2) ∞ f := by
  intro x
  have hc : ContinuousAt f x := Canon.SmoothDisc.continuousAt_of_plane hf.continuous.continuousAt
  refine contMDiffAt_iff_target.2 ⟨hc, ?_⟩
  exact ((Canon.SmoothDisc.contDiffAt_chartFun
    (Canon.SmoothDisc.mem_chartDomain_chartIndex (f x))).contMDiffAt.comp x (hf x))
    |>.congr_of_eventuallyEq (Canon.SmoothDisc.eventually_extChartAt_comp hc)

theorem norm_planeEquiv_symm_le (z : SmoothDisc) : ‖planeEquiv.symm z.val‖ ≤ 1 :=
  (Complex.orthonormalBasisOneI.repr.symm.norm_map z.val).trans_le z.norm_val_le

/-- The disc of the proofs and the official one, with the same points of the plane. -/
def discDiffeomorph : SmoothDisc ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ ClosedDisc where
  toFun z := ClosedDisc.mk (planeEquiv.symm z.val) (norm_planeEquiv_symm_le z)
  invFun x := ⟨planeEquiv x.val, by simpa [planeEquiv] using x.norm_val_le⟩
  left_inv z := Canon.SmoothDisc.val_injective (planeEquiv.apply_symm_apply _)
  right_inv x := by
    ext1
    exact planeEquiv.symm_apply_apply _
  contMDiff_toFun := ClosedDisc.contMDiff_mk
    (planeEquiv.symm.contDiff.contMDiff.comp Canon.Skein.Bigon.contMDiff_discVal)
    norm_planeEquiv_symm_le
  contMDiff_invFun := contMDiff_of_val
    (planeEquiv.contDiff.contMDiff.comp ClosedDisc.contMDiff_val)

/-- The identification of the two discs preserves orientation. -/
theorem preserves_discDiffeomorph : (Manifold.Orientation.ofOther SmoothDisc.orientation).Preserves
    ClosedDisc.orientation discDiffeomorph := by
  refine preserves_of_plane (P := TopologicalFour.unitCircleDomain)
    (discDiffeomorph.contMDiff.of_le (by simp)) ?_
  convert preserves_val with z
  exact planeEquiv.apply_symm_apply _

/-- **The marked disc of the proofs is the official one.**  For every finite set `P` of marked
points the identification of the two discs preserves orientation and carries the marked points of
one onto those of the other. -/
theorem discSurface_iso_markedDisc (P : Finset SmoothDisc) :
    (Manifold.Orientation.ofOther (Canon.discSurface P).orientation).Preserves
      (Published2.PlanarSurface.markedDisc
        (P.map discDiffeomorph.toEquiv.toEmbedding)).orientation discDiffeomorph ∧
    (Canon.discSurface P).marked.map discDiffeomorph.toEquiv.toEmbedding =
      (Published2.PlanarSurface.markedDisc (P.map discDiffeomorph.toEquiv.toEmbedding)).marked :=
  ⟨preserves_discDiffeomorph, rfl⟩

end Published2.Links.PlanarSurface
