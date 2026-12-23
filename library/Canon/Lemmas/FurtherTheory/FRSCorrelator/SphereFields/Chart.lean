/-
The folded slab in the shell over the round sphere.
-/
import Canon.Lemmas.CGP.CylinderChartOrientation
import Canon.Lemmas.DefectTQFT.FRS.PositiveFrames
import Canon.Lemmas.FurtherTheory.FRSCorrelator.SphereFields.Fold
import Canon.Lemmas.FurtherTheory.FRSCorrelator.SpherePair.PlaneDrawing
import Canon.Lemmas.FurtherTheory.FRSCorrelator.SphereShell
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# The folded slab in the shell

The slab over the plane lies in the shell over the round sphere, and the fold takes a part of it
into the cube.  So a part of the cube is drawn in the shell.

## Main definitions

* `FurtherTheory.FRSCorrelator.SphereFields.shellPt`: the slab in the shell.
* `FurtherTheory.FRSCorrelator.SphereFields.shellChart`: the folded slab in the shell.
-/

open Set RibbonGraphB BordismB CGP.UnitBall
open DefectTQFT DefectTQFT.FRS DefectTQFT.RoundSphere DefectTQFT.RoundSheets
open DefectTQFT.FRS.SphereSketch hiding level
open CGP (planeEuclid cylinderPoint)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.FRSCorrelator.SphereFields

/-- The plane over the round sphere. -/
def spherePt (x : EuclideanSpace ℝ (Fin 2)) : S2 :=
  toSheet.symm (worldPt (planeEuclid.symm x))

theorem contMDiff_spherePt : ContMDiff (𝓡 2) (𝓡 2) ∞ spherePt :=
  toSheet.symm.contMDiff.comp (contMDiff_worldPt.comp planeEuclid.symm.contDiff.contMDiff)

theorem mfderiv_worldPt_planeEuclid (x : EuclideanSpace ℝ (Fin 2)) (v : ℝ × ℝ) :
    (mfderiv (𝓡 2) (𝓡∂ 2) (fun x => worldPt (planeEuclid.symm x)) x (planeEuclid v) :
      EuclideanSpace ℝ (Fin 2)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) worldPt (planeEuclid.symm x) v := by
  refine (mfderiv_comp_apply x (contMDiff_worldPt.mdifferentiableAt (by simp))
    planeEuclid.symm.differentiableAt.mdifferentiableAt (planeEuclid v)).trans ?_
  rw [mfderiv_eq_fderiv, planeEuclid.symm.fderiv]
  exact congrArg _ (planeEuclid.symm_apply_apply v)

theorem preserves_spherePt :
    (Manifold.Orientation.euclidean 2).Preserves (ClosedOrientedManifold.sphere 2).orientation
      spherePt := by
  intro x
  have hb : ∀ i, ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)) i =
        ![planeEuclid (1, 0), planeEuclid (0, 1)] (Fin.cast finrank_euclideanSpace_fin i) := by
    intro i
    rw [Module.Basis.reindex_apply, finCongr_symm, finCongr_apply]
    generalize Fin.cast _ i = j
    ext m
    fin_cases j <;> fin_cases m <;> simp
  have h1 : (Manifold.Orientation.euclidean 2).PreservesAt sheetOrientation
      (fun x => worldPt (planeEuclid.symm x)) x := by
    refine (preservesAt_of_pair _ (Module.Basis.orientation_reindex _ _) hb).1 ?_
    have h := isPositivePair_worldPt (planeEuclid.symm x)
    rw [← mfderiv_worldPt_planeEuclid, ← mfderiv_worldPt_planeEuclid] at h
    exact h
  exact Manifold.Orientation.PreservesAt.of_comp_left (g := toSheet) (preserves_toSheet _) h1
    (toSheet.mdifferentiable (by simp) _) (contMDiff_spherePt.mdifferentiableAt (by simp))

/-- The slab over the plane in the shell. -/
def shellPt (p : ℝ × ℝ × ℝ) : shell.carrier :=
  cylinderPoint (ClosedOrientedManifold.sphere 2) ((1 + p.1) / 2) (toSheet.symm (worldPt p.2))

theorem height_mem {p : ℝ × ℝ × ℝ} (hp : p ∈ slab) : (1 + p.1) / 2 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 (show |-p.1| < 1 from hp.1)
  constructor <;> linarith

/-- The slab in the shell lies over the plane. -/
theorem readShell_shellPt {p : ℝ × ℝ × ℝ} (hp : p ∈ slab) : readShell (shellPt p) = lay p := by
  have h : shellCoord (shellPt p) =
      (projIcc (0 : ℝ) 1 zero_le_one ((1 + p.1) / 2), toSheet.symm (worldPt p.2)) :=
    CGP.cylinderDiffeomorph_cylinderPoint _ _ _
  rw [readShell, h, projIcc_of_mem _ (Ioo_subset_Icc_self (height_mem hp))]
  refine Prod.ext (toSheet.apply_symm_apply _) ?_
  show 2 * ((1 + p.1) / 2) - 1 = p.1
  ring

theorem contMDiffAt_shellPt {p : ℝ × ℝ × ℝ} (hp : p ∈ slab) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ shellPt p := by
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (fun p : ℝ × ℝ × ℝ => ((1 + p.1) / 2, toSheet.symm (worldPt p.2))) p :=
    ((contDiff_const.add contDiff_fst).div_const 2).contMDiff.contMDiffAt.prodMk
      (toSheet.symm.contMDiff.comp (contMDiff_worldPt.comp contDiff_snd.contMDiff)).contMDiffAt
  exact ((CGP.contMDiffOn_cylinderPoint (ClosedOrientedManifold.sphere 2)).contMDiffAt
    ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨height_mem hp, mem_univ _⟩)).comp p h1

/-- The folded slab in the shell. -/
def shellChart : ℝ × ℝ × ℝ → shell.carrier :=
  shellPt ∘ unfold

theorem shellChart_fold {p : ℝ × ℝ × ℝ} (hp : p ∈ slab) : shellChart (fold p) = shellPt p :=
  congrArg shellPt (unfold_fold hp)

theorem contMDiffAt_shellChart {p : ℝ × ℝ × ℝ} (hp : p ∈ slab) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ shellChart (fold p) := by
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ shellPt (unfold (fold p)) := by
    rw [unfold_fold hp]
    exact contMDiffAt_shellPt hp
  exact h1.comp _ (contDiffAt_unfold hp).contMDiffAt

theorem contMDiffOn_shellChart :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ shellChart tubeNhd := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := exists_fold_of_mem_tubeNhd hq
  exact (contMDiffAt_shellChart hp).contMDiffWithinAt

theorem injOn_shellChart : InjOn shellChart tubeNhd := by
  intro q hq q' hq' h
  obtain ⟨p, hp, rfl⟩ := exists_fold_of_mem_tubeNhd hq
  obtain ⟨p', hp', rfl⟩ := exists_fold_of_mem_tubeNhd hq'
  rw [shellChart_fold hp, shellChart_fold hp'] at h
  have h1 := congrArg readShell h
  rw [readShell_shellPt hp, readShell_shellPt hp'] at h1
  rw [lay_injective h1]

/-- The coordinates of the slab with the height last, and scaled to the unit interval. -/
def slabCoord (w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (2 * w.2.2 - 1, w.1, w.2.1)

theorem hasFDerivAt_slabCoord (w : ℝ × ℝ × ℝ) : HasFDerivAt slabCoord
    (((2 : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) w :=
  ((hasFDerivAt_snd.snd.const_mul 2).sub_const 1).prodMk
    (hasFDerivAt_fst.prodMk hasFDerivAt_snd.fst)

/-- The folded slab keeps the orientation. -/
theorem preservesAt_shellChart {q : ℝ × ℝ × ℝ} (hq : q ∈ tubeNhd) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      shell.orientation shellChart q := by
  obtain ⟨p, hp, rfl⟩ := exists_fold_of_mem_tubeNhd hq
  obtain ⟨w, rfl⟩ : ∃ w, slabCoord w = p :=
    ⟨(p.2.1, p.2.2, (1 + p.1) / 2), Prod.ext (by simp only [slabCoord]; ring) rfl⟩
  have hd : HasFDerivAt (fold ∘ slabCoord) _ w :=
    (contDiff_fold.differentiable (by simp) _).hasFDerivAt.comp w (hasFDerivAt_slabCoord w)
  have h1 : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) (fold ∘ slabCoord) w := by
    refine preservesAt_space_of_det3_pos ?_
    have h : 0 < det3 (fderiv ℝ fold (slabCoord w) (0, 1, 0))
        (fderiv ℝ fold (slabCoord w) (0, 0, 1)) (fderiv ℝ fold (slabCoord w) (2, 0, 0)) := by
      rw [det3_map]
      exact mul_pos (det3_fderiv_fold_pos ((level_lt_of_mem_slab hp).trans (by norm_num)))
        (by simp [det3])
    rw [hd.fderiv]
    simpa using h
  have hz : w.2.2 ∈ Ioo (0 : ℝ) 1 := by
    have := height_mem hp
    simpa [slabCoord] using this
  have h2 := CGP.preservesAt_cylinderPoint_comp (ClosedOrientedManifold.sphere 2)
    contMDiff_spherePt preserves_spherePt one_pos 0 hz
  have h3 : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      shell.orientation (shellChart ∘ (fold ∘ slabCoord)) w := by
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [(hasFDerivAt_slabCoord w).continuousAt.preimage_mem_nhds
      (isOpen_slab.mem_nhds hp)] with x hx
    rw [Function.comp_apply, Function.comp_apply, shellChart_fold hx, shellPt, spherePt,
      planeEuclid.symm_apply_apply, one_smul, sub_zero]
    congr 1
    simp only [slabCoord]
    ring
  exact Manifold.Orientation.PreservesAt.of_comp_right (j := fold ∘ slabCoord) h1 h3
    ((contMDiffAt_shellChart hp).mdifferentiableAt (by simp)) hd.differentiableAt.mdifferentiableAt

end FurtherTheory.FRSCorrelator.SphereFields

end
