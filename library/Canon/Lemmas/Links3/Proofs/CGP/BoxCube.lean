/-
Every box of a modification is a cube, moved by the model map.
-/
import Canon.Bridge.Proofs.CGP.State.ValueModification.Chart
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Other.Proofs.Lemmas.Manifold.InjectiveLocalDiffeomorph

/-!
# The cube of a box

The drawings of a modification in a box of space and in the unit cube correspond under the model
map.  It is an oriented local diffeomorphism, so an embedding of space, restricted to the box, is an
embedding of a neighbourhood of the cube after the model map.

## Main results

* `Published3.Links.exists_boxChart_eq`: the embedding of a neighbourhood of the cube.
-/

open Set Filter CGP.ModelBox
open scoped Manifold ContDiff Topology
open RibbonSkein.OtherBridge (SpaceChart)
open RibbonGraphB (det3 spaceOrientation)

noncomputable section

namespace Published3.Links

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {ε : ℝ}

/-- The model map preserves orientation. -/
theorem preservesAt_modelMap (hε : 0 < ε) (x : E3) :
    (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) (map ε) x := by
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3)
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) RibbonGraphB.finrank_space
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (Module.Basis.ofEquivFun RibbonGraphB.spaceCoord)
    (Module.Basis.orientation_reindex _ _).symm rfl ?_
  have hfun : (fun i => mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (map ε) x
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i)) =
      fun i => fderiv ℝ (map ε) x (EuclideanSpace.single i 1) := by
    funext i
    rw [mfderiv_eq_fderiv, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    rfl
  refine lt_of_lt_of_eq ?_ ((congrArg
    (Module.Basis.ofEquivFun RibbonGraphB.spaceCoord).det hfun).trans
      (RibbonGraphB.det_spaceBasis _)).symm
  obtain ⟨A, B, D, S, hA, hB, hD, hd⟩ := exists_fderiv_map hε x
  simp [hd, det3]
  positivity

/-- The model map is a local diffeomorphism. -/
theorem isLocalDiffeomorph_modelMap (hε : 0 < ε) :
    IsLocalDiffeomorph (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (map ε) := fun x => by
  have hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (map ε) := (contDiff_map ε).contMDiff
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hc y) ?_
  obtain ⟨A, hA, -⟩ := preservesAt_modelMap hε x
  rw [← show (A : _ → _) = mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (map ε) x from funext hA]
  exact A.bijective

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {φ : E3 → M}

/-- **Every oriented embedding of space is the map of the box over a cube.** -/
theorem exists_boxChart_eq (hd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ) (hi : Function.Injective φ)
    (ho : (Manifold.Orientation.euclidean 3).Preserves o φ) (hε : 0 < ε) :
    ∃ (ψ : SpaceChart o) (hmem : ∀ p, map ε p ∈ ψ.nhd),
      Icc (0 : ℝ × ℝ × ℝ) 1 ⊆ ψ.nhd ∧ spaceMap (boxChart ψ hε hmem) = φ := by
  have hl := isLocalDiffeomorph_modelMap hε
  let inv : ℝ × ℝ × ℝ → E3 := Function.invFun (map ε)
  have hchart : ∀ x, (φ ∘ inv) (map ε x) = φ x := fun x =>
    congrArg φ (Function.leftInverse_invFun (injective_map hε) x)
  have hc : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ (φ ∘ inv) (range (map ε)) :=
    hd.contMDiff.comp_contMDiffOn
      (hl.toPartialDiffeomorphOfInjective (injective_map hε)).contMDiffOn_invFun
  refine ⟨⟨range (map ε), φ ∘ inv, hl.isOpen_range, hc, ?_, ?_⟩, mem_range_self, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
    rw [hchart, hchart] at h
    rw [hi h]
  · rintro _ ⟨x, rfl⟩
    refine Manifold.Orientation.PreservesAt.of_comp_right (preservesAt_modelMap hε x) ?_
      ((hc.contMDiffAt (hl.isOpen_range.mem_nhds ⟨x, rfl⟩)).mdifferentiableAt (by simp))
      ((hl.contMDiff x).mdifferentiableAt (by simp))
    rw [show (φ ∘ inv) ∘ map ε = φ from funext hchart]
    exact ho x
  · rintro p ⟨⟨hx, hy, hz⟩, hx', hy', hz'⟩
    have hp : p ∈ Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩, ⟨hz, hz'⟩⟩
    rw [← image_modificationBox hε] at hp
    exact image_subset_range _ _ hp
  · exact funext fun x => (spaceMap_boxChart _ hε _ x).trans (hchart x)

end Published3.Links

end
