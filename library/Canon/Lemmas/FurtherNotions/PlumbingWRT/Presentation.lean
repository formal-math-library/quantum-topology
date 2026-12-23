/-
The plumbed manifold of a tree: it exists, and its first homology is the cokernel of the linking
matrix.
-/
import Canon.Bordism.Basic
import Canon.GukovManolescu.PlumbedKnot
import Canon.Lemmas.FurtherTheory.PlumbedComplement.Presentation
import Canon.Lemmas.GukovManolescu.AttachChain
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.Manifold3.RationalSurgeryHomology
import Canon.Lemmas.Manifold3.SurgeryMap

/-!
# The plumbed manifold of a tree

Every plumbing tree has a surgery presentation, and the first homology of the surgered manifold is
the cokernel of the linking matrix of the tree.

## Main results

* `FurtherNotions.PlumbingWRT.exists_isPlumbingPresentation`: the plumbed manifold exists.
* `FurtherNotions.PlumbingWRT.nonempty_homology_linearEquiv`: its first homology.
* `FurtherNotions.PlumbingWRT.isRationalHomologySphere`: for an invertible linking matrix it is a
  rational homology sphere.
-/

open AlgebraicTopology Metric
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.PlumbingWRT

variable {s : ℕ} {Γ : Plumbing.Graph s}

/-- **The plumbed manifold of a tree.**  Every plumbing tree presents a closed oriented
3-manifold. -/
theorem exists_isPlumbingPresentation (hΓ : Γ.graph.IsTree) :
    ∃ (Y : BordismB.ClosedOrientedManifold 3)
      (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) s) (T : Knot.Tube L)
      (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Y.carrier),
      Γ.IsPlumbingPresentation T Y.orientation φ := by
  classical
  obtain ⟨L, hL, hlk⟩ := FurtherTheory.exists_isChainedLink hΓ
  obtain ⟨T, hT, hf⟩ :=
    Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq L Γ.weight
  obtain ⟨Y, hY⟩ := Manifold3.exists_closed_isOrientedDehnSurgery
    { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
      orientation := Manifold.sphereOrientation 3 }
    T hT (p := fun _ => 0) (q := fun _ => 1) fun _ => isCoprime_one_right
  obtain ⟨φ, hφ⟩ := (Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).1 hY
  refine ⟨Y, L, T, φ, ⟨hL, hf⟩, ?_, hφ⟩
  ext i j
  rw [Knot.Link.linkingMatrix, Plumbing.Graph.linkingMatrix, Matrix.of_apply, Matrix.of_apply]
  by_cases hij : i = j
  · rw [if_pos hij, if_pos hij]
  · rw [if_neg hij, if_neg hij, hlk i j hij]

variable {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) s} {T : Knot.Tube L}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- The relations of the surgery of a plumbing presentation are the rows of the linking matrix of
the graph. -/
theorem surgeryRelationMatrix_eq (h : Γ.IsPlumbingPresentation T o φ) :
    Manifold3.surgeryRelationMatrix T 0 1 = Γ.linkingMatrix := by
  rw [Manifold3.surgeryRelationMatrix, show (fun i => (T.corePair i).sphereLinkingNumber 0 1) =
    Γ.weight from funext h.1.2, h.2.1]
  simp

/-- **The first homology of a plumbed manifold** is the cokernel of the linking matrix. -/
theorem nonempty_homology_linearEquiv (h : Γ.IsPlumbingPresentation T o φ) :
    Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of M) ≃ₗ[ℤ] (Fin s → ℤ) ⧸ LinearMap.range Γ.linkingMatrix.mulVecLin) := by
  have hs := (Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).2 ⟨φ, h.2.2⟩
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : PathConnectedSpace M := hs.pathConnectedSpace
  obtain ⟨x⟩ : Nonempty M := PathConnectedSpace.nonempty
  obtain ⟨E⟩ := hs.nonempty_abelianization_addEquiv_quotient x
  rw [surgeryRelationMatrix_eq h] at E
  have hr : Submodule.span ℤ (Set.range Γ.linkingMatrix) =
      LinearMap.range Γ.linkingMatrix.mulVecLin := by
    rw [Matrix.range_mulVecLin]
    congr 2
    funext i j
    exact (Γ.linkingMatrix_isSymm.apply i j).symm
  rw [hr] at E
  exact ⟨((Hurewicz.hurewiczAddEquiv (LinearEquiv.refl ℤ ℤ) x).symm.trans E).toIntLinearEquiv⟩

/-- The plumbed manifold of a tree with invertible linking matrix is a rational homology sphere. -/
theorem isRationalHomologySphere [CompactSpace M] (h : Γ.IsPlumbingPresentation T o φ)
    (hdet : Γ.linkingMatrix.det ≠ 0) : Manifold3.IsRationalHomologySphere (𝓡 3) M := by
  have hs := (Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).2 ⟨φ, h.2.2⟩
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : PathConnectedSpace M := hs.pathConnectedSpace
  refine ⟨by simp, hs.1, inferInstance, inferInstance, inferInstance, ?_⟩
  refine Nat.finite_of_card_ne_zero ?_
  have h1 := hs.firstHomologyOrder_eq_natAbs_det
  rw [surgeryRelationMatrix_eq h] at h1
  rw [Manifold3.firstHomologyOrder] at h1
  rw [h1]
  exact Int.natAbs_ne_zero.2 hdet

end FurtherNotions.PlumbingWRT
