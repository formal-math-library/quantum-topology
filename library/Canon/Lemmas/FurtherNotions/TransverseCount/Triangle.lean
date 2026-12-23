/-
The unit square of the plane as a chain that represents the orientation.
-/
import Canon.Lemmas.Manifold.LocalSignBox

/-!
# The unit square

The triangle with the vertices `(0, 0)`, `(1, 0)` and `(1, 1)` represents the standard orientation
of the plane at its barycentre, and so does the unit square, cut into two triangles along its
diagonal.

## Main definitions and results

* `TransverseCount.lowerTriangle`, `TransverseCount.squareChain`: the triangle and the square.
* `TransverseCount.isLocalCycleAt_lowerTriangle`, `TransverseCount.isLocalCycleAt_squareChain`.
-/

open AlgebraicTopology Module Set
open Manifold.FlatTorus (cubeVertex cubeCentre)
open SingularSimplex (affineSimplex)
open scoped Manifold

noncomputable section

namespace TransverseCount

/-- The triangle with the vertices `(0, 0)`, `(1, 0)`, `(1, 1)`. -/
def lowerTriangle : singularChain (EuclideanSpace ℝ (Fin 2)) 2 :=
  Finsupp.single (affineSimplex (ContinuousMap.id _) ![!₂[0, 0], !₂[1, 0], !₂[1, 1]]) 1

/-- The unit square, cut along its diagonal. -/
def squareChain : singularChain (EuclideanSpace ℝ (Fin 2)) 2 :=
  lowerTriangle -
    Finsupp.single (affineSimplex (ContinuousMap.id _) ![!₂[0, 0], !₂[0, 1], !₂[1, 1]]) 1

/-- The lower triangle represents the orientation at its barycentre. -/
theorem isLocalCycleAt_lowerTriangle :
    Manifold.IsLocalCycleAt (Manifold.Orientation.euclidean 2) lowerTriangle (cubeCentre 2) := by
  obtain ⟨B, hB, hBo⟩ := Manifold.FlatTorus.exists_basis_cubeVertex (d := 2) one_pos
  have hv : ![!₂[0, 0], !₂[1, 0], !₂[1, 1]] = cubeVertex (1 : Equiv.Perm (Fin 2)) := by
    funext k
    ext j
    fin_cases k <;> fin_cases j <;>
      simp [Manifold.FlatTorus.cubeVertex_apply, ← Equiv.Perm.inv_def]
  rw [lowerTriangle, hv]
  exact Manifold.isLocalCycleAt_single_affineSimplexOn_of_eq (g := ContinuousMap.id _)
    (D := Set.univ) finrank_euclideanSpace_fin continuousOn_id Filter.univ_mem rfl
    BoundarylessManifold.isInteriorPoint (fun q _ hq => hq) (ContinuousLinearEquiv.refl ℝ _)
    (hasFDerivAt_id _) (cubeVertex 1) (fun _ => Set.mem_univ _) stdSimplex.barycenter
    (fun k => lt_of_lt_of_eq (by positivity) (stdSimplex.barycenter_apply k).symm)
    Manifold.FlatTorus.affine_cubeVertex_one_barycenter B
    (fun i k hk => (hB i k hk).trans (one_smul _ _)) 1 (Or.inl ⟨hBo, rfl⟩)

/-- The unit square represents the orientation at the barycentre of the lower triangle. -/
theorem isLocalCycleAt_squareChain :
    Manifold.IsLocalCycleAt (Manifold.Orientation.euclidean 2) squareChain (cubeCentre 2) := by
  refine isLocalCycleAt_lowerTriangle.of_homologousRel ⟨0, -Finsupp.single (affineSimplex
    (ContinuousMap.id _) ![!₂[0, 0], !₂[0, 1], !₂[1, 1]]) 1, Submodule.neg_mem _ ?_, ?_⟩
  · refine single_mem_singularChainsIn_of_forall_mem _ (fun t (ht : _ = cubeCentre 2) => ?_) _
    rw [affineSimplex, SingularSimplex.toMap_ofMap] at ht
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) ht
    have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 1) ht
    simp [SingularSimplex.affine_apply, Fin.sum_univ_three,
      Manifold.FlatTorus.cubeCentre_apply] at h0 h1
    have h2 : 0 ≤ t 1 := t.2.1 1
    linarith
  · rw [map_zero, squareChain]
    abel

/-- The unit square is the cube of dimension two. -/
theorem squareChain_eq_boxChain : squareChain = boxChain (ContinuousMap.id _) := by
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have h1 : ![!₂[0, 0], !₂[1, 0], !₂[1, 1]] = cubeVertex (1 : Equiv.Perm (Fin 2)) := by
    funext k
    ext j
    fin_cases k <;> fin_cases j <;>
      simp [Manifold.FlatTorus.cubeVertex_apply, ← Equiv.Perm.inv_def]
  have h2 : ![!₂[0, 0], !₂[0, 1], !₂[1, 1]] = cubeVertex (Equiv.swap (0 : Fin 2) 1) := by
    funext k
    ext j
    fin_cases k <;> fin_cases j <;> simp [Manifold.FlatTorus.cubeVertex_apply]
  rw [boxChain, huniv, Finset.sum_pair hne, Equiv.Perm.sign_one,
    Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1), squareChain, lowerTriangle, h1, h2]
  simp [affineChain, sub_eq_add_neg]

/-- The boundary of the unit square lies on its sides. -/
theorem singularChainBoundary_squareChain_mem : singularChainBoundary _ 2 squareChain ∈
    singularChainsIn _ {w : EuclideanSpace ℝ (Fin 2) | ∃ j, w j = 0 ∨ w j = 1} 1 := by
  rw [squareChain_eq_boxChain, singularChainBoundary_boxChain (m := 1)]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun π _ => Submodule.smul_mem _ _ ?_)
    (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun π _ => Submodule.smul_mem _ _ ?_))
  · exact affineChain_mem_singularChainsIn _ _ fun s =>
      ⟨π 0, Or.inr (affine_cubeVertex_comp_succAbove_zero_apply π s)⟩
  · exact affineChain_mem_singularChainsIn _ _ fun s =>
      ⟨π (Fin.last 1), Or.inl (affine_cubeVertex_comp_succAbove_last_apply π s)⟩

end TransverseCount
