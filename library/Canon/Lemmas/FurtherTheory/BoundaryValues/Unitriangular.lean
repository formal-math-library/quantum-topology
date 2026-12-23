/-
The Lie algebra of the group of upper unitriangular matrices.
-/
import Canon.Lemmas.FurtherTheory.BoundaryValues.Reduction
import Canon.Lemmas.Gauge.CheegerChernSimons.Basic
import Canon.Ptolemy.BoundaryUnipotent

/-!
# Boundary values in the strictly upper triangular matrices

The group `N` of upper unitriangular matrices is closed and its Lie algebra consists of the
strictly upper triangular matrices. So a connection has boundary values in the strictly upper
triangular matrices exactly when its holonomies along the paths in the boundary lie in `N`.

## Main statements

* `FurtherTheory.BoundaryValues.lieAlgebra_unitriangularMatrices`
* `FurtherTheory.BoundaryValues.hasBoundaryValuesIn_strictlyUpper_iff`
-/

open Set Matrix
open scoped Manifold ContDiff Matrix.Norms.L2Operator

namespace FurtherTheory.BoundaryValues

variable {n : ℕ}

/-- The group of upper unitriangular matrices, as a submonoid of the algebra of matrices. -/
def unitriangularMatrices (n : ℕ) : Submonoid (Matrix (Fin n) (Fin n) ℂ) :=
  (Ptolemy.unipotentSubgroup n).toSubmonoid.map SpecialLinearGroup.coeMonoidHom

/-- A matrix is upper unitriangular when it agrees with the unit matrix on and below the
diagonal. -/
theorem mem_unitriangularMatrices_iff (g : Matrix (Fin n) (Fin n) ℂ) :
    g ∈ unitriangularMatrices n ↔
      ∀ i j : Fin n, j ≤ i → g i j = (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩ i j hij
    rcases hij.lt_or_eq with h | rfl
    · exact (b.2 h).trans (one_apply_ne h.ne').symm
    · exact (congrFun hb j).trans (one_apply_eq j).symm
  · intro h
    have ht : g.BlockTriangular id := fun i j hij => (h i j (le_of_lt hij)).trans
      (one_apply_ne (ne_of_gt hij))
    have hd : ∀ i, g i i = 1 := fun i => (h i i le_rfl).trans (one_apply_eq i)
    exact ⟨⟨g, (det_of_isUpperTriangular ht).trans (Finset.prod_eq_one fun i _ => hd i)⟩,
      ⟨⟨⟨g, _⟩, fun i j hij => ht hij⟩, funext hd, rfl⟩, rfl⟩

/-- The group of upper unitriangular matrices is closed. -/
theorem isClosed_unitriangularMatrices :
    IsClosed (unitriangularMatrices n : Set (Matrix (Fin n) (Fin n) ℂ)) := by
  have h : (unitriangularMatrices n : Set (Matrix (Fin n) (Fin n) ℂ)) =
      ⋂ (i : Fin n) (j : Fin n) (_ : j ≤ i), {g | g i j = (1 : Matrix (Fin n) (Fin n) ℂ) i j} := by
    ext g
    simp [mem_unitriangularMatrices_iff]
  rw [h]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq ((LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)).continuous)
      continuous_const

/-- The Lie algebra of the group of upper unitriangular matrices consists of the strictly upper
triangular matrices. -/
theorem lieAlgebra_unitriangularMatrices :
    Gauge.lieAlgebra (unitriangularMatrices n) = strictlyUpperTriangular n := by
  ext X
  refine ⟨fun h i j hij => ?_, fun h t => ?_⟩
  · let L : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
      LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)
    have h1 := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0)
    have h2 : (L ∘ fun u : ℝ => NormedSpace.exp (u • X)) =
        fun _ => (1 : Matrix (Fin n) (Fin n) ℂ) i j :=
      funext fun u => (mem_unitriangularMatrices_iff _).1 (h u) i j hij
    rw [h2] at h1
    simpa [L] using h1.unique (hasDerivAt_const _ _)
  · refine (mem_unitriangularMatrices_iff _).2 fun i j hij => ?_
    have := Gauge.apply_eq_one_apply_of_strictUpper (c := fun _ => t • X)
      (h := fun s : ℝ => NormedSpace.exp (s • t • X)) (fun s _ a b hba => by
        simp [h a b hba]) (by simp) (fun s _ =>
        (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (t • X) s).hasDerivWithinAt)
      (right_mem_Icc.2 zero_le_one) hij
    simpa using this

/-- The boundary values of a connection are strictly upper triangular exactly when its holonomies
along the smooth paths in the boundary are upper unitriangular. -/
theorem hasBoundaryValuesIn_strictlyUpper_iff {m : ℕ} [NeZero m] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace m) M] [IsManifold (𝓡∂ m) ∞ M]
    {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)} (A : Gauge.Connection (𝓡∂ m) M G) :
    HasBoundaryValuesIn A (strictlyUpperTriangular n) ↔
      ∀ Γ : ℝ → M, (∀ t ∈ Icc (0 : ℝ) 1, Γ t ∈ (𝓡∂ m).boundary M) →
        ∀ g, A.HasHolonomyAlong Γ g →
          ∀ i j, j ≤ i → g i j = (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
  rw [← lieAlgebra_unitriangularMatrices,
    hasBoundaryValuesIn_lieAlgebra_iff isClosed_unitriangularMatrices]
  simp only [mem_unitriangularMatrices_iff]

end FurtherTheory.BoundaryValues
