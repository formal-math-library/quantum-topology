import Canon.Published.VonNeumann.Amplification
import Canon.Published.VonNeumann.MatrixUnits
import Canon.Subfactor.Witnesses.MatrixAmplification

/-!
# Matrix units and matrices over a von Neumann algebra

Let `v i : H → K` be finitely many isometries whose ranges are orthogonal and span `K`.  They
identify `K` with the Hilbert sum `ℓ²(ι, H)` of copies of `H`, and an operator `T` on `K` with the
matrix of the operators `(v i)† T (v j)` on `H`.  The operators on `K` whose matrices have entries
in a von Neumann algebra `M` on `H` then become the matrix algebra over `M` on `ℓ²(ι, H)`.

## Main definitions

* `Published.Links.MatrixAmplification.toSum`: the unitary from `K` to `ℓ²(ι, H)`.

## Main results

* `Published.Links.MatrixAmplification.isMatrixUnits_iff`: two descriptions of a system of matrix
  units agree for a finite index set.
* `Published.Links.MatrixAmplification.map_matrices`: the unitary from `K` to `ℓ²(ι, H)` carries the
  operators with entries in `M` onto the matrix algebra over `M`.
-/

open MatrixAmplification (IsIsometryFamily matrices)
open scoped InnerProductSpace

noncomputable section

namespace Published.Links.MatrixAmplification

variable {ι H K : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- **The predicates `MatrixAmplification.IsMatrixUnits` and `Published.VonNeumann.IsMatrixUnits`
agree** for every family of operators with a finite index set.  The second predicate also covers
infinite index sets. -/
theorem isMatrixUnits_iff (e : ι → ι → K →L[ℂ] K) :
    _root_.MatrixAmplification.IsMatrixUnits e ↔ VonNeumann.IsMatrixUnits e := by
  have h : ∑ i, e i i = 1 ↔ ∀ ξ, HasSum (fun i => e i i ξ) ξ := by
    rw [ContinuousLinearMap.ext_iff]
    refine forall_congr' fun ξ => ?_
    rw [sum_apply, one_apply_eq_self]
    exact ⟨fun h => by simpa only [h] using hasSum_fintype fun i => e i i ξ,
      fun h => (hasSum_fintype fun i => e i i ξ).unique h⟩
  exact ⟨fun he => ⟨he.1, he.2.2, h.1 he.2.1⟩,
    fun he => ⟨he.mul_eq, h.2 he.hasSum_diag, he.star_eq⟩⟩

variable {v : ι → H →L[ℂ] K}

/-- The members of an isometry family are isometries. -/
def isometry (hv : IsIsometryFamily v) (i : ι) : H →ₗᵢ[ℂ] K where
  toLinearMap := v i
  norm_map' := (v i).norm_map_iff_adjoint_comp_self.2 ((hv.1 i i).trans (if_pos rfl))

/-- An isometry family presents `K` as the Hilbert sum of copies of `H`. -/
theorem isHilbertSum (hv : IsIsometryFamily v) : IsHilbertSum ℂ (fun _ : ι => H) (isometry hv) := by
  refine .mk (fun i j hij ξ η => ?_) fun η _ => ?_
  · change ⟪v i ξ, v j η⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_right, hv.adjoint_apply, if_neg hij, inner_zero_right]
  · refine Submodule.le_topologicalClosure _ ?_
    rw [← hv.sum_apply η]
    exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ⟨_, rfl⟩

/-- The unitary from `K` to the Hilbert sum `ℓ²(ι, H)` given by an isometry family. -/
def toSum (hv : IsIsometryFamily v) : K ≃ₗᵢ[ℂ] lp (fun _ : ι => H) 2 :=
  (isHilbertSum hv).linearIsometryEquiv

theorem toSum_symm_single (hv : IsIsometryFamily v) (i : ι) (ξ : H) :
    (toSum hv).symm (lp.single 2 i ξ) = v i ξ :=
  (isHilbertSum hv).linearIsometryEquiv_symm_apply_single ξ

theorem toSum_apply (hv : IsIsometryFamily v) (η : K) (i : ι) :
    toSum hv η i = ContinuousLinearMap.adjoint (v i) η := by
  refine ext_inner_left ℂ fun ξ => (lp.inner_single_left (𝕜 := ℂ) i ξ (toSum hv η)).symm.trans ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ← toSum_symm_single hv,
    ← (toSum hv).inner_map_map, (toSum hv).apply_symm_apply]

/-- The unitary from `K` to `ℓ²(ι, H)` preserves the entries of operators. -/
theorem entry_conj (hv : IsIsometryFamily v) (T : K →L[ℂ] K) (i j : ι) :
    VonNeumann.entry ((toSum hv).conjStarAlgEquiv T) i j =
      _root_.MatrixAmplification.entry v i j T := by
  ext ξ
  rw [VonNeumann.entry_apply, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, toSum_symm_single,
    toSum_apply]
  rfl

/-- **The algebras `MatrixAmplification.matrices` and `Published.VonNeumann.matrixAlgebra` agree**:
for every isometry family `v` and every von Neumann algebra `M` on `H`, the unitary from `K` to
`ℓ²(ι, H)` given by `v` carries the first algebra onto the second. -/
theorem map_matrices (hv : IsIsometryFamily v) (M : VonNeumannAlgebra H) :
    (matrices v M).toStarSubalgebra.map (toSum hv).conjStarAlgEquiv.toStarAlgHom =
      (VonNeumann.matrixAlgebra ι M).toStarSubalgebra := by
  ext T
  constructor
  · rintro ⟨S, hS, rfl⟩ i j
    have := (_root_.MatrixAmplification.mem_matrices_iff hv).1 hS i j
    rwa [← entry_conj hv] at this
  · intro hT
    refine ⟨(toSum hv).conjStarAlgEquiv.symm T,
      (_root_.MatrixAmplification.mem_matrices_iff hv).2 fun i j => ?_,
      (toSum hv).conjStarAlgEquiv.apply_symm_apply T⟩
    rw [← entry_conj hv, StarAlgEquiv.apply_symm_apply]
    exact hT i j

end Published.Links.MatrixAmplification
