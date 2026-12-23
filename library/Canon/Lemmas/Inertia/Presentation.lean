/-
The nullity of a symmetric integer matrix and the rank of the group that it presents.
-/
import Canon.Lemmas.GordonLitherland.FormAlgebra
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# The nullity of a presentation

An abelian group presented by a symmetric integer matrix has as rank the number of zero eigenvalues
of the matrix.

## Main results

* `Matrix.rank_map_intCast`: the rank of an integer matrix over the reals.
* `Matrix.IsSymm.inertia_add_finrank_of_presentation`.
-/

open scoped Matrix
open Module

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A group of integer vectors has at most the rank of a real subspace that contains it. -/
theorem finrank_le_of_intCast_mem {N : Submodule ℤ (ι → ℤ)} {W : Submodule ℝ (ι → ℝ)}
    (h : ∀ v ∈ N, (fun i => (v i : ℝ)) ∈ W) : finrank ℤ N ≤ finrank ℝ W := by
  let b := Module.finBasis ℤ N
  have hb : LinearIndependent ℝ fun i => algebraMap ℤ ℝ ∘ (b i : ι → ℤ) :=
    linearIndependent_algebraMap_comp_iff.2 (b.linearIndependent.map' N.subtype N.ker_subtype)
  have hb' : LinearIndependent ℝ fun i => (⟨_, h _ (b i).2⟩ : W) :=
    LinearIndependent.of_comp W.subtype hb
  simpa using hb'.fintype_card_le_finrank

/-- The rank of an integer matrix does not change over the reals. -/
theorem rank_map_intCast (A : Matrix ι κ ℤ) : (A.map (Int.cast : ℤ → ℝ)).rank = A.rank := by
  have hA : ∀ v : κ → ℤ, A.map (Int.cast : ℤ → ℝ) *ᵥ (fun i => (v i : ℝ)) =
      fun i => ((A *ᵥ v) i : ℝ) := fun v => by
    ext i
    simp [mulVec, dotProduct]
  have hr : finrank ℤ (LinearMap.range A.mulVecLin) ≤
      finrank ℝ (LinearMap.range (A.map (Int.cast : ℤ → ℝ)).mulVecLin) :=
    finrank_le_of_intCast_mem fun _ ⟨v, hv⟩ => ⟨_, (hA v).trans (by rw [← hv]; rfl)⟩
  have hk : finrank ℤ (LinearMap.ker A.mulVecLin) ≤
      finrank ℝ (LinearMap.ker (A.map (Int.cast : ℤ → ℝ)).mulVecLin) :=
    finrank_le_of_intCast_mem fun v (hv : A *ᵥ v = 0) =>
      (hA v).trans (by rw [hv]; exact funext fun _ => Int.cast_zero)
  have h1 := (LinearMap.ker A.mulVecLin).finrank_quotient_add_finrank
  have h2 := (A.map (Int.cast : ℤ → ℝ)).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_fintype_fun_eq_card] at h1 h2
  rw [A.mulVecLin.quotKerEquivRange.finrank_eq] at h1
  change finrank ℝ (LinearMap.range (A.map (Int.cast : ℤ → ℝ)).mulVecLin) =
    finrank ℤ (LinearMap.range A.mulVecLin)
  omega

/-- **The rank of a group presented by a symmetric integer matrix** is the number of zero
eigenvalues of the matrix. -/
theorem IsSymm.inertia_add_finrank_of_presentation [DecidableEq ι] {G : Type*} [AddCommGroup G]
    {A : Matrix ι ι ℤ} (hA : A.IsSymm) {φ : (ι → ℤ) →+ G} (hφ : Function.Surjective φ)
    (hker : ∀ x, φ x = 0 ↔ ∃ u, A *ᵥ u = x) :
    (A.map (Int.cast : ℤ → ℝ)).posInertia + (A.map (Int.cast : ℤ → ℝ)).negInertia +
      finrank ℤ G = Fintype.card ι := by
  have hB : (A.map (Int.cast : ℤ → ℝ)).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, ← transpose_map, hA.eq]
  have hr : LinearMap.range A.mulVecLin = LinearMap.ker φ.toIntLinearMap :=
    Submodule.ext fun x => (hker x).symm
  rw [hB.posInertia_add_negInertia_eq_rank, rank_map_intCast, Matrix.rank, hr,
    ← (φ.toIntLinearMap.quotKerEquivOfSurjective hφ).finrank_eq, add_comm,
    Submodule.finrank_quotient_add_finrank, finrank_fintype_fun_eq_card]

end Matrix
