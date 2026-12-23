/-
The homology of an endomorphism and of its transpose have the same dimension.
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The homology of the transpose of a square matrix

For an endomorphism `d` of a vector space of finite dimension, the quotient of the kernel of `d`
by the part of the range of `d` that lies in the kernel has dimension
`dim V + rank (d ∘ d) - 2 * rank d`.  The ranks of a square matrix and of its square do not change
under transposition, so this dimension is the same for a square matrix and for its transpose.

No condition `d ∘ d = 0` is needed.

## Main results

* `DifferentialModule.finrank_homology_add_two_mul`: the dimension formula.
* `DifferentialModule.finrank_homology_transpose`: the homologies of `M` and of `Mᵀ` have the same
  dimension.
* `DifferentialModule.nonempty_homology_transpose_linearEquiv`: they are isomorphic.
-/

namespace DifferentialModule

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The dimension of the quotient of the kernel of an endomorphism `d` by the part of its range
that lies in the kernel, plus twice the rank of `d`, is the dimension of the space plus the rank
of `d ∘ d`. -/
theorem finrank_homology_add_two_mul [FiniteDimensional K V] (d : V →ₗ[K] V) :
    finrank K (LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) +
        2 * finrank K (LinearMap.range d) =
      finrank K V + finrank K (LinearMap.range (d ∘ₗ d)) := by
  have h1 := Submodule.finrank_quotient_add_finrank
    ((LinearMap.range d).submoduleOf (LinearMap.ker d))
  have h2 := LinearMap.finrank_range_add_finrank_ker d
  -- the restriction of `d` to its range
  have h3 := LinearMap.finrank_range_add_finrank_ker (d.domRestrict (LinearMap.range d))
  have h4 : LinearMap.range (d.domRestrict (LinearMap.range d)) = LinearMap.range (d ∘ₗ d) := by
    ext y
    constructor
    · rintro ⟨⟨_, x, rfl⟩, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨⟨d x, x, rfl⟩, rfl⟩
  have h5 : finrank K (LinearMap.ker (d.domRestrict (LinearMap.range d))) =
      finrank K ((LinearMap.range d).submoduleOf (LinearMap.ker d)) := by
    have e1 : LinearMap.ker (d.domRestrict (LinearMap.range d)) ≃ₗ[K]
        ↥(LinearMap.ker d ⊓ LinearMap.range d) :=
      { toFun := fun x => ⟨x.1.1, LinearMap.mem_ker.1 x.2, x.1.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun x => ⟨⟨x.1, x.2.2⟩, LinearMap.mem_ker.2 x.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have e2 : (LinearMap.range d).submoduleOf (LinearMap.ker d) ≃ₗ[K]
        ↥(LinearMap.ker d ⊓ LinearMap.range d) :=
      { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [e1.finrank_eq, e2.finrank_eq]
  rw [h4] at h3
  omega

variable {n : Type*} [Fintype n]

/-- The homology of the endomorphism `x ↦ M *ᵥ x` and the homology of the endomorphism of the
transpose of `M` have the same dimension: the kernel modulo the part of the range that lies in
the kernel. -/
theorem finrank_homology_transpose (M : Matrix n n K) :
    finrank K (LinearMap.ker M.transpose.mulVecLin ⧸
        (LinearMap.range M.transpose.mulVecLin).submoduleOf
          (LinearMap.ker M.transpose.mulVecLin)) =
      finrank K (LinearMap.ker M.mulVecLin ⧸
        (LinearMap.range M.mulVecLin).submoduleOf (LinearMap.ker M.mulVecLin)) := by
  have h1 := finrank_homology_add_two_mul M.mulVecLin
  have h2 := finrank_homology_add_two_mul M.transpose.mulVecLin
  have h3 : finrank K (LinearMap.range M.transpose.mulVecLin) =
      finrank K (LinearMap.range M.mulVecLin) := Matrix.rank_transpose M
  have h4 : finrank K (LinearMap.range (M.transpose.mulVecLin ∘ₗ M.transpose.mulVecLin)) =
      finrank K (LinearMap.range (M.mulVecLin ∘ₗ M.mulVecLin)) := by
    rw [← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul, ← Matrix.transpose_mul]
    exact Matrix.rank_transpose (M * M)
  omega

/-- The homology of a square matrix and the homology of its transpose are isomorphic. -/
theorem nonempty_homology_transpose_linearEquiv (M : Matrix n n K) :
    Nonempty ((LinearMap.ker M.transpose.mulVecLin ⧸
        (LinearMap.range M.transpose.mulVecLin).submoduleOf
          (LinearMap.ker M.transpose.mulVecLin)) ≃ₗ[K]
      (LinearMap.ker M.mulVecLin ⧸
        (LinearMap.range M.mulVecLin).submoduleOf (LinearMap.ker M.mulVecLin))) :=
  FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (finrank_homology_transpose M)

end DifferentialModule
