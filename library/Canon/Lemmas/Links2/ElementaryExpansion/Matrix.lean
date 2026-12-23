/-
The matrix of the differential of an elementary expansion.
-/
import Canon.Lemmas.Links2.ElementaryExpansion.Homotopy
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The matrix of the differential of an elementary expansion

The boundaries of the basis elements of an elementary expansion, and the matrix of its differential.

## Main results

* `Published2.ElementaryExpansion.toMatrix_expand_d`: beside the matrix of the given differential
  there is an identity block.
-/

open CategoryTheory

namespace Published2.ElementaryExpansion

universe u

variable {R : Type u}

section Ring

variable [Ring R] {C : ChainComplex (ModuleCat.{u} R) ℕ} {ι : ℕ → Type*}
  (c : ∀ m, Module.Basis (ι m) R (C.X m)) (r : ℕ →₀ ℕ) (m : ℕ)

/-- The basis elements of the given complex. -/
theorem basis_inl (i : ι m) : basis c r m (.inl i) = (c m i, 0, 0) :=
  Prod.ext (Module.Basis.prod_apply_inl_fst _ _ i) (Module.Basis.prod_apply_inl_snd (c m)
    ((Pi.basisFun R (Fin (upper r m))).prod (Pi.basisFun R (Fin (r m)))) i)

/-- The basis elements of the new part. -/
theorem basis_inr (i : Fin (upper r m) ⊕ Fin (r m)) :
    basis c r m (.inr i) =
      (0, (Pi.basisFun R (Fin (upper r m))).prod (Pi.basisFun R (Fin (r m))) i) :=
  Prod.ext (Module.Basis.prod_apply_inr_fst (c m) _ i) (Module.Basis.prod_apply_inr_snd (c m) _ i)

/-- The upper elements. -/
theorem basis_upper (i : Fin (upper r m)) :
    basis c r m (.inr (.inl i)) = (0, Pi.single i 1, 0) := by
  rw [basis_inr, Module.Basis.prod_apply, Sum.elim_inl, Function.comp_apply, Pi.basisFun_apply]
  rfl

/-- The lower elements. -/
theorem basis_lower (i : Fin (r m)) : basis c r m (.inr (.inr i)) = (0, 0, Pi.single i 1) := by
  rw [basis_inr, Module.Basis.prod_apply, Sum.elim_inr, Function.comp_apply, Pi.basisFun_apply]
  rfl

/-- The differential in coordinates. -/
theorem expand_d_apply (x : (expand C r).X (m + 1)) :
    ((expand C r).d (m + 1) m).hom x = ((C.d (m + 1) m).hom x.1, 0, x.2.1) :=
  congrArg (fun f => f.hom x) (expand_d C r m)

/-- The boundary of the upper element of a pair is its lower element. -/
theorem d_upper (i : Fin (r m)) :
    ((expand C r).d (m + 1) m).hom (basis c r (m + 1) (.inr (.inl i))) =
      basis c r m (.inr (.inr i)) := by
  rw [expand_d_apply, basis_upper, basis_lower, map_zero]

/-- The lower elements are cycles. -/
theorem d_lower (i : Fin (r (m + 1))) :
    ((expand C r).d (m + 1) m).hom (basis c r (m + 1) (.inr (.inr i))) = 0 := by
  rw [expand_d_apply, basis_lower, map_zero]
  rfl

/-- The boundaries of the old basis elements are unchanged. -/
theorem d_old (i : ι (m + 1)) :
    ((expand C r).d (m + 1) m).hom (basis c r (m + 1) (.inl i)) =
      ((C.d (m + 1) m).hom (c (m + 1) i), 0, 0) := by
  rw [expand_d_apply, basis_inl]

end Ring

/-- The matrix of the differential of an elementary expansion: the matrix of the given differential
and an identity matrix, which takes the upper elements to the lower ones. -/
theorem toMatrix_expand_d [CommRing R] {C : ChainComplex (ModuleCat.{u} R) ℕ} {ι : ℕ → Type*}
    [∀ m, Fintype (ι m)] [∀ m, DecidableEq (ι m)] (c : ∀ m, Module.Basis (ι m) R (C.X m))
    (r : ℕ →₀ ℕ) (m : ℕ) :
    LinearMap.toMatrix (basis c r (m + 1)) (basis c r m) ((expand C r).d (m + 1) m).hom =
      .fromBlocks (LinearMap.toMatrix (c (m + 1)) (c m) (C.d (m + 1) m).hom) 0 0
        (.fromBlocks 0 0 1 0) := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  rcases j with j | j | j
  · rw [d_old]
    rcases i with i | i
    · exact (LinearMap.toMatrix_apply _ _ _ _ _).symm
    · have h : ((Pi.basisFun R (Fin (upper r m))).prod (Pi.basisFun R (Fin (r m)))).repr 0 i =
          0 := by rw [map_zero, Finsupp.zero_apply]
      exact h
  · rw [d_upper, Module.Basis.repr_self]
    rcases i with i | i | i
    · simp
    · simp
    · simp [Finsupp.single_apply, Matrix.one_apply, eq_comm]
  · rw [d_lower, map_zero]
    rcases i with i | i | i <;> rfl

end Published2.ElementaryExpansion
