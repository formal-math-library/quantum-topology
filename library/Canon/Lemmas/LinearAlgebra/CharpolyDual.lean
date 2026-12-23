/-
Characteristic polynomials of dual maps, of inverses, and of maps related by an invariant
pairing.
-/
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Characteristic polynomials and invariant pairings

Let `A` and `B` be finite dimensional vector spaces over a field `k` with a bilinear form
`β : A × B → k` that is nondegenerate on both sides, and let `s` and `t` be endomorphisms of `A`
and `B` with `β (s a) (t b) = β a b`.  Then the characteristic polynomial of `t` is, up to a unit
of the ring of Laurent polynomials, the characteristic polynomial of `s` with the variable
inverted (`LinearMap.associated_toLaurent_charpoly_of_forall_apply_eq`): the map `t` is
conjugate to the dual of the inverse of `s`.

On the way:

* `LinearMap.charpoly_dualMap`: a map and its dual have the same characteristic polynomial;
* `LinearEquiv.associated_toLaurent_charpoly_symm`: the characteristic polynomial of the inverse
  of an automorphism is, up to a unit, the characteristic polynomial with the variable inverted.
-/

open Module Polynomial LaurentPolynomial

variable {k : Type*} [Field k] {A B : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B]
  [Module k B]

/-- A linear map of a finite dimensional vector space and its dual map have the same
characteristic polynomial. -/
theorem LinearMap.charpoly_dualMap [FiniteDimensional k B] (t : B →ₗ[k] B) :
    t.dualMap.charpoly = t.charpoly := by
  classical
  let b := Module.finBasis k B
  rw [← LinearMap.charpoly_toMatrix t.dualMap b.dualBasis, LinearMap.dualMap_def,
    LinearMap.toMatrix_transpose, Matrix.charpoly_transpose, LinearMap.charpoly_toMatrix]

/-- The characteristic polynomial of the inverse of an automorphism of a finite dimensional
vector space is, up to a unit of the ring of Laurent polynomials, the characteristic polynomial
of the automorphism with the variable inverted. -/
theorem LinearEquiv.associated_toLaurent_charpoly_symm [FiniteDimensional k A] (s : A ≃ₗ[k] A) :
    Associated (toLaurent (s.symm : A →ₗ[k] A).charpoly)
      (invert (toLaurent (s : A →ₗ[k] A).charpoly)) := by
  classical
  let b := Module.finBasis k A
  set M := LinearMap.toMatrix b b (s : A →ₗ[k] A) with hM
  have hmul : M * LinearMap.toMatrix b b (s.symm : A →ₗ[k] A) = 1 := by
    rw [hM, ← LinearMap.toMatrix_comp b b b, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
      LinearEquiv.refl_toLinearMap, LinearMap.toMatrix_id]
  have hunit : IsUnit M := IsUnit.of_mul_eq_one _ hmul
  have hinv : LinearMap.toMatrix b b (s.symm : A →ₗ[k] A) = M⁻¹ :=
    (Matrix.inv_eq_right_inv hmul).symm
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hunit
  have h1 : (s.symm : A →ₗ[k] A).charpoly =
      (-1) ^ Fintype.card (Fin (finrank k A)) * Polynomial.C (Ring.inverse M.det) *
        (s : A →ₗ[k] A).charpoly.reverse := by
    rw [← LinearMap.charpoly_toMatrix (s.symm : A →ₗ[k] A) b, hinv, Matrix.charpoly_inv M hunit,
      ← Matrix.reverse_charpoly, hM, LinearMap.charpoly_toMatrix]
  have hu : IsUnit (toLaurent ((-1 : k[X]) ^ Fintype.card (Fin (finrank k A)) *
      Polynomial.C (Ring.inverse M.det))) :=
    ((isUnit_one.neg.pow _).mul (Polynomial.isUnit_C.mpr hdet.ringInverse)).map
      (toLaurent : k[X] →+* k[T;T⁻¹])
  rw [h1, map_mul, toLaurent_reverse]
  refine (associated_unit_mul_right _ _ hu).symm.trans ?_
  exact associated_mul_unit_left _ _ (isUnit_T (R := k) _)

/-- **Characteristic polynomials for an invariant pairing.**  Let `β` be a bilinear form on
finite dimensional vector spaces `A` and `B` that is nondegenerate on both sides, and let `s`
and `t` be endomorphisms of `A` and `B` with `β (s a) (t b) = β a b`.  Then the characteristic
polynomial of `t` is, up to a unit of the ring of Laurent polynomials, the characteristic
polynomial of `s` with the variable inverted. -/
theorem LinearMap.associated_toLaurent_charpoly_of_forall_apply_eq [FiniteDimensional k A]
    [FiniteDimensional k B] (β : A →ₗ[k] B →ₗ[k] k) (hβ : Function.Injective β)
    (hβ' : Function.Injective β.flip) (s : A →ₗ[k] A) (t : B →ₗ[k] B)
    (h : ∀ a b, β (s a) (t b) = β a b) :
    Associated (toLaurent t.charpoly) (invert (toLaurent s.charpoly)) := by
  -- `β` identifies `A` with the dual of `B`
  have hdim : finrank k A = finrank k (Dual k B) := by
    have h1 : finrank k A ≤ finrank k (Dual k B) := LinearMap.finrank_le_finrank_of_injective hβ
    have h2 : finrank k B ≤ finrank k (Dual k A) := LinearMap.finrank_le_finrank_of_injective hβ'
    rw [Subspace.dual_finrank_eq] at h1 h2 ⊢
    exact le_antisymm h1 h2
  let e : A ≃ₗ[k] Dual k B := LinearEquiv.ofInjectiveOfFinrankEq β hβ hdim
  have he : ∀ a b, e a b = β a b := fun a b => rfl
  -- `s` is an automorphism
  have hs : Function.Injective s := by
    refine (injective_iff_map_eq_zero s).mpr fun a ha => hβ ?_
    ext b
    rw [← h a b, ha, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
  let σ : A ≃ₗ[k] A := LinearEquiv.ofInjectiveEndo s hs
  have hσ : (σ : A →ₗ[k] A) = s :=
    LinearMap.ext fun a => congrFun (LinearEquiv.coe_ofInjectiveEndo s hs) a
  -- `t` is conjugate to the dual of the inverse of `s`
  have hconj : t.dualMap = e.conj (σ.symm : A →ₗ[k] A) := by
    ext x b
    obtain ⟨a, rfl⟩ : ∃ a, e (σ a) = x := ⟨σ.symm (e.symm x), by simp⟩
    have h1 : σ a = s a := by rw [← hσ]; rfl
    rw [LinearMap.dualMap_apply, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, he, he, h1, h]
  rw [← LinearMap.charpoly_dualMap t, hconj, LinearEquiv.charpoly_conj, ← hσ]
  exact σ.associated_toLaurent_charpoly_symm
