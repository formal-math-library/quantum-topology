/-
First properties of coassociative coproducts and bialgebras over a power series ring.
-/
import Canon.Hadic.Bialgebra
import Canon.Lemmas.Hadic.Linear

/-!
# Coassociativity and the counit laws in the completed tensor product

This file gives the value of the associativity map `Hadic.completedTensorAssoc` on the elements
`(a ⊗̂ b) ⊗̂ c`, the pointwise form of coassociativity, and a criterion for the bialgebra axioms
`Hadic.IsBialgebra`: the counit laws may be checked after the maps `a ⊗̂ b ↦ ε(a) b` and
`a ⊗̂ b ↦ ε(b) a` from `A ⊗̂ A` to `A`.  The ring `k⟦X⟧` itself is the first example.
-/

open PowerSeries

namespace Hadic

variable (k : Type*) [CommRing k] (A : Type*) [Ring A] [Algebra k⟦X⟧ A]

/-- The associativity map sends `(a ⊗̂ b) ⊗̂ c` to `a ⊗̂ (b ⊗̂ c)`. -/
theorem completedTensorAssoc_tmul (a b c : A) :
    completedTensorAssoc k A (tmul k (tmul k a b) c) = tmul k a (tmul k b c) :=
  (completedTensorLift_completedTensorLift_tmul k _ _ _ _ _ a b c).trans
    ((inl_mul_inr_mul_inr k a (inl k A A b) (inr k A A c)).trans
      (congrArg (tmul k a) (inl_mul_inr k b c)))

variable {A}

/-- A coassociative coproduct satisfies `α((Δ ⊗̂ id)(Δ x)) = (id ⊗̂ Δ)(Δ x)` for the
associativity map `α`. -/
theorem IsCoassociative.apply {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
    (h : IsCoassociative k A Δ) (x : A) :
    completedTensorAssoc k A (completedTensorMap k Δ (AlgHom.id k⟦X⟧ A) (Δ x)) =
      completedTensorMap k (AlgHom.id k⟦X⟧ A) Δ (Δ x) :=
  AlgHom.congr_fun h x

variable {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧}

/-- The map `ε ⊗̂ id` is a map `a ⊗̂ b ↦ ε(a) b` followed by `b ↦ 1 ⊗̂ b`. -/
theorem completedTensorMap_counit_id (cl : completedTensor k A A →ₐ[k⟦X⟧] A)
    (hcl : ∀ a b : A, cl (tmul k a b) = ε a • b) (z : completedTensor k A A) :
    completedTensorMap k ε (AlgHom.id k⟦X⟧ A) z = tmul k 1 (cl z) := by
  have e : completedTensorMap k ε (AlgHom.id k⟦X⟧ A) = (inr k k⟦X⟧ A).comp cl :=
    completedTensor_algHom_ext k
      (fun a => by
        rw [AlgHom.comp_apply, inl_apply, hcl, completedTensorMap_tmul, inr_apply, tmul_smul,
          AlgHom.id_apply, ← smul_tmul, smul_eq_mul, mul_one])
      fun b => by
        rw [AlgHom.comp_apply, inr_apply, hcl, completedTensorMap_tmul, inr_apply, map_one,
          one_smul, AlgHom.id_apply]
  rw [e, AlgHom.comp_apply, inr_apply]

/-- The map `id ⊗̂ ε` is a map `a ⊗̂ b ↦ ε(b) a` followed by `a ↦ a ⊗̂ 1`. -/
theorem completedTensorMap_id_counit (cr : completedTensor k A A →ₐ[k⟦X⟧] A)
    (hcr : ∀ a b : A, cr (tmul k a b) = ε b • a) (z : completedTensor k A A) :
    completedTensorMap k (AlgHom.id k⟦X⟧ A) ε z = tmul k (cr z) 1 := by
  have e : completedTensorMap k (AlgHom.id k⟦X⟧ A) ε = (inl k A k⟦X⟧).comp cr :=
    completedTensor_algHom_ext k
      (fun a => by
        rw [AlgHom.comp_apply, inl_apply, hcr, completedTensorMap_tmul, inl_apply, map_one,
          one_smul, AlgHom.id_apply])
      fun b => by
        rw [AlgHom.comp_apply, inr_apply, hcr, completedTensorMap_tmul, inl_apply, smul_tmul,
          AlgHom.id_apply, ← tmul_smul, smul_eq_mul, mul_one]
  rw [e, AlgHom.comp_apply, inl_apply]

/-- A coassociative coproduct `Δ` and a counit `ε` satisfy the bialgebra axioms when there are
algebra maps `a ⊗̂ b ↦ ε(a) b` and `a ⊗̂ b ↦ ε(b) a` from `A ⊗̂ A` to `A` that are left inverse
to `Δ`. -/
theorem IsBialgebra.of_counitMaps (hΔ : IsCoassociative k A Δ)
    (cl cr : completedTensor k A A →ₐ[k⟦X⟧] A) (hcl : ∀ a b : A, cl (tmul k a b) = ε a • b)
    (hcr : ∀ a b : A, cr (tmul k a b) = ε b • a) (hl : ∀ a : A, cl (Δ a) = a)
    (hr : ∀ a : A, cr (Δ a) = a) : IsBialgebra k Δ ε where
  coassoc := hΔ
  counit_comul x := by rw [completedTensorMap_counit_id k cl hcl, hl]
  comul_counit x := by rw [completedTensorMap_id_counit k cr hcr, hr]

/-- The ring `k⟦X⟧` itself, with the structure map to its completed tensor square for coproduct
and the identity for counit, satisfies the bialgebra axioms. -/
theorem isBialgebra_self :
    IsBialgebra k (Algebra.ofId k⟦X⟧ (completedTensor k k⟦X⟧ k⟦X⟧)) (AlgHom.id k⟦X⟧ k⟦X⟧) where
  coassoc := AlgHom.ext fun x => (AlgHom.commutes _ x).trans (AlgHom.commutes _ x).symm
  counit_comul x := by
    rw [Algebra.ofId_apply, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, ← tmul_one_one k,
      ← tmul_smul, smul_eq_mul, mul_one]
  comul_counit x := by
    rw [Algebra.ofId_apply, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, ← tmul_one_one k,
      ← smul_tmul, smul_eq_mul, mul_one]

end Hadic
