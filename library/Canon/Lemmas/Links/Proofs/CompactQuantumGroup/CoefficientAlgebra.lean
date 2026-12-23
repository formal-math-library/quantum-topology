import Canon.Lemmas.Links.CompactQuantumGroup.CompactMatrix
import Canon.Published.CompactQuantumGroup.CoefficientAlgebra

/-!
# The coefficient algebra of a compact quantum group, defined twice

The coefficients of the irreducible unitary corepresentations of a compact quantum group `(A, Δ)`
span a dense `*`-subalgebra of `A`. `Published.CompactQuantumGroup.coefficientAlgebra` is this
subalgebra for every compact quantum group. `QuantumHaar.coeffAlgebra` takes instead an invariant
state and the density of the coefficients of the good matrices, the unitary corepresentations with
an invertible conjugate. A comultiplication has these data exactly when it is that of a compact
quantum group, and the two subalgebras are equal.

In `QuantumHaar` one representative of each class of irreducible unitary corepresentations is
chosen, and `QuantumHaar.coeffElem` lists the coefficients of the representatives. They are the
values there of `Published.CompactQuantumGroup.coefficient`.

## Main definitions

* `Published.Links.CoefficientAlgebra.equiv`: the isomorphism given by the equality of the two
  subalgebras.

## Main results

* `Published.Links.CoefficientAlgebra.isCompactQuantumGroup`,
  `Published.Links.CoefficientAlgebra.exists_invariant_and_dense`: the data of the two definitions.
* `Published.Links.CoefficientAlgebra.coeffAlgebra_eq`: the two subalgebras are equal.
* `Published.Links.CoefficientAlgebra.equiv_coeffElem`: the coefficients agree.
-/

noncomputable section

open CStarAlgebra CStarMinTensor QuantumHaar CompactMatrixQuantumGroup
open StandardForms.CompactQuantumGroup Published.CompactQuantumGroup

universe u

namespace Published.Links.CoefficientAlgebra

variable {A : Type u} [CStarAlgebra A] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A}

/-! ### The data of the two definitions -/

/-- A comultiplication is coassociative if the coefficients of the good matrices are dense. -/
theorem coassoc_of_dense (hd : Dense (goodSpan Δ : Set A)) (a : A) :
    assoc A A A (mapLeft Δ A (Δ a)) = mapRight A Δ (Δ a) := by
  let f : A →⋆ₐ[ℂ] CStarMinTensor A (CStarMinTensor A A) :=
    (assocHom A A A).comp ((mapLeft Δ A).comp Δ)
  let g := (mapRight A Δ).comp Δ
  refine congrFun (Continuous.ext_on hd (map_continuous f) (map_continuous g) fun x hx => ?_) a
  refine LinearMap.eqOn_span (f := f.toAlgHom.toLinearMap) (g := g.toAlgHom.toLinearMap) ?_ hx
  rintro _ ⟨m, v, hv, i, j, rfl⟩
  change assocHom A A A (mapLeft Δ A (Δ (v i j))) = mapRight A Δ (Δ (v i j))
  have h := hv.comul
  simp only [h _ _, map_sum, mapLeft_tmul, mapRight_tmul]
  simp only [tmul, TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => assocHom_tmul _ _ _

/-- A comultiplication of a non-zero algebra is that of a compact quantum group if the coefficients
of the good matrices are dense. -/
theorem isCompactQuantumGroup_of_dense [Nontrivial A] (hd : Dense (goodSpan Δ : Set A)) :
    IsCompactQuantumGroup Δ := by
  let s : Set A := {a | ∃ (m : ℕ) (v : Matrix (Fin m) (Fin m) A), IsGood Δ v ∧ ∃ i j, v i j = a}
  have hs : Dense (StarAlgebra.adjoin ℂ s : Set A) := hd.mono <| Submodule.span_le
    (p := (StarAlgebra.adjoin ℂ s).toSubalgebra.toSubmodule).2 (StarAlgebra.subset_adjoin ℂ s)
  have hu {m : ℕ} {v : Matrix (Fin m) (Fin m) A} (hv : IsGood Δ v) : IsUnit v :=
    Unitary.isUnit_coe (U := ⟨v, hv.mem_unitary⟩)
  refine ⟨‹_›, coassoc_of_dense hd, dense_span_comul_mul Δ (inl A A) ?_,
    dense_span_comul_mul Δ (inr A A) ?_⟩
  · refine dense_span_of_generators (inr A A) (inl A A)
      (fun a b => (commute_inl_inr A A b a).symm) ?_ hs ?_ ?_
    · simpa only [inl_mul_inr] using (dense_span_tmul (A := A))
    · rintro _ ⟨m, v, hv, i, j, rfl⟩
      exact inr_mem_span hv.comul (hu hv) i j
    · rintro _ ⟨m, v, hv, i, j, rfl⟩
      exact inr_mem_span hv.comul.map_star hv.isUnit_map_star i j
  · refine dense_span_of_generators (inl A A) (inr A A) (fun a b => commute_inl_inr A A a b) ?_ hs
      ?_ ?_
    · have h : ∀ p : A × A, inr A A p.1 * inl A A p.2 = tmul p.2 p.1 := fun p => by
        rw [← (commute_inl_inr A A p.2 p.1).eq, inl_mul_inr]
      simp only [h]
      refine (dense_span_tmul (A := A)).mono (Submodule.span_mono ?_)
      rintro _ ⟨⟨a, b⟩, rfl⟩
      exact ⟨(b, a), rfl⟩
    · rintro _ ⟨m, v, hv, i, j, rfl⟩
      simpa using inl_star_mem_span hv.comul.map_star hv.isUnit_map_star i j
    · rintro _ ⟨m, v, hv, i, j, rfl⟩
      exact inl_star_mem_span hv.comul (hu hv) i j

/-- A compact quantum group has an invariant state, and the coefficients of the good matrices are
dense. -/
theorem exists_invariant_and_dense (hΔ : IsCompactQuantumGroup Δ) :
    ∃ h : StrongDual ℂ A, IsState h.toLinearMap ∧ (∀ a, leftConv Δ h a = h a • 1) ∧
      Dense (goodSpan Δ : Set A) := by
  have := hΔ.nontrivial
  obtain ⟨Γ, hΓ, hco⟩ := hΔ.exists_comulTensorId
  have hassoc := fun φ ψ χ => conv_assoc_of_coassoc (Δ := Δ) (L := homCLM Γ) hΓ hco
    (φ := φ) (ψ := ψ) (χ := χ)
  have hL := dense_span_mul_comul_of_comul_mul (inl A A) hΔ.dense_left
  have hR := dense_span_mul_comul_of_comul_mul (inr A A) hΔ.dense_right
  obtain ⟨h, hh, hr, hl⟩ := exists_invariant_of_conv_assoc hassoc hL hR
  exact ⟨h, hh, hl, dense_goodSpan_of_rows_nondegenerate hh hr hl
    (dense_span_rows_nondegenerate_entries hh hl hΓ hco hL hR)⟩

variable {h : StrongDual ℂ A} (hh : IsState h.toLinearMap) (hl : ∀ a, leftConv Δ h a = h a • 1)
  (hd : Dense (goodSpan Δ : Set A))

include hh hd in
/-- An algebra with a state and dense coefficients of good matrices is a compact quantum group. -/
theorem isCompactQuantumGroup : IsCompactQuantumGroup Δ := by
  have : Nontrivial A := ⟨⟨1, 0, fun h0 => one_ne_zero (α := ℂ) <| by
    rw [← hh.apply_one, h0, map_zero]⟩⟩
  exact isCompactQuantumGroup_of_dense hd

/-! ### The subalgebras and their elements -/

variable (hΔ : IsCompactQuantumGroup Δ)

/-- **The two coefficient algebras are equal**, `QuantumHaar.coeffAlgebra` for every invariant state
and `Published.CompactQuantumGroup.coefficientAlgebra`. -/
theorem coeffAlgebra_eq : coeffAlgebra hh hl hd = coefficientAlgebra hΔ :=
  SetLike.ext fun a => (SetLike.ext_iff.1 (matrixCoefficients_eq_irredSpan (Δ := Δ)) a).symm

/-- The isomorphism of the two coefficient algebras that leaves every element of `A` as it is. -/
def equiv : coeffAlgebra hh hl hd ≃⋆ₐ[ℂ] coefficientAlgebra hΔ :=
  .ofStarAlgHom (StarSubalgebra.inclusion (coeffAlgebra_eq hh hl hd hΔ).le)
    (StarSubalgebra.inclusion (coeffAlgebra_eq hh hl hd hΔ).ge) rfl rfl

/-- The chosen representative of a class is a unitary corepresentation. -/
theorem isUnitaryCorepMatrix_mat (v : Irr Δ) : IsUnitaryCorepMatrix Δ v.mat :=
  ⟨v.mem_unitary, v.comul⟩

/-- **The matrix coefficients agree**: `QuantumHaar.coeffElem` at the class `p.1` and the indices
`p.2` is `Published.CompactQuantumGroup.coefficient` of the representative of the class at these
indices. -/
theorem equiv_coeffElem (p : CoeffIndex Δ) : equiv hh hl hd hΔ (coeffElem hh hl hd p) =
    coefficient hΔ (isUnitaryCorepMatrix_mat p.1.out) p.2.1 p.2.2 :=
  rfl

end Published.Links.CoefficientAlgebra
