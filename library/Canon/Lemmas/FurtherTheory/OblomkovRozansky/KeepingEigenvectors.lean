/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StatementNotions.OblomkovRozansky.ChangeExamples

/-!
# Eigenvectors of the factorization with one top correction

At one element of the tori the monomials of `OblomkovRozansky.ChangeExamples.keepingObject` have
distinct eigenvalues, so a basis on which the tori act by its characters consists of multiples of
the monomials.  This also holds if the monomials are read with the first generator as the bottom,
and then the correction does not keep the exterior degree but raises it.
-/

noncomputable section

open MatrixFactorization OblomkovRozansky.ChangeExamples

namespace FurtherTheory

/-- The coordinates of an eigenvector at this element. -/
theorem keeping_eigen {n : ℕ} [NeZero n] {z : Finset (Fin 3) → ℂ} {A : Finset (Fin 3)}
    (h : keepingRep n (strongIncl Unit n 1 (keepingPoint n)) z =
      ((1 * ∏ k ∈ A, keepingChar n k (keepingPoint n) : ℂˣ) : ℂ) • z) (B : Finset (Fin 3)) :
    (∏ k ∈ B, (keepingChar n k (keepingPoint n) : ℂ)) * z B =
      (∏ k ∈ A, (keepingChar n k (keepingPoint n) : ℂ)) * z B := by
  have h1 := congrFun h B
  simpa [keepingRep, strongProj_strongIncl, MonoidHom.finsetProd_apply] using h1

/-- For one root the eigenvalues differ. -/
theorem keeping_two_injective : Function.Injective fun A : Finset (Fin 3) =>
    ∏ k ∈ A, (keepingChar 2 k (keepingPoint 2) : ℂ) := by
  have hu : (Finset.univ : Finset (Root 2 1)) = {⟨0, 0, 1, by decide⟩} := by decide
  intro A B h
  have hA : ∀ A : Finset (Fin 3), A = ∅ ∨ A = {0} ∨ A = {1} ∨ A = {2} ∨ A = {0, 1} ∨
      A = {0, 2} ∨ A = {1, 2} ∨ A = {0, 1, 2} := by decide
  rcases hA A with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hA B with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | (simp +decide [keepingChar, keepingPoint, monomialWeight, rootWeight,
      hu] at h <;> norm_num at h)

/-- For three roots the eigenvalues differ. -/
theorem keeping_three_injective : Function.Injective fun A : Finset (Fin 3) =>
    ∏ k ∈ A, (keepingChar 3 k (keepingPoint 3) : ℂ) := by
  have hu : (Finset.univ : Finset (Root 3 1)) =
      {⟨0, 0, 1, by decide⟩, ⟨0, 0, 2, by decide⟩, ⟨0, 1, 2, by decide⟩} := by decide
  intro A B h
  have hA : ∀ A : Finset (Fin 3), A = ∅ ∨ A = {0} ∨ A = {1} ∨ A = {2} ∨ A = {0, 1} ∨
      A = {0, 2} ∨ A = {1, 2} ∨ A = {0, 1, 2} := by decide
  rcases hA A with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hA B with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | (simp +decide [keepingChar, keepingPoint, monomialWeight, rootWeight,
      hu] at h <;> norm_num at h)

/-- The correction of top form degree. -/
theorem keepingObject_diff_univ {n : ℕ} (hn : Odd (Fintype.card (Root n 1))) (ε : ℂ) :
    (keepingObject n hn ε).diff Finset.univ () = keepingMap ε := by
  show keepingField n ε Finset.univ () = _
  rw [keepingField, Forms.single_apply_self]

/-- On a basis of eigenvectors labelled with `θ₀` as the bottom, the correction takes `θ₂` to a
multiple of `θ₀θ₁θ₂` that is not zero. -/
theorem keeping_raises {n : ℕ} [NeZero n]
    (hn : Function.Injective fun A : Finset (Fin 3) =>
      ∏ k ∈ A, (keepingChar n k (keepingPoint n) : ℂ))
    (e : Module.Basis (Finset (Fin 3)) ℂ (Finset (Fin 3) → ℂ))
    (he : ∀ A, keepingRep n (strongIncl Unit n 1 (keepingPoint n)) (e A) =
      ((keepingChar n 0 (keepingPoint n) * ∏ k ∈ A, (if k = 0 then
        (keepingChar n 0 (keepingPoint n))⁻¹ else keepingChar n k (keepingPoint n)) : ℂˣ) : ℂ) •
          e A) :
    e.repr (keepingMap 1 (e {2})) {0, 1, 2} ≠ 0 := by
  have hA : ∀ A : Finset (Fin 3), A = ∅ ∨ A = {0} ∨ A = {1} ∨ A = {2} ∨ A = {0, 1} ∨
      A = {0, 2} ∨ A = {1, 2} ∨ A = {0, 1, 2} := by decide
  obtain ⟨σ, h0, h1, h2, h3, h4, h5, h6, h7⟩ : ∃ σ : Equiv.Perm (Finset (Fin 3)),
      σ ∅ = {0} ∧ σ {0} = ∅ ∧ σ {1} = {0, 1} ∧ σ {2} = {0, 2} ∧ σ {0, 1} = {1} ∧
        σ {0, 2} = {2} ∧ σ {1, 2} = {0, 1, 2} ∧ σ {0, 1, 2} = {1, 2} :=
    ⟨Function.Involutive.toPerm (symmDiff · {0}) fun A => symmDiff_symmDiff_cancel_right {0} A,
      by decide⟩
  have hs : σ.symm {0, 2} = {2} ∧ σ.symm {1, 2} = {0, 1, 2} :=
    ⟨σ.symm_apply_eq.2 h3.symm, σ.symm_apply_eq.2 h7.symm⟩
  have he' := exists_scalar_single hn (e.reindex σ) fun A B => keeping_eigen (by
    rw [e.reindex_apply]
    refine (he (σ.symm A)).trans (congrArg (fun x : ℂˣ => (x : ℂ) • e (σ.symm A)) ?_)
    obtain ⟨B, rfl⟩ := σ.surjective A
    rw [Equiv.symm_apply_apply]
    rcases hA B with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp +decide [*]) B
  have h := (he' {1, 2}).2.2 (keepingMap 1 (e.reindex σ {0, 2}))
  rw [keepingMap_apply, if_pos rfl, e.reindex_apply, hs.1, e.repr_reindex_apply, hs.2] at h
  rw [h]
  refine div_ne_zero ?_ (he' {1, 2}).2.1
  have h' := (he' {0, 2}).2.1
  rwa [e.reindex_apply, hs.1] at h'

end FurtherTheory

end
