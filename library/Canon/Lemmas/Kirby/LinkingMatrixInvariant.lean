/-
Functions of symmetric integer matrices that are invariant under Kirby moves.
-/
import Canon.Kirby.Moves
import Canon.Lemmas.Knot.LinkingInertia

/-!
# Invariants of the linking matrix under Kirby moves

A function of symmetric integer matrices that does not change under a congruence by an integer
matrix with determinant `±1`, possibly followed by a relabelling, nor under adding a diagonal
block `(±1)`, takes the same value on the linking matrices of Kirby equivalent framed links.

## Main results

* `Kirby.IsBlowUp.exists_submatrix_linkingMatrix_eq`: after a blow-up the linking matrix is, up to
  relabelling, the old one with a diagonal block `(±1)`.
* `Kirby.IsStabilization.map_linkingMatrix_eq`, `Kirby.IsMove.map_linkingMatrix_eq`,
  `Kirby.Equivalent.map_linkingMatrix_eq`: the value of such a function does not change.
-/

open scoped Manifold Matrix
open Metric

namespace Kirby

variable {m n : ℕ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- **The linking matrix after a blow-up** is, up to relabelling, the old one with a diagonal block
`(1)` or `(-1)`: the new component has linking number zero with the others. -/
theorem IsBlowUp.exists_submatrix_linkingMatrix_eq (h : IsBlowUp L L') :
    ∃ (e : Fin m ⊕ Unit ≃ Fin n) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧
      (L'.toLink.linkingMatrix L'.framing).submatrix e e =
        Matrix.fromBlocks (L.toLink.linkingMatrix L.framing) 0 0 (Matrix.of fun _ _ => ε) := by
  obtain ⟨k, ι, hι, hL, hf, hk, d, hd, -, -, hb, hmiss⟩ := h
  obtain ⟨e, he⟩ := Knot.Link.exists_submatrix_linkingMatrix_eq_fromBlocks L.toLink L'.toLink
    L.framing L'.framing k ι hι hL hf fun j hj => by
      rw [Knot.Link.sphereLinkingNumber_symm]
      exact L'.toLink.sphereLinkingNumber_eq_zero_of_disc j k hd hb
        fun w hw ⟨t, ht⟩ => hmiss j hj t ⟨w, hw, ht.symm⟩
  exact ⟨e, _, hk, he⟩

variable {α : Type*} (f : ∀ k, Matrix (Fin k) (Fin k) ℤ → α)

/-- A function invariant under adding a diagonal block `(±1)` does not change under the first
Kirby move. -/
theorem IsStabilization.map_linkingMatrix_eq
    (hblock : ∀ (m n : ℕ) (e : Fin m ⊕ Unit ≃ Fin n) (A : Matrix (Fin m) (Fin m) ℤ)
      (B : Matrix (Fin n) (Fin n) ℤ) (ε : ℤ), A.IsSymm → (ε = 1 ∨ ε = -1) →
      B.submatrix e e = Matrix.fromBlocks A 0 0 (Matrix.of fun _ _ => ε) → f n B = f m A)
    (h : IsStabilization L L') :
    f m (L.toLink.linkingMatrix L.framing) = f n (L'.toLink.linkingMatrix L'.framing) := by
  rcases h with h | h <;> obtain ⟨e, ε, hε, he⟩ := h.exists_submatrix_linkingMatrix_eq
  · exact (hblock _ _ e _ _ ε (Knot.Link.linkingMatrix_isSymm _ _) hε he).symm
  · exact hblock _ _ e _ _ ε (Knot.Link.linkingMatrix_isSymm _ _) hε he

/-- A function invariant under congruences by integer matrices with determinant `±1`, followed by
relabelling, does not change under an isotopy of framed links, which may reverse components. -/
theorem _root_.Knot.IntFramedLink.IsotopicB.map_linkingMatrix_eq
    (hcongr : ∀ (m n : ℕ) (e : Fin m ≃ Fin n) (A M : Matrix (Fin m) (Fin m) ℤ)
      (B : Matrix (Fin n) (Fin n) ℤ), A.IsSymm → IsUnit M.det →
      B.submatrix e e = M * A * Mᵀ → f n B = f m A)
    (h : L.IsotopicB L') :
    f m (L.toLink.linkingMatrix L.framing) = f n (L'.toLink.linkingMatrix L'.framing) := by
  obtain ⟨e, M, hM, hL⟩ := h.exists_linkingMatrix_eq_mul_mul_transpose
  refine (hcongr m n e.symm _ (M.submatrix e.symm e.symm) _
    (Knot.Link.linkingMatrix_isSymm _ _) ?_ ?_).symm
  · rwa [Matrix.det_submatrix_equiv_self]
  · rw [hL, ← Matrix.submatrix_mul_equiv _ _ _ e.symm, ← Matrix.submatrix_mul_equiv _ _ _ e.symm,
      Matrix.submatrix_submatrix, Matrix.transpose_submatrix]
    simp

/-- A function invariant under unimodular congruence and under adding a diagonal block `(±1)` does
not change under a Kirby move. -/
theorem IsMove.map_linkingMatrix_eq
    (hcongr : ∀ (m n : ℕ) (e : Fin m ≃ Fin n) (A M : Matrix (Fin m) (Fin m) ℤ)
      (B : Matrix (Fin n) (Fin n) ℤ), A.IsSymm → IsUnit M.det →
      B.submatrix e e = M * A * Mᵀ → f n B = f m A)
    (hblock : ∀ (m n : ℕ) (e : Fin m ⊕ Unit ≃ Fin n) (A : Matrix (Fin m) (Fin m) ℤ)
      (B : Matrix (Fin n) (Fin n) ℤ) (ε : ℤ), A.IsSymm → (ε = 1 ∨ ε = -1) →
      B.submatrix e e = Matrix.fromBlocks A 0 0 (Matrix.of fun _ _ => ε) → f n B = f m A)
    (h : IsMove L L') :
    f m (L.toLink.linkingMatrix L.framing) = f n (L'.toLink.linkingMatrix L'.framing) := by
  rcases h with h | h
  · exact h.map_linkingMatrix_eq f hblock
  · obtain ⟨e, M, hM, hL⟩ := h.exists_linkingMatrix_eq_mul_mul_transpose
    exact (hcongr m n e _ M _ (Knot.Link.linkingMatrix_isSymm _ _) hM hL).symm

/-- **A function of linking matrices invariant under unimodular congruence and under adding a
diagonal block `(±1)` is an invariant of Kirby equivalence.** -/
theorem Equivalent.map_linkingMatrix_eq
    (hcongr : ∀ (m n : ℕ) (e : Fin m ≃ Fin n) (A M : Matrix (Fin m) (Fin m) ℤ)
      (B : Matrix (Fin n) (Fin n) ℤ), A.IsSymm → IsUnit M.det →
      B.submatrix e e = M * A * Mᵀ → f n B = f m A)
    (hblock : ∀ (m n : ℕ) (e : Fin m ⊕ Unit ≃ Fin n) (A : Matrix (Fin m) (Fin m) ℤ)
      (B : Matrix (Fin n) (Fin n) ℤ) (ε : ℤ), A.IsSymm → (ε = 1 ∨ ε = -1) →
      B.submatrix e e = Matrix.fromBlocks A 0 0 (Matrix.of fun _ _ => ε) → f n B = f m A)
    (h : Equivalent L L') :
    f m (L.toLink.linkingMatrix L.framing) = f n (L'.toLink.linkingMatrix L'.framing) := by
  suffices key : ∀ a b : Σ k, Knot.IntFramedLink (𝓡 3)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k,
      Relation.EqvGen (fun a b => a.2.IsotopicB b.2 ∨ IsMove a.2 b.2) a b →
        f a.1 (a.2.toLink.linkingMatrix a.2.framing) =
          f b.1 (b.2.toLink.linkingMatrix b.2.framing) from key _ _ h
  intro a b hab
  induction hab with
  | rel a b hab =>
    exact hab.elim (Knot.IntFramedLink.IsotopicB.map_linkingMatrix_eq f hcongr)
      (IsMove.map_linkingMatrix_eq f hcongr hblock)
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

end Kirby
