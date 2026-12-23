/-
The tensor product of a list of complexes of graded factorizations up to isomorphism.
-/
import Canon.KhovanovRozansky.Complex
import Canon.Lemmas.MatrixFactorization.TensorComplexUnit

/-!
# Tensor products of lists of complexes of factorizations up to isomorphism

The tensor factors of the complex of a diagram are complexes of graded factorizations with their
potentials (`KhovanovRozansky.complex.Piece`).  Two of them are isomorphic
(`KhovanovRozansky.complex.Piece.Iso`) when their potentials are equal and the complexes are
isomorphic.  This relation is an equivalence, the tensor product respects it and is associative
and commutative up to it; hence the tensor product of a list of factors only depends, up to
isomorphism, on the list up to permutation, and the tensor product of a concatenation is the
tensor product of the two tensor products; the empty tensor product is a unit.
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

namespace complex

namespace Piece

variable {ι : Type} {n : ℕ}

/-- Two complexes of graded factorizations with their potentials are isomorphic: the potentials
are equal and the complexes are isomorphic. -/
def Iso (P Q : Piece ι n) : Prop :=
  ∃ h : P.1 = Q.1,
    Nonempty (((ofEqFunctor h).mapHomologicalComplex (ComplexShape.up ℤ)).obj P.2 ≅ Q.2)

/-- An isomorphism of complexes of factorizations of one potential is an isomorphism of
pieces. -/
theorem Iso.of_iso {w : MvPolynomial ι ℚ} {X Y : CochainComplex (GradedFactorization ι n w) ℤ}
    (e : X ≅ Y) : Iso (⟨w, X⟩ : Piece ι n) ⟨w, Y⟩ :=
  ⟨rfl, ⟨e⟩⟩

/-- Two complexes of factorizations that become isomorphic when their potentials are rewritten
into a third one are isomorphic pieces. -/
theorem Iso.of_ofEq {w w' v : MvPolynomial ι ℚ}
    {X : CochainComplex (GradedFactorization ι n w) ℤ}
    {Y : CochainComplex (GradedFactorization ι n w') ℤ} (h : w = v) (h' : w' = v)
    (e : ((ofEqFunctor h).mapHomologicalComplex (ComplexShape.up ℤ)).obj X ≅
      ((ofEqFunctor h').mapHomologicalComplex (ComplexShape.up ℤ)).obj Y) :
    Iso (⟨w, X⟩ : Piece ι n) ⟨w', Y⟩ := by
  subst h
  subst h'
  exact ⟨rfl, ⟨e⟩⟩

/-- Every piece is isomorphic to itself. -/
theorem Iso.refl (P : Piece ι n) : Iso P P :=
  ⟨rfl, ⟨CategoryTheory.Iso.refl _⟩⟩

/-- The isomorphism relation of pieces is symmetric. -/
theorem Iso.symm {P Q : Piece ι n} (h : Iso P Q) : Iso Q P := by
  obtain ⟨w, X⟩ := P
  obtain ⟨w', Y⟩ := Q
  obtain ⟨h, ⟨e⟩⟩ := h
  dsimp only at h
  subst h
  exact ⟨rfl, ⟨e.symm⟩⟩

/-- The isomorphism relation of pieces is transitive. -/
theorem Iso.trans {P Q R : Piece ι n} (h : Iso P Q) (h' : Iso Q R) : Iso P R := by
  obtain ⟨w, X⟩ := P
  obtain ⟨w', Y⟩ := Q
  obtain ⟨w'', Z⟩ := R
  obtain ⟨h, ⟨e⟩⟩ := h
  obtain ⟨h', ⟨e'⟩⟩ := h'
  dsimp only at h h'
  subst h h'
  exact ⟨rfl, ⟨e ≪≫ e'⟩⟩

/-- The tensor product of pieces respects isomorphisms. -/
theorem Iso.tensor {P P' Q Q' : Piece ι n} (h : Iso P P') (h' : Iso Q Q') :
    Iso (P.tensor Q) (P'.tensor Q') := by
  obtain ⟨w, X⟩ := P
  obtain ⟨w', X'⟩ := P'
  obtain ⟨v, Y⟩ := Q
  obtain ⟨v', Y'⟩ := Q'
  obtain ⟨h, ⟨e⟩⟩ := h
  obtain ⟨h', ⟨e'⟩⟩ := h'
  dsimp only at h h'
  subst h h'
  exact ⟨rfl, ⟨tensorComplexMapIso e e'⟩⟩

/-- The tensor product of pieces is commutative up to isomorphism. -/
theorem tensor_comm (P Q : Piece ι n) : Iso (P.tensor Q) (Q.tensor P) :=
  Iso.of_ofEq (X := tensorComplex P.2 Q.2) (Y := tensorComplex Q.2 P.2) (add_comm P.1 Q.1) rfl
    (tensorComplexComm P.2 Q.2 (add_comm P.1 Q.1) rfl)

/-- The tensor product of pieces is associative up to isomorphism. -/
theorem tensor_assoc (P Q R : Piece ι n) : Iso ((P.tensor Q).tensor R) (P.tensor (Q.tensor R)) :=
  Iso.of_ofEq (X := tensorComplex (tensorComplex P.2 Q.2) R.2)
    (Y := tensorComplex P.2 (tensorComplex Q.2 R.2)) (add_assoc P.1 Q.1 R.1) rfl
    (tensorComplexAssoc P.2 Q.2 R.2 (add_assoc P.1 Q.1 R.1) rfl)

/-- The unit is a right unit for the tensor product of pieces, up to isomorphism. -/
theorem tensor_unit (P : Piece ι n) : Iso (P.tensor (unit ι n)) P :=
  Iso.of_ofEq (X := tensorComplex P.2 (singleComplex (GradedFactorization.tensorUnit ι n)))
    (Y := P.2) (add_zero P.1) rfl (tensorComplexRightUnitor P.2 (add_zero P.1) rfl)

/-- The unit is a left unit for the tensor product of pieces, up to isomorphism. -/
theorem unit_tensor (P : Piece ι n) : Iso ((unit ι n).tensor P) P :=
  Iso.of_ofEq (X := tensorComplex (singleComplex (GradedFactorization.tensorUnit ι n)) P.2)
    (Y := P.2) (zero_add P.1) rfl (tensorComplexLeftUnitor P.2 (zero_add P.1) rfl)

/-- The tensor product of a list with a first factor and a nonempty rest. -/
theorem tensorList_cons (P : Piece ι n) {l : List (Piece ι n)} (hl : l ≠ []) :
    tensorList (P :: l) = P.tensor (tensorList l) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons Q l => rfl

/-- The tensor product of the concatenation of two nonempty lists of pieces is the tensor
product of their tensor products. -/
theorem tensorList_append {l l' : List (Piece ι n)} (hl : l ≠ []) (hl' : l' ≠ []) :
    Iso (tensorList (l ++ l')) ((tensorList l).tensor (tensorList l')) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons P l ih =>
    cases l with
    | nil =>
      rw [List.singleton_append, tensorList_cons P hl']
      exact Iso.refl _
    | cons Q l =>
      have h1 : (Q :: l) ++ l' ≠ [] := by simp
      rw [List.cons_append, tensorList_cons P h1, tensorList_cons P (List.cons_ne_nil Q l)]
      exact ((Iso.refl P).tensor (ih (List.cons_ne_nil Q l))).trans (tensor_assoc _ _ _).symm

/-- The tensor product of the concatenation of two lists of pieces is the tensor product of
their tensor products. -/
theorem tensorList_append' (l l' : List (Piece ι n)) :
    Iso (tensorList (l ++ l')) ((tensorList l).tensor (tensorList l')) := by
  by_cases hl : l = []
  · subst hl
    exact (unit_tensor _).symm
  · by_cases hl' : l' = []
    · subst hl'
      rw [List.append_nil]
      exact (tensor_unit _).symm
    · exact tensorList_append hl hl'

/-- The tensor products of two lists of pieces that differ by a permutation are isomorphic. -/
theorem tensorList_perm {l l' : List (Piece ι n)} (h : l.Perm l') :
    Iso (tensorList l) (tensorList l') := by
  induction h with
  | nil => exact Iso.refl _
  | cons P h ih =>
    rename_i l₁ l₂
    by_cases h1 : l₁ = []
    · subst h1
      rw [List.nil_perm] at h
      subst h
      exact Iso.refl _
    · have h2 : l₂ ≠ [] := fun e => h1 (by subst e; exact List.perm_nil.1 h)
      rw [tensorList_cons P h1, tensorList_cons P h2]
      exact (Iso.refl P).tensor ih
  | swap P Q l =>
    cases l with
    | nil => exact tensor_comm _ _
    | cons R l =>
      show Iso (Q.tensor (P.tensor (tensorList (R :: l))))
        (P.tensor (Q.tensor (tensorList (R :: l))))
      exact ((tensor_assoc _ _ _).symm.trans ((tensor_comm Q P).tensor (Iso.refl _))).trans
        (tensor_assoc _ _ _)
  | trans _ _ ih ih' => exact ih.trans ih'

end Piece

end complex

end KhovanovRozansky
