/-
Powers of the variables at the internal marks act by null-homotopic maps on the complex of a
marked diagram.
-/
import Canon.KhovanovRozansky.Complex
import Canon.Lemmas.KhovanovRozansky.NullHomotopy
import Canon.Lemmas.KhovanovRozansky.MarkAdjacency

/-!
# Null-homotopic multiplications on the terms of the complex of a marked diagram

Every mark of a marked oriented tangle diagram that is not an end point lies on an arc or next to
a crossing, and the `n`-th power of its variable acts by a map homotopic to zero on the
factorization of that arc, or on both terms of the complex of that crossing.  The property passes
to tensor products, so it holds on every term of the tensor product of all pieces of the diagram
(`complex.isNullHomotopic_tensorList_pieces_X`).
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

namespace complex

variable {a b : ℕ} {ι : Type} {n : ℕ}

/-- On a zero object among the graded factorizations every multiplication is null-homotopic. -/
theorem isNullHomotopic_of_isZero {w : MvPolynomial ι ℚ} (M : GradedFactorization ι n w)
    (hM : Limits.IsZero M) (r : MvPolynomial ι ℚ) : M.IsNullHomotopic r := by
  have h : (𝟙 M : M ⟶ M) = 0 := hM.eq_of_src _ _
  have hx : ∀ x : M.carrier, x = 0 := fun x => LinearMap.congr_fun (congrArg Subtype.val h) x
  exact ⟨0, fun x => (hx _).trans (hx _).symm⟩

/-- A multiplication that is null-homotopic on a factorization is null-homotopic on every term of
the complex that has this factorization in cohomological degree `0`. -/
theorem isNullHomotopic_ofFactorization_X {w : MvPolynomial ι ℚ} (M : GradedFactorization ι n w)
    {r : MvPolynomial ι ℚ} (hr : M.IsNullHomotopic r) (k : ℤ) :
    ((Piece.ofFactorization M).2.X k).IsNullHomotopic r := by
  by_cases hk : k = 0
  · subst hk
    have e : (Piece.ofFactorization M).2.X 0 = M :=
      HomologicalComplex.single_obj_X_self (ComplexShape.up ℤ) 0 M
    rw [e]
    exact hr
  · exact isNullHomotopic_of_isZero _ (HomologicalComplex.isZero_single_obj_X _ _ _ _ hk) r

/-- A multiplication that is null-homotopic on every term of the first factor is null-homotopic
on every term of a tensor product of two complexes. -/
theorem isNullHomotopic_tensor_X_left (P Q : Piece ι n) {r : MvPolynomial ι ℚ}
    (hP : ∀ k, (P.2.X k).IsNullHomotopic r) (k : ℤ) :
    ((P.tensor Q).2.X k).IsNullHomotopic r :=
  GradedFactorization.IsNullHomotopic.directSum _ fun p => (hP p.1.1).tensor_left _

/-- A multiplication that is null-homotopic on every term of the second factor is null-homotopic
on every term of a tensor product of two complexes. -/
theorem isNullHomotopic_tensor_X_right (P Q : Piece ι n) {r : MvPolynomial ι ℚ}
    (hQ : ∀ k, (Q.2.X k).IsNullHomotopic r) (k : ℤ) :
    ((P.tensor Q).2.X k).IsNullHomotopic r :=
  GradedFactorization.IsNullHomotopic.directSum _ fun p =>
    GradedFactorization.IsNullHomotopic.tensor_right _ (hQ p.1.2)

/-- A multiplication that is null-homotopic on every term of one factor is null-homotopic on
every term of the tensor product of a list of complexes. -/
theorem isNullHomotopic_tensorList_X {r : MvPolynomial ι ℚ} :
    ∀ (l : List (Piece ι n)) (P : Piece ι n), P ∈ l → (∀ k, (P.2.X k).IsNullHomotopic r) →
      ∀ k, ((Piece.tensorList l).2.X k).IsNullHomotopic r
  | [], _, hP, _, _ => absurd hP List.not_mem_nil
  | [Q], P, hP, hr, k => by
    obtain rfl : P = Q := by simpa using hP
    exact hr k
  | Q :: Q' :: l, P, hP, hr, k => by
    rcases List.mem_cons.1 hP with rfl | hP'
    · exact isNullHomotopic_tensor_X_left _ _ hr k
    · exact isNullHomotopic_tensor_X_right _ _
        (isNullHomotopic_tensorList_X (Q' :: l) P hP' hr) k

/-- On both terms of the complex of a crossing, the multiplication by the `n`-th power of the
variable at each of its four marks is null-homotopic. -/
theorem isNullHomotopic_crossingComplex_X (n : ℕ) (p : Bool) (i₁ i₂ i₃ i₄ k : ι)
    (hk : k = i₁ ∨ k = i₂ ∨ k = i₃ ∨ k = i₄) (j : ℤ) :
    ((crossingComplexB n p i₁ i₂ i₃ i₄).X j).IsNullHomotopic (MvPolynomial.X k ^ n) := by
  have h0 : ∀ s : ℤ, ((resolutionZero n i₁ i₂ i₃ i₄).gradingShift s).IsNullHomotopic
      (MvPolynomial.X k ^ n) := fun s => (isNullHomotopic_resolutionZero n i₁ i₂ i₃ i₄ k hk)
  have h1 : ∀ s : ℤ, ((resolutionOne n i₁ i₂ i₃ i₄).gradingShift s).IsNullHomotopic
      (MvPolynomial.X k ^ n) := fun s => (isNullHomotopic_resolutionOne n i₁ i₂ i₃ i₄ k hk)
  cases p
  · by_cases hj : j = -1
    · subst hj
      have e : (crossingComplexB n false i₁ i₂ i₃ i₄).X (-1)
          = (resolutionOne n i₁ i₂ i₃ i₄).gradingShift n := if_pos rfl
      rw [e]
      exact h1 _
    · by_cases hj' : j = 0
      · subst hj'
        have e : (crossingComplexB n false i₁ i₂ i₃ i₄).X 0
            = (resolutionZero n i₁ i₂ i₃ i₄).gradingShift (n - 1) :=
          (if_neg (by decide)).trans (if_pos rfl)
        rw [e]
        exact h0 _
      · exact isNullHomotopic_of_isZero _ (HomologicalComplex.isZero_double_X
          (chiOneB n 0 i₁ i₂ i₃ i₄) (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) j hj hj') _
  · by_cases hj : j = 0
    · subst hj
      have e : (crossingComplexB n true i₁ i₂ i₃ i₄).X 0
          = (resolutionZero n i₁ i₂ i₃ i₄).gradingShift (1 - n) := if_pos rfl
      rw [e]
      exact h0 _
    · by_cases hj' : j = 1
      · subst hj'
        have e : (crossingComplexB n true i₁ i₂ i₃ i₄).X 1
            = (resolutionOne n i₁ i₂ i₃ i₄).gradingShift (-n) :=
          (if_neg (by decide)).trans (if_pos rfl)
        rw [e]
        exact h1 _
      · exact isNullHomotopic_of_isZero _ (HomologicalComplex.isZero_double_X
          (chiZeroB n 0 i₁ i₂ i₃ i₄) (show (ComplexShape.up ℤ).Rel 0 1 by simp) j hj hj') _

/-- On every term of the tensor product of all pieces of a marked oriented diagram, the
multiplication by the `n`-th power of the variable at a mark that is not an end point of the
diagram is null-homotopic. -/
theorem isNullHomotopic_tensorList_pieces_X (n : ℕ) (D : TangleB.PD a b) (o : D.Orientation)
    (m : Marking D) (k : m.Mark o) (hk : k ∉ Set.range (m.boundaryMark o)) (j : ℤ) :
    ((Piece.tensorList (pieces n D o m)).2.X j).IsNullHomotopic (MvPolynomial.X k ^ n) := by
  rcases m.exists_arc_or_nearMark o k hk with ⟨p, hp, hkp⟩ | ⟨c, t, rfl⟩
  · refine isNullHomotopic_tensorList_X _
      (Piece.ofFactorization (arcFactorizationB n p.2 p.1)) ?_ (fun i => ?_) j
    · unfold pieces
      rw [List.mem_append, List.mem_append]
      exact Or.inl (Or.inr (List.mem_map.2 ⟨p, hp, rfl⟩))
    · refine isNullHomotopic_ofFactorization_X _ ?_ i
      rcases hkp with rfl | rfl
      · exact isNullHomotopic_arcFactorization_right n _ _
      · exact isNullHomotopic_arcFactorization_left n _ _
  · refine isNullHomotopic_tensorList_X _ (crossingPiece n D o m c) ?_ (fun i => ?_) j
    · unfold pieces
      rw [List.mem_append, List.mem_append]
      exact Or.inl (Or.inl ((List.mem_ofFn' _ _).2 ⟨c, rfl⟩))
    · have h4 : ∀ s t : ZMod 4, t = s + 1 ∨ t = s ∨ t = s + 3 ∨ t = s + 2 := by decide
      refine isNullHomotopic_crossingComplex_X n _ _ _ _ _ _ ?_ i
      rcases h4 (outIndex o c) t with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))

end complex

end KhovanovRozansky
