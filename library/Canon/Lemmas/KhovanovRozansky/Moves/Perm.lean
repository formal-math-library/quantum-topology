import Canon.Lemmas.KhovanovRozansky.PieceIso
import Canon.Lemmas.KhovanovRozansky.Wiring

/-!
# The complex of a wiring does not depend on the order of its factors

Two complexes of graded factorizations with their potentials are *equivalent*
(`KhovanovRozansky.complex.Piece.Equiv`) when the potentials are equal and the complexes are
equivalent in the sense of `MatrixFactorization.ComplexEquiv`.  This relation is kept by the
tensor product, isomorphic complexes are equivalent, and equivalent tensor products give
equivalent complexes of wirings over every boundary.  Since the tensor product of a list of
factors depends on the order of the list only up to isomorphism, the complex of a wiring does not
depend on the order of its factors.

## Main results

* `KhovanovRozansky.complex.Piece.Equiv.tensor`: tensor products of equivalent complexes.
* `KhovanovRozansky.complexEquiv_wiringComplex_of_equiv`: from the tensor products to the
  complexes of the wirings.
* `KhovanovRozansky.complexEquiv_wiringComplex_of_perm`: permutations of the factors.
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

variable {ι κ : Type} {n : ℕ}

namespace complex.Piece

/-- Two complexes of graded factorizations with their potentials are equivalent: the potentials
are equal and the complexes are equivalent. -/
def Equiv (P Q : Piece ι n) : Prop :=
  ∃ h : P.1 = Q.1,
    ComplexEquiv (((ofEqFunctor h).mapHomologicalComplex (ComplexShape.up ℤ)).obj P.2) Q.2

/-- Every complex with its potential is equivalent to itself. -/
theorem Equiv.refl (P : Piece ι n) : P.Equiv P :=
  ⟨rfl, ComplexEquiv.refl _⟩

/-- Two complexes of factorizations that become equivalent when the potential of the first one is
rewritten are equivalent with their potentials. -/
theorem Equiv.of_ofEq {w₁ w₂ : MvPolynomial ι ℚ}
    {X : CochainComplex (GradedFactorization ι n w₁) ℤ}
    {Y : CochainComplex (GradedFactorization ι n w₂) ℤ} (h : w₁ = w₂)
    (e : ComplexEquiv (((ofEqFunctor h).mapHomologicalComplex (ComplexShape.up ℤ)).obj X) Y) :
    Equiv (⟨w₁, X⟩ : Piece ι n) ⟨w₂, Y⟩ :=
  ⟨h, e⟩

/-- Isomorphic complexes with their potentials are equivalent. -/
theorem Iso.equiv {P Q : Piece ι n} (h : P.Iso Q) : P.Equiv Q := by
  obtain ⟨hw, ⟨e⟩⟩ := h
  exact ⟨hw, ComplexEquiv.of_iso e⟩

/-- Equivalence of complexes with their potentials is symmetric. -/
theorem Equiv.symm {P Q : Piece ι n} (h : P.Equiv Q) : Q.Equiv P := by
  obtain ⟨w₁, X⟩ := P
  obtain ⟨w₂, Y⟩ := Q
  obtain ⟨hw, he⟩ := h
  dsimp only at hw
  subst hw
  exact ⟨rfl, he.symm⟩

/-- Equivalence of complexes with their potentials is transitive. -/
theorem Equiv.trans {P Q R : Piece ι n} (h : P.Equiv Q) (h' : Q.Equiv R) : P.Equiv R := by
  obtain ⟨w₁, X⟩ := P
  obtain ⟨w₂, Y⟩ := Q
  obtain ⟨w₃, Z⟩ := R
  obtain ⟨hw, he⟩ := h
  obtain ⟨hw', he'⟩ := h'
  dsimp only at hw hw'
  subst hw hw'
  exact ⟨rfl, he.trans he'⟩

/-- The tensor products of equivalent complexes are equivalent. -/
theorem Equiv.tensor {P P' Q Q' : Piece ι n} (h : P.Equiv P') (h' : Q.Equiv Q') :
    (P.tensor Q).Equiv (P'.tensor Q') := by
  obtain ⟨w₁, X⟩ := P
  obtain ⟨w₂, X'⟩ := P'
  obtain ⟨w₃, Y⟩ := Q
  obtain ⟨w₄, Y'⟩ := Q'
  obtain ⟨hw, he⟩ := h
  obtain ⟨hw', he'⟩ := h'
  dsimp only at hw hw'
  subst hw hw'
  exact ⟨rfl, ComplexEquiv.tensorComplex he he'⟩

end complex.Piece

/-- Equivalent complexes of factorizations of two equal potentials have equivalent restrictions
to a subset of the variables. -/
theorem complexEquiv_restrict_ofEq {w₁ w₂ : MvPolynomial ι ℚ}
    {X : CochainComplex (GradedFactorization ι n w₁) ℤ}
    {Y : CochainComplex (GradedFactorization ι n w₂) ℤ} (hw : w₁ = w₂)
    (he : ComplexEquiv (((ofEqFunctor hw).mapHomologicalComplex (ComplexShape.up ℤ)).obj X) Y)
    (f : κ → ι) (hf : Function.Injective f) (w : MvPolynomial κ ℚ)
    (h₁ : w₁ = MvPolynomial.rename f w) (h₂ : w₂ = MvPolynomial.rename f w) :
    ComplexEquiv
      (((ofEqFunctor h₁ ⋙ restrictFunctor f hf n w).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj X)
      (((ofEqFunctor h₂ ⋙ restrictFunctor f hf n w).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj Y) := by
  subst hw
  subst h₁
  exact he.restrict f hf

/-- Equivalent complexes with their potentials have equivalent restrictions to a subset of the
variables. -/
theorem complexEquiv_restrict_of_equiv {w₁ w₂ : MvPolynomial ι ℚ}
    {X : CochainComplex (GradedFactorization ι n w₁) ℤ}
    {Y : CochainComplex (GradedFactorization ι n w₂) ℤ}
    (h : complex.Piece.Equiv (⟨w₁, X⟩ : complex.Piece ι n) ⟨w₂, Y⟩) {f : κ → ι}
    (hf : Function.Injective f) {w : MvPolynomial κ ℚ} (h₁ : w₁ = MvPolynomial.rename f w)
    (h₂ : w₂ = MvPolynomial.rename f w) :
    ComplexEquiv
      (((ofEqFunctor h₁ ⋙ restrictFunctor f hf n w).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj X)
      (((ofEqFunctor h₂ ⋙ restrictFunctor f hf n w).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj Y) :=
  h.elim fun hw he => complexEquiv_restrict_ofEq hw he f hf w h₁ h₂

/-- The complexes of two wirings whose tensor products are equivalent are equivalent, over any
boundary. -/
theorem complexEquiv_wiringComplex_of_equiv {l l' : List (PieceCode ι)}
    (h : (wiringPiece n l).Equiv (wiringPiece n l')) (f : κ → ι) (w : MvPolynomial κ ℚ) :
    ComplexEquiv (wiringComplex n l f w) (wiringComplex n l' f w) := by
  obtain ⟨hw, he⟩ := h
  by_cases hc : Function.Injective f ∧ (wiringPiece n l).1 = MvPolynomial.rename f w
  · have hc' : (wiringPiece n l').1 = MvPolynomial.rename f w := hw ▸ hc.2
    rw [wiringComplex_of l f w hc.1 hc.2, wiringComplex_of l' f w hc.1 hc']
    exact complexEquiv_restrict_ofEq hw he f hc.1 w hc.2 hc'
  · have hc' : ¬(Function.Injective f ∧ (wiringPiece n l').1 = MvPolynomial.rename f w) :=
      fun h' => hc ⟨h'.1, hw.trans h'.2⟩
    unfold wiringComplex
    rw [dif_neg hc, dif_neg hc']

/-- The complex of a wiring does not depend on the order of its factors. -/
theorem complexEquiv_wiringComplex_of_perm {l l' : List (PieceCode ι)} (h : l.Perm l')
    (f : κ → ι) (w : MvPolynomial κ ℚ) :
    ComplexEquiv (wiringComplex n l f w) (wiringComplex n l' f w) :=
  complexEquiv_wiringComplex_of_equiv
    (complex.Piece.tensorList_perm (h.map (PieceCode.piece n))).equiv f w

end KhovanovRozansky
