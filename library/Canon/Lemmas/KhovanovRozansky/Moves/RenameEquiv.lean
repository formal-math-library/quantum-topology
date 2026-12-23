import Canon.Lemmas.KhovanovRozansky.Moves.Perm
import Canon.Lemmas.MatrixFactorization.Rename

/-!
# Renaming the variables of a wiring by a bijection

The complex of a wiring over its boundary does not change, up to equivalence, when all variables
are renamed by a bijection `e : ι ≃ ι'`: the tensor product of the renamed factors is the renamed
tensor product, and renaming all variables by `e` and then restricting to the renamed boundary
`e ∘ f` is restricting to the boundary `f`.

## Main results

* `KhovanovRozansky.complexEquiv_restrict_rename_equiv_of`: the renamed complex, over the renamed
  boundary, is equivalent to the complex over the boundary.
* `KhovanovRozansky.complexEquiv_wiringComplex_map_equiv_of`: the complexes of a wiring and of
  the renamed wiring are equivalent, from the two facts above.
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

variable {ι ι' κ : Type} {n : ℕ}

/-- If renaming the variables by a bijection `e` and restricting along the renamed boundary
`e ∘ f` is restricting along the boundary `f`, then a complex of graded factorizations, renamed
by `e` and seen over the renamed boundary, is equivalent to the complex seen over the
boundary. -/
theorem complexEquiv_restrict_rename_equiv_of (e : ι ≃ ι') (f : κ → ι)
    (hf : Function.Injective f) (w : MvPolynomial κ ℚ)
    (hres : Nonempty (renameFunctor e n (MvPolynomial.rename f w) ⋙
        ofEqFunctor (MvPolynomial.rename_rename f e w) ⋙
        restrictFunctor (e ∘ f) (e.injective.comp hf) n w ≅ restrictFunctor f hf n w))
    {W : MvPolynomial ι ℚ} (X : CochainComplex (GradedFactorization ι n W) ℤ)
    (hW : W = MvPolynomial.rename f w)
    (hW' : MvPolynomial.rename e W = MvPolynomial.rename (e ∘ f) w) :
    ComplexEquiv
      (((ofEqFunctor hW' ⋙ restrictFunctor (e ∘ f) (e.injective.comp hf) n w).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj
        (((renameFunctor e n W).mapHomologicalComplex (ComplexShape.up ℤ)).obj X))
      (((ofEqFunctor hW ⋙ restrictFunctor f hf n w).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj X) := by
  subst hW
  obtain ⟨α⟩ := hres
  exact ComplexEquiv.of_iso ((NatIso.mapHomologicalComplex α (ComplexShape.up ℤ)).app X)

/-- **Renaming the variables of a wiring by a bijection**, from its two ingredients: the tensor
product of the renamed codes is equivalent to the renamed tensor product, and renaming by the
bijection followed by restriction along the renamed boundary is restriction along the
boundary. -/
theorem complexEquiv_wiringComplex_map_equiv_of (e : ι ≃ ι') (l : List (PieceCode ι)) (f : κ → ι)
    (w : MvPolynomial κ ℚ)
    (hten : complex.Piece.Equiv (wiringPiece n (l.map (PieceCode.map e)))
      ⟨MvPolynomial.rename e (wiringPiece n l).1,
        ((renameFunctor e n (wiringPiece n l).1).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (wiringPiece n l).2⟩)
    (hres : ∀ hf : Function.Injective f,
      Nonempty (renameFunctor e n (MvPolynomial.rename f w) ⋙
        ofEqFunctor (MvPolynomial.rename_rename f e w) ⋙
        restrictFunctor (e ∘ f) (e.injective.comp hf) n w ≅ restrictFunctor f hf n w)) :
    ComplexEquiv (wiringComplex n l f w) (wiringComplex n (l.map (PieceCode.map e)) (e ∘ f) w) := by
  obtain ⟨h, he⟩ := hten
  by_cases hc : Function.Injective f ∧ (wiringPiece n l).1 = MvPolynomial.rename f w
  · obtain ⟨hf, hw⟩ := hc
    have hw₂ : MvPolynomial.rename e (wiringPiece n l).1 = MvPolynomial.rename (e ∘ f) w := by
      rw [hw, MvPolynomial.rename_rename]
    have hw' : (wiringPiece n (l.map (PieceCode.map e))).1 = MvPolynomial.rename (e ∘ f) w :=
      h.trans hw₂
    rw [wiringComplex_of l f w hf hw, wiringComplex_of _ (e ∘ f) w (e.injective.comp hf) hw']
    exact ((complexEquiv_restrict_ofEq h he (e ∘ f) (e.injective.comp hf) w hw' hw₂).trans
      (complexEquiv_restrict_rename_equiv_of e f hf w (hres hf) _ hw hw₂)).symm
  · have hc' : ¬(Function.Injective (e ∘ f) ∧
        (wiringPiece n (l.map (PieceCode.map e))).1 = MvPolynomial.rename (e ∘ f) w) := by
      rintro ⟨hf', hw'⟩
      refine hc ⟨hf'.of_comp, MvPolynomial.rename_injective e e.injective ?_⟩
      rw [MvPolynomial.rename_rename]
      exact h.symm.trans hw'
    unfold wiringComplex
    rw [dif_neg hc, dif_neg hc']

end KhovanovRozansky
