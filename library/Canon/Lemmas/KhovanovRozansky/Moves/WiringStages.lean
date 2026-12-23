import Canon.Lemmas.KhovanovRozansky.Wiring
import Canon.Lemmas.MatrixFactorization.ExclusionComplex
import Canon.Lemmas.MatrixFactorization.GluePushout
import Canon.Lemmas.MatrixFactorization.RestrictId

/-!
# Wirings over a smaller boundary, and over all of their variables

The complex of a wiring is the tensor product of its factors, seen over the polynomial ring in
the variables of the boundary.  Two consequences of the behaviour of this restriction:

* restriction in stages: the complex over the boundary `g ∘ f₀` is the complex over the boundary
  `g`, restricted along `f₀`; so an equivalence of the complexes of two wirings over a boundary
  gives an equivalence over every smaller boundary;
* when the boundary is the identity nothing is restricted: the complex is the tensor product of
  the factors, and for a wiring of two arcs it is the tensor product of the two factorizations
  of the arcs, placed in cohomological degree `0`.

## Main results

* `KhovanovRozansky.complexEquiv_wiringComplex_comp`: restriction in stages.
* `KhovanovRozansky.complexEquiv_wiringComplex_comp_of`: equivalent over a boundary, equivalent
  over every smaller boundary.
* `KhovanovRozansky.complexEquiv_wiringComplex_id`: the boundary is the identity.
* `KhovanovRozansky.complexEquiv_wiringComplex_arc_arc`: two arcs over all of their variables.
-/

open CategoryTheory

namespace MatrixFactorization

variable {ι : Type} {n : ℕ} {w₁ w₂ : MvPolynomial ι ℚ}

/-- The tensor product of two graded factorizations placed in cohomological degree `0` is their
tensor product placed in cohomological degree `0`. -/
noncomputable def tensorComplexSingleSingleIso (M : GradedFactorization ι n w₁)
    (N : GradedFactorization ι n w₂) :
    tensorComplex (singleComplex M) (singleComplex N) ≅ singleComplex (M.tensor N) :=
  (tensorComplexSingleIso (singleComplex M) N).symm ≪≫
    (HomologicalComplex.singleMapHomologicalComplex (tensorRightFunctor w₁ N)
      (ComplexShape.up ℤ) 0).app M

end MatrixFactorization

namespace KhovanovRozansky

open MatrixFactorization

variable {ι ι' κ lam : Type} {n : ℕ}

/-- **Restriction in stages for wirings.**  The complex of a wiring over the boundary `g ∘ f₀` is
the complex over the boundary `g`, restricted along `f₀`. -/
theorem complexEquiv_wiringComplex_comp (l : List (PieceCode ι)) (g : lam → ι)
    (hg : Function.Injective g) (f₀ : κ → lam) (hf₀ : Function.Injective f₀)
    {u : MvPolynomial lam ℚ} (w : MvPolynomial κ ℚ) (hB : u = MvPolynomial.rename f₀ w) :
    ComplexEquiv (wiringComplex n l (g ∘ f₀) w)
      (((ofEqFunctor hB ⋙ restrictFunctor f₀ hf₀ n w).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (wiringComplex n l g u)) := by
  by_cases h : (wiringPiece n l).1 = MvPolynomial.rename g u
  · have hA : (wiringPiece n l).1 = MvPolynomial.rename (g ∘ f₀) w := by
      rw [h, hB, MvPolynomial.rename_rename]
    rw [wiringComplex_of l (g ∘ f₀) w (hg.comp hf₀) hA, wiringComplex_of l g u hg h]
    obtain ⟨α⟩ := nonempty_iso_ofEqFunctor_restrictFunctor_comp (n := n) g hg f₀ hf₀ h hB hA
    exact ComplexEquiv.of_iso ((NatIso.mapHomologicalComplex α (ComplexShape.up ℤ)).app _)
  · have hc : ¬(Function.Injective (g ∘ f₀) ∧
        (wiringPiece n l).1 = MvPolynomial.rename (g ∘ f₀) w) := by
      rintro ⟨-, hA⟩
      exact h (by rw [hA, hB, MvPolynomial.rename_rename])
    have hc' : ¬(Function.Injective g ∧ (wiringPiece n l).1 = MvPolynomial.rename g u) :=
      fun hh => h hh.2
    unfold wiringComplex
    rw [dif_neg hc, dif_neg hc']
    exact ComplexEquiv.of_iso ((Limits.isZero_zero _).iso
      (Functor.map_isZero _ (Limits.isZero_zero _)))

/-- Two wirings whose complexes over the boundaries `g` and `g'` are equivalent have equivalent
complexes over the smaller boundaries `g ∘ f₀` and `g' ∘ f₀`. -/
theorem complexEquiv_wiringComplex_comp_of (l : List (PieceCode ι)) (l' : List (PieceCode ι'))
    (g : lam → ι) (g' : lam → ι') (hg : Function.Injective g) (hg' : Function.Injective g')
    (f₀ : κ → lam) (hf₀ : Function.Injective f₀) (w : MvPolynomial κ ℚ)
    (h : ComplexEquiv (wiringComplex n l g (MvPolynomial.rename f₀ w))
      (wiringComplex n l' g' (MvPolynomial.rename f₀ w))) :
    ComplexEquiv (wiringComplex n l (g ∘ f₀) w) (wiringComplex n l' (g' ∘ f₀) w) :=
  (complexEquiv_wiringComplex_comp l g hg f₀ hf₀ w rfl).trans
    (((h.ofEq rfl).restrict f₀ hf₀).trans
      (complexEquiv_wiringComplex_comp l' g' hg' f₀ hf₀ w rfl).symm)

/-- **A wiring over all of its variables.**  When the boundary is the identity, the complex of a
wiring is the tensor product of its factors. -/
theorem complexEquiv_wiringComplex_id (l : List (PieceCode κ)) {w : MvPolynomial κ ℚ}
    (hw : (wiringPiece n l).1 = w) :
    ComplexEquiv (wiringComplex n l id w)
      (((ofEqFunctor hw).mapHomologicalComplex (ComplexShape.up ℤ)).obj (wiringPiece n l).2) := by
  have hw' : (wiringPiece n l).1 = MvPolynomial.rename id w := by
    rw [MvPolynomial.rename_id_apply]
    exact hw
  rw [wiringComplex_of l id w Function.injective_id hw']
  obtain ⟨α⟩ := nonempty_iso_ofEqFunctor_restrictFunctor_id (n := n) hw' hw
  exact ComplexEquiv.of_iso ((NatIso.mapHomologicalComplex α (ComplexShape.up ℤ)).app _)

/-- **The wiring of two arcs over all of its variables** is the tensor product of the
factorizations of the two arcs, placed in cohomological degree `0`. -/
theorem complexEquiv_wiringComplex_arc_arc (j₁ i₁ j₂ i₂ : κ) {w : MvPolynomial κ ℚ}
    (hw : (MvPolynomial.X i₁ : MvPolynomial κ ℚ) ^ (n + 1) - MvPolynomial.X j₁ ^ (n + 1) +
      (MvPolynomial.X i₂ ^ (n + 1) - MvPolynomial.X j₂ ^ (n + 1)) = w) :
    ComplexEquiv (wiringComplex n [PieceCode.arc j₁ i₁, .arc j₂ i₂] id w)
      (singleComplex (((arcFactorizationB n i₁ j₁).tensor (arcFactorizationB n i₂ j₂)).ofEq hw)) :=
  (complexEquiv_wiringComplex_id (n := n) [PieceCode.arc j₁ i₁, .arc j₂ i₂] hw).trans
    (ComplexEquiv.of_iso
      (((ofEqFunctor hw).mapHomologicalComplex (ComplexShape.up ℤ)).mapIso
          (tensorComplexSingleSingleIso (arcFactorizationB n i₁ j₁) (arcFactorizationB n i₂ j₂))
        ≪≫ (HomologicalComplex.singleMapHomologicalComplex (ofEqFunctor hw)
          (ComplexShape.up ℤ) 0).app _))

end KhovanovRozansky
