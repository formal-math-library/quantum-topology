import Canon.Lemmas.ClassicalLanglands.Exponential.Pullback
import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors

/-!
# The exponential D-module in degree one

For the addition map, which is smooth of relative dimension one, the pullback that is adjoint to
the direct image of D-modules is the pullback of the underlying modules, shifted by `-1`. The
exponential D-module placed in degree one is multiplicative for it.

## Main results

* `FurtherNotions.LanglandsTests.exists_exponential_iso`: the exponential module is multiplicative for
  the pullback that is not shifted.
* `FurtherNotions.LanglandsTests.nonempty_exponential_shift_iso`: in degree one it is multiplicative for
  the shifted pullback.
-/

noncomputable section

open CategoryTheory AffineDModule ExponentialPullback

universe u

namespace FurtherNotions.LanglandsTests

variable (k : Type u) [CommRing k]

/-- The pullback of the exponential module along addition is its external square, the unit sections
being matched. -/
theorem exists_exponential_iso :
    ∃ e : pullback (fun _ : Fin 1 => (MvPolynomial.X (.inl 0) + MvPolynomial.X (.inr 0) :
        MvPolynomial (Fin 1 ⊕ Fin 1) k)) (exponential k) ≅
        externalProduct (exponential k) (exponential k),
      e.hom.hom (pullbackSection _ _ (unit k)) = externalProductSection _ _ (unit k) (unit k) := by
  obtain ⟨e, he, -⟩ := exists_linearEquiv_externalProduct k
  exact ⟨e.toModuleIso, he⟩

/-- The exponential module in degree one: its pullback along addition, shifted by `-1`, is its
external square, in degree `1 + 1`. -/
theorem nonempty_exponential_shift_iso :
    Nonempty (((CochainComplex.singleFunctor _ 1).obj
        (pullback (fun _ : Fin 1 => (MvPolynomial.X (.inl 0) + MvPolynomial.X (.inr 0) :
          MvPolynomial (Fin 1 ⊕ Fin 1) k)) (exponential k)))⟦(-1 : ℤ)⟧ ≅
      (CochainComplex.singleFunctor _ (1 + 1)).obj
        (externalProduct (exponential k) (exponential k))) := by
  obtain ⟨e, -⟩ := exists_exponential_iso k
  exact ⟨((CochainComplex.singleFunctors _).shiftIso (-1) (1 + 1) 1 (by norm_num)).app _ ≪≫
    (CochainComplex.singleFunctor _ (1 + 1)).mapIso e⟩

end FurtherNotions.LanglandsTests
