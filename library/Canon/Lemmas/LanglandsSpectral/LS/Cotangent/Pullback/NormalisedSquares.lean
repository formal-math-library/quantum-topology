import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.AlgebraicTopology.DoldKan.Equivalence

/-!
# Normalised chains of squares of simplicial modules

By the Dold–Kan correspondence normalised chains take pullback squares of simplicial modules to
squares that are pullbacks in every degree, and levelwise surjections to surjections.

## Main results

* `LanglandsSpectral.isPullback_normalizedMooreComplex`
* `LanglandsSpectral.surjective_normalizedMooreComplex`
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicTopology

namespace LanglandsSpectral

variable {K : Type u} [CommRing K] {M M₁ M₂ M₀ : SimplicialObject (ModuleCat.{u} K)}

/-- **Normalised chains take pullbacks to pullbacks in every degree.** -/
theorem isPullback_normalizedMooreComplex {a : M ⟶ M₁} {b : M ⟶ M₂} {c : M₁ ⟶ M₀} {d : M₂ ⟶ M₀}
    (h : IsPullback a b c d) (n : ℕ) :
    IsPullback (((normalizedMooreComplex (ModuleCat.{u} K)).map a).f n)
      (((normalizedMooreComplex (ModuleCat.{u} K)).map b).f n)
      (((normalizedMooreComplex (ModuleCat.{u} K)).map c).f n)
      (((normalizedMooreComplex (ModuleCat.{u} K)).map d).f n) :=
  h.map ((Abelian.DoldKan.equivalence (A := ModuleCat.{u} K)).functor ⋙
    HomologicalComplex.eval _ _ n)

/-- **Normalised chains take levelwise surjections to surjections.** -/
theorem surjective_normalizedMooreComplex {f : M ⟶ M₁}
    (hf : ∀ n, Function.Surjective (f.app n)) (n : ℕ) :
    Function.Surjective (((normalizedMooreComplex (ModuleCat.{u} K)).map f).f n) := by
  rw [← ModuleCat.epi_iff_surjective]
  have : ∀ n, Epi (f.app n) := fun n => (ModuleCat.epi_iff_surjective _).2 (hf n)
  have : Epi f := NatTrans.epi_of_epi_app f
  exact ((Abelian.DoldKan.equivalence (A := ModuleCat.{u} K)).functor ⋙
    HomologicalComplex.eval _ _ n).map_epi f

end LanglandsSpectral

end
