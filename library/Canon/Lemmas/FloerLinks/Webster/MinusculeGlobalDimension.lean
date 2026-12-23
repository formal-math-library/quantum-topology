/-
Projective dimensions along submodules and quotients.
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.RingTheory.FiniteLength

/-!
# Projective dimensions along submodules and quotients

The bounds on projective dimensions in short exact sequences, stated for a submodule and for a
surjective map of modules.

## Main results

* `FloerLinks.Webster.hasProjectiveDimensionLT_of_submodule`
* `FloerLinks.Webster.hasProjectiveDimensionLT_of_surjective`
-/

universe u

open CategoryTheory

namespace FloerLinks.Webster

variable {R : Type u} [Ring R]

/-- An extension of two modules of projective dimension `< n` has projective dimension `< n`. -/
theorem hasProjectiveDimensionLT_of_submodule {M : Type u} [AddCommGroup M] [Module R M]
    (N : Submodule R M) (n : ℕ) (hN : HasProjectiveDimensionLT (ModuleCat.of R N) n)
    (hQ : HasProjectiveDimensionLT (ModuleCat.of R (M ⧸ N)) n) :
    HasProjectiveDimensionLT (ModuleCat.of R M) n := by
  let S : ShortComplex (ModuleCat.{u} R) :=
    ShortComplex.moduleCatMk N.subtype N.mkQ (by ext x; simp)
  have hS : S.ShortExact :=
    { exact := (S.moduleCat_exact_iff_range_eq_ker).2 (by
        exact N.range_subtype.trans N.ker_mkQ.symm)
      mono_f := (ModuleCat.mono_iff_injective _).2 N.injective_subtype
      epi_g := (ModuleCat.epi_iff_surjective _).2 N.mkQ_surjective }
  exact hS.hasProjectiveDimensionLT_X₂ n hN hQ

/-- A quotient of a module of projective dimension `< n + 1` by a submodule of projective
dimension `< n` has projective dimension `< n + 1`. -/
theorem hasProjectiveDimensionLT_of_surjective {M L : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup L] [Module R L] (f : M →ₗ[R] L) (hf : Function.Surjective f) (n : ℕ)
    (hK : HasProjectiveDimensionLT (ModuleCat.of R (LinearMap.ker f)) n)
    (hM : HasProjectiveDimensionLT (ModuleCat.of R M) (n + 1)) :
    HasProjectiveDimensionLT (ModuleCat.of R L) (n + 1) := by
  let S : ShortComplex (ModuleCat.{u} R) :=
    ShortComplex.moduleCatMk (LinearMap.ker f).subtype f (by ext x; exact x.2)
  have hS : S.ShortExact :=
    { exact := (S.moduleCat_exact_iff_range_eq_ker).2 (by
        exact (LinearMap.ker f).range_subtype)
      mono_f := (ModuleCat.mono_iff_injective _).2 (LinearMap.ker f).injective_subtype
      epi_g := (ModuleCat.epi_iff_surjective _).2 hf }
  exact hS.hasProjectiveDimensionLT_X₃ n hK hM

/-- A module with no element but zero has projective dimension `< n`. -/
theorem hasProjectiveDimensionLT_of_subsingleton (M : Type u) [AddCommGroup M] [Module R M]
    [Subsingleton M] (n : ℕ) : HasProjectiveDimensionLT (ModuleCat.of R M) n :=
  have := (ModuleCat.isZero_of_subsingleton (ModuleCat.of R M)).hasProjectiveDimensionLT_zero
  hasProjectiveDimensionLT_of_ge _ 0 n (Nat.zero_le n)

end FloerLinks.Webster
