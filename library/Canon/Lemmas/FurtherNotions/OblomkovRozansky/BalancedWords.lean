/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.BalancedTwist
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.CrossingCharacters
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.SheafComplex
import Canon.OblomkovRozansky.BraidFactorization

/-!
# Words of twisted crossings

Twist all crossings by one character of the first copy of the Borel subgroup and its inverse on the
second.  Then the product of the crossings of a word is twisted in the same way, and its complex on
the free flag Hilbert scheme stays the same.

## Main results

* `FurtherNotions.OblomkovRozansky.nonempty_braidFactorization_balancedTwist`: the product of a word.
* `FurtherNotions.OblomkovRozansky.nonempty_braidSheafComplex_balancedTwist`: the complex of its braid.
-/

noncomputable section

open Braid CategoryTheory MatrixFactorization EquivariantFactorization
open OblomkovRozansky FurtherTheory

namespace FurtherNotions.OblomkovRozansky

variable {n : ℕ} {a : Fin n → ℤ} {U : MixedFactorization (configurationSpace n 2) (potential n)}
  {C : Fin (n - 1) → Bool → MixedFactorization (configurationSpace n 2) (potential n)}

/-- **Words.**  Let `U` be the unit, and let `C i s` be the crossings twisted by `⟨a, -a⟩` for one
character `a` of `B`.  Then their product for a word is the product of the crossings, twisted by
`⟨a, -a⟩`. -/
theorem nonempty_braidFactorization_balancedTwist
    (hU : Nonempty ((homotopyClass n).obj U ≅ (homotopyClass n).obj (unitMatrixFactorization n)))
    (hC : ∀ i s, Nonempty ((homotopyClass n).obj (C i s) ≅
      (homotopyClass n).obj ((strandCrossing i s).twist (balancedCharacter _ a 0 1))))
    (w : List (Fin (n - 1) × Bool)) :
    Nonempty ((homotopyClass n).obj (braidFactorization U (C · true) (C · false) w) ≅
      (homotopyClass n).obj ((crossingProduct w).twist (balancedCharacter _ a 0 1))) := by
  have hc (x : Fin (n - 1) × Bool) : (if x.2 then C x.1 true else C x.1 false) = C x.1 x.2 := by
    obtain ⟨i, s⟩ := x
    cases s <;> rfl
  obtain ⟨u⟩ := nonempty_crossingProduct_iso (n := n) []
  induction w with
  | nil =>
    obtain ⟨e⟩ := hU
    obtain ⟨t⟩ := nonempty_twist_unitMatrixFactorization (balancedCharacter_char (n := n) a 0 1)
    exact ⟨e ≪≫ t.symm ≪≫ (twistHomotopyFunctor _).mapIso u.symm⟩
  | cons x w ih =>
    obtain ⟨e⟩ := hC x.1 x.2
    obtain ⟨f⟩ := ih
    have g := (convolution n).mapIso (e.prod f) ≪≫
      (homotopyClass n).mapIso (convolutionBalancedTwist (strandCrossing x.1 x.2)
        (crossingProduct w) a).iso
    rw [braidFactorization, List.foldr_cons, hc]
    refine ⟨g ≪≫ (twistHomotopyFunctor _).mapIso ?_⟩
    cases w with
    | nil =>
      exact (convolution n).mapIso ((Iso.refl _).prod u) ≪≫
        (isUnitFactorization_unitMatrixFactorization n).nonempty_rightUnitor.some.app
          ((homotopyClass n).obj (strandCrossing x.1 x.2))
    | cons y w => exact Iso.refl _

/-- **Closures.**  So these crossings give every braid the same complex on the free flag Hilbert
scheme. -/
theorem nonempty_braidSheafComplex_balancedTwist
    (hU : Nonempty ((homotopyClass n).obj U ≅ (homotopyClass n).obj (unitMatrixFactorization n)))
    (hC : ∀ i s, Nonempty ((homotopyClass n).obj (C i s) ≅
      (homotopyClass n).obj ((strandCrossing i s).twist (balancedCharacter _ a 0 1))))
    (w : List (Fin (n - 1) × Bool)) :
    Nonempty ((stableQuasiIsos n).Q.obj (braidSheafComplex (BraidGroup.mk n (FreeGroup.mk w))) ≅
      (closureFunctor n).obj ((homotopyClass n).obj
        ((braidFactorization U (C · true) (C · false) w).twist
          (scalingCharacter _ n 2 (n * (n - 1) + wordExponent w) (wordExponent w))))) := by
  obtain ⟨e⟩ := nonempty_braidFactorization_balancedTwist hU hC w
  obtain ⟨s⟩ := nonempty_braidSheafComplex_mk w
  obtain ⟨t⟩ := nonempty_closureFunctor_balancedTwist ((crossingProduct w).twist
    (scalingCharacter _ n 2 (n * (n - 1) + wordExponent w) (wordExponent w))) a
  have f := twistIso (n * (n - 1) + wordExponent w) (wordExponent w) e
  rw [twist_comm] at f
  exact ⟨s ≪≫ t.symm ≪≫ (closureFunctor n).mapIso f.symm⟩

end FurtherNotions.OblomkovRozansky

end
