/-
Lie bialgebras and co-Poisson bimonoids in symmetric monoidal categories.
-/
import Mathlib.CategoryTheory.Monoidal.Bimon_
import Mathlib.CategoryTheory.Monoidal.CommComon_
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Lie bialgebras and co-Poisson bimonoids in a symmetric monoidal category

A quantised universal enveloping algebra over `k⟦ħ⟧` is compared with a Lie bialgebra over `k⟦ħ⟧`
in two steps, both of which take place in the symmetric monoidal category of topologically free
`k⟦ħ⟧`-modules.  This file fixes the two kinds of objects.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.LieBialgObj`: a Lie bialgebra in a preadditive symmetric monoidal
  category.
* `FurtherTheorems.EtingofKazhdan.CoPoissonObj`: a co-Poisson bracket on a bimonoid.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped ComonObj MonObj

namespace FurtherTheorems.EtingofKazhdan

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The exchange of the first two of three factors. -/
def swapLeft (X Y Z : C) : X ⊗ Y ⊗ Z ⟶ Y ⊗ X ⊗ Z :=
  (α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom

/-- Exchanging the first two of three factors twice. -/
@[reassoc (attr := simp)]
theorem swapLeft_swapLeft {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
    (X Y Z : C) : swapLeft X Y Z ≫ swapLeft Y X Z = 𝟙 _ := by
  simp [swapLeft, ← comp_whiskerRight_assoc]

variable [Preadditive C]

/-- A Lie bialgebra in a preadditive braided category. -/
class LieBialgObj (L : C) where
  /-- The bracket. -/
  bracket : L ⊗ L ⟶ L
  /-- The cobracket. -/
  cobracket : L ⟶ L ⊗ L
  bracket_symm : (β_ L L).hom ≫ bracket = -bracket
  cobracket_symm : cobracket ≫ (β_ L L).hom = -cobracket
  leibniz : L ◁ bracket ≫ bracket =
    (α_ L L L).inv ≫ bracket ▷ L ≫ bracket + swapLeft L L L ≫ L ◁ bracket ≫ bracket
  coleibniz : cobracket ≫ L ◁ cobracket =
    cobracket ≫ cobracket ▷ L ≫ (α_ L L L).hom + cobracket ≫ L ◁ cobracket ≫ swapLeft L L L
  cocycle : bracket ≫ cobracket =
    (𝟙 (L ⊗ L) - (β_ L L).hom) ≫ L ◁ cobracket ≫
      ((α_ L L L).inv ≫ bracket ▷ L + swapLeft L L L ≫ L ◁ bracket)

/-- A co-Poisson bracket on a bimonoid: antisymmetric, a coderivation in each factor, satisfying
the co-Jacobi identity, and a derivation along the comultiplication. -/
class CoPoissonObj (B : C) [BimonObj B] where
  /-- The co-Poisson bracket. -/
  cobracket : B ⟶ B ⊗ B
  cobracket_symm : cobracket ≫ (β_ B B).hom = -cobracket
  coleibniz : cobracket ≫ B ◁ cobracket =
    cobracket ≫ cobracket ▷ B ≫ (α_ B B B).hom + cobracket ≫ B ◁ cobracket ≫ swapLeft B B B
  cobracket_comul : cobracket ≫ B ◁ Δ[B] =
    Δ[B] ≫ cobracket ▷ B ≫ (α_ B B B).hom + Δ[B] ≫ B ◁ cobracket ≫ swapLeft B B B
  mul_cobracket : μ[B] ≫ cobracket =
    (cobracket ⊗ₘ Δ[B] + Δ[B] ⊗ₘ cobracket) ≫ tensorμ B B B B ≫ (μ[B] ⊗ₘ μ[B])

end FurtherTheorems.EtingofKazhdan
