/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.SurgeryInvariant

/-!
# A morphism at one strand of a row

## Main definitions

* `FurtherTheorems.GraphHQFT.placeHom`: a morphism of the colour of one strand of a row, next to the
  identities of the others.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT

universe w w' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (Z : BraidedGCrossed k G C) {ι : Type}
  (V : ι → C)

/-- **A morphism at one strand of a row**, next to the identities of the others. -/
def placeHom (r₂ : List (G × ι)) {x y : G × ι}
    (h : (Z.action.F x.1).obj (V x.2) ⟶ (Z.action.F y.1).obj (V y.2)) :
    ∀ r₁, rowObj Z V (r₁ ++ x :: r₂) ⟶ rowObj Z V (r₁ ++ y :: r₂)
  | [] => h ▷ rowObj Z V r₂
  | a :: r₁ => (Z.action.F a.1).obj (V a.2) ◁ placeHom r₂ h r₁

end FurtherTheorems.GraphHQFT

end
