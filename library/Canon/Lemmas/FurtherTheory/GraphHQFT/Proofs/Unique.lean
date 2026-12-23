/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.FillingVector
import Canon.Lemmas.FurtherTheory.GraphHQFT.Proofs.Straight

/-!
# The surgery HQFT is determined by its definition

## Main results

* `FurtherTheory.GraphHQFT.exists_hom_bijective_of_isSurgeryHQFT`: two surgery HQFTs of a crossed
  category are isomorphic.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

variable [PivotalCategoryB C] {D : k}

/-- **The surgery HQFT is determined up to isomorphism by its definition.** -/
theorem exists_hom_bijective_of_isSurgeryHQFT [PathConnectedSpace X] {H H' : HQFT.{0} X x 2 k}
    (hH : IsSurgeryHQFT S D φ H) (hH' : IsSurgeryHQFT S D φ H') :
    ∃ f : HQFT.Hom H H', ∀ M, Function.Bijective (f.app M) :=
  exists_hom_bijective_of_presentations (fun P hP hc =>
    exists_drawing φ ⟨@Function.isEmpty _ _ (inferInstanceAs (IsEmpty PEmpty))
      P.source.toDiffeomorph.symm, hP⟩ (@Function.isEmpty _ _ (inferInstanceAs (IsEmpty PEmpty))
        P.target.toDiffeomorph.symm) hc) hH hH'

end FurtherTheory.GraphHQFT

end
