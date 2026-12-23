/-
The zig-zag identities in the category of Moore and Tachikawa.
-/
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.ZigZag
import Canon.FurtherTheorems.MooreTachikawa.Monoidal

/-!
# The zig-zag identities

The evaluation and the coevaluation of a group, both the cotangent bundle, as morphisms of the
category of Moore and Tachikawa.

## Main results

* `FurtherTheorems.MooreTachikawa.HS.coevaluation_evaluation`,
  `FurtherTheorems.MooreTachikawa.HS.evaluation_coevaluation`: the zig-zag identities.
* `FurtherTheorems.MooreTachikawa.HS.braiding_evaluation`: the evaluation is symmetric.
-/

open CategoryTheory MonoidalCategory

namespace FurtherTheorems.MooreTachikawa.HS

open Correspondence

/-- The cotangent bundle of a group is a symmetric pairing. -/
theorem braiding_evaluation (G : HS) : (β_ G G).hom ≫ evaluation G = evaluation G :=
  (ofHom_homMk (G := G ⊗ G) (H := G ⊗ G) (K := 𝟙_ HS) (prodComm G.group G.group) _).trans
    (homMk_eq.mpr (isCotangent_cotangent G.group).isomorphic_pullSource)

/-- The first zig-zag identity. -/
theorem coevaluation_evaluation (G : HS) :
    G ◁ coevaluation G ≫ (α_ G G G).inv ≫ evaluation G ▷ G = (ρ_ G).hom ≫ (λ_ G).inv := by
  let C := cotangent G.group
  have h₁ : G ◁ coevaluation G ≫ (α_ G G G).inv = homMk ((C.prod C.toTarget).pullTarget
      (prodAssoc G.group G.group G.group).symm.toBialgHom) := homMk_ofHom _ _
  have h₂ : (ρ_ G).hom ≫ (λ_ G).inv = homMk
      ((C.pullTarget (trivialProd G.group).symm.toBialgHom).pullSource
        (prodTrivial G.group).symm.toBialgHom) :=
    ofHom_homMk (G := G ⊗ 𝟙_ HS) (H := G) (K := 𝟙_ HS ⊗ G) (prodTrivial G.group)
      (C.pullTarget (trivialProd G.group).symm.toBialgHom)
  rw [← Category.assoc, h₁, h₂]
  exact homMk_comp_eq.mpr ((isCotangent_cotangent G.group).zigzag₁ G.isReductive)

/-- The second zig-zag identity. -/
theorem evaluation_coevaluation (G : HS) :
    coevaluation G ▷ G ≫ (α_ G G G).hom ≫ G ◁ evaluation G = (λ_ G).hom ≫ (ρ_ G).inv := by
  let C := cotangent G.group
  have h₁ : coevaluation G ▷ G ≫ (α_ G G G).hom =
      homMk ((C.toTarget.prod C).pullTarget (prodAssoc G.group G.group G.group).toBialgHom) :=
    homMk_ofHom _ _
  have h₂ : (λ_ G).hom ≫ (ρ_ G).inv = homMk
      ((C.pullTarget (prodTrivial G.group).symm.toBialgHom).pullSource
        (trivialProd G.group).symm.toBialgHom) :=
    ofHom_homMk (G := 𝟙_ HS ⊗ G) (H := G) (K := G ⊗ 𝟙_ HS) (trivialProd G.group)
      (C.pullTarget (prodTrivial G.group).symm.toBialgHom)
  rw [← Category.assoc, h₁, h₂]
  exact homMk_comp_eq.mpr ((isCotangent_cotangent G.group).zigzag₂ G.isReductive)

end FurtherTheorems.MooreTachikawa.HS
