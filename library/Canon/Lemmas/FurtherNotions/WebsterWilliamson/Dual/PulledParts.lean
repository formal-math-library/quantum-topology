import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ClosedUnion
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.ClosedClasses
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ChernMaps

/-!
# Inverse images of constant sheaves on closed parts

The inverse image of the constant sheaf on a closed part of a quotient stack is the constant sheaf
on the inverse image of this part. So the maps between the twists of the constant sheaf of the
source act on it, for example the products with Chern classes.

## Main definitions

* `FurtherNotions.WebsterWilliamson.partTwist F ℓ V b`: the twists of the constant sheaf on a closed
  part.
* `FurtherNotions.WebsterWilliamson.pulledMap hφ V m`: the action of a map of constant sheaves.

## Main results

* `FurtherNotions.WebsterWilliamson.pulledMap_comp`
* `FurtherNotions.WebsterWilliamson.pulledMap_chernMap`: the classes of the target.
-/

open CategoryTheory DerivedCategory WebsterWilliamson QuotientStack

universe w

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open Charts

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : k)]

/-- The twists of the constant sheaf on a closed part, with shifts. -/
abbrev partTwist (V : OpenPart T) (b : ℤ) : Plus (WeilSheaf T F ℤ_[ℓ]) :=
  (closedPart F ℤ_[ℓ] V false).obj (constantTwist F ℓ T b)

variable {φ : Map S T} (hφ : φ.IsSmooth) (V : OpenPart T) {b b' b'' : ℤ}

/-- The inverse image of the constant sheaf on a closed part. -/
def pulledPartIso (b : ℤ) : (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.obj (partTwist F ℓ V b) ≅
    partTwist F ℓ (openPreimage φ V) b :=
  @asIso _ _ _ _ (mapClosed hφ (respectsClosed_openPreimage φ V)
    (twistIso (constantIso F hφ ℓ) b).hom) (isIso_mapClosed hφ (fun _ _ _ _ ↦ .rfl) _)

variable {F ℓ}

/-- The action of a map of constant sheaves on the inverse image of the constant sheaf on a closed
part. -/
def pulledMap (m : constantTwist F ℓ S b ⟶ constantTwist F ℓ S b') :
    (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.obj (partTwist F ℓ V b) ⟶
      (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.obj (partTwist F ℓ V b') :=
  (pulledPartIso F ℓ hφ V b).hom ≫
    (closedPart F ℤ_[ℓ] (openPreimage φ V) false).map m ≫ (pulledPartIso F ℓ hφ V b').inv

theorem pulledMap_comp (m : constantTwist F ℓ S b ⟶ constantTwist F ℓ S b')
    (m' : constantTwist F ℓ S b' ⟶ constantTwist F ℓ S b'') :
    pulledMap hφ V m ≫ pulledMap hφ V m' = pulledMap hφ V (m ≫ m') := by
  simp [pulledMap]

section Chern

variable [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) {χ : Character T} {χ' : Character S} (hχ : χ.pullback φ = χ')

include hχ

/-- The Chern classes of the target. -/
theorem pulledMap_chernMap (h : b + 1 = b') : pulledMap hφ V (chernMap c χ' h) =
    (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map
      ((closedPart F ℤ_[ℓ] V false).map (chernMap c χ h)) := by
  refine ((Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq _).2 ?_))
  exact (map_comp_mapClosed hφ (map_chernMap c χ hφ hχ h) (respectsClosed_openPreimage φ V)).symm

end Chern

end FurtherNotions.WebsterWilliamson
