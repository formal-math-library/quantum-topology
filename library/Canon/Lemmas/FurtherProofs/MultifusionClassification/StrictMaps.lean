/-
Strictly equivariant maps of superspaces.
-/
import Canon.CobordismLurie.Equivariant
import Canon.HigherFusion.FusionTwo.Classification.Superspace
import Canon.Lemmas.FurtherProofs.MultifusionClassification.EquivariantFunctor
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Kan.MapSpace
import Mathlib.CategoryTheory.Products.Basic

/-!
# Strictly equivariant maps of superspaces

The strictly equivariant maps from a free superspace to a Kan complex are its maps.

## Main definitions

* `FurtherProofs.MultifusionClassification.strictMaps`: the space of strictly equivariant maps.
-/

universe v u w

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherFusion

namespace FurtherProofs.MultifusionClassification

/-- The space of strictly equivariant maps of superspaces. -/
noncomputable abbrev strictMaps (X Y : Superspace.{w}) : SSet.{w} :=
  (equivariantHom BZTwo.{w}.X X.X Y.X).toSSet

/-- Composition with a map of superspaces. -/
noncomputable abbrev strictMapsPost (X : Superspace.{w}) {Y Y' : Superspace.{w}} (g : Y ⟶ Y') :
    strictMaps X Y ⟶ strictMaps X Y' :=
  CobordismLurie.equivariantPostcompose X.X g.hom

/-- Restriction along a map of superspaces. -/
noncomputable abbrev strictMapsPre {X X' : Superspace.{w}} (f : X ⟶ X') (Y : Superspace.{w}) :
    strictMaps X' Y ⟶ strictMaps X Y :=
  CobordismLurie.equivariantPrecompose f.hom Y.X

/-- A map of superspaces as a point of the space of strictly equivariant maps. -/
noncomputable abbrev strictPoint {X Y : Superspace.{w}} (f : X ⟶ Y) : Δ[0] ⟶ strictMaps X Y :=
  SSet.const (CobordismLow.equivariantVertex f.hom)

end FurtherProofs.MultifusionClassification
