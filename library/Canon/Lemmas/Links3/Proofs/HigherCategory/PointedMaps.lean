import Canon.Lemmas.Links3.Proofs.Category.ActiveMaps
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CellData

/-!
# The maps of pointed sets of a monoidal structure

The two components of a pair, the product of a pair and the unit come from maps of finite pointed
sets to the set with one point besides the base point. Along the equivalence between the two forms
of Segal's category these are the official projections and fold maps.
-/

namespace Published3.Links.PointedMaps

open CategoryTheory Canon.TensorMoritaDiagram

/-- The first component is the first projection. -/
theorem map_fstMap : segalGammaToFinPointed.map fstMap = FinPointed.proj 2 0 :=
  rfl

/-- The second component is the second projection. -/
theorem map_sndMap : segalGammaToFinPointed.map sndMap = FinPointed.proj 2 1 :=
  rfl

/-- The product of a pair is the fold map of two points. -/
theorem map_mulMap : segalGammaToFinPointed.map mulMap = FinPointed.fold 2 :=
  rfl

/-- The unit is the fold map of no points. -/
theorem map_unitMap : segalGammaToFinPointed.map unitMap = FinPointed.fold 0 :=
  congrArg FinPointed.ofPartial (funext fun i => i.elim0)

end Published3.Links.PointedMaps
