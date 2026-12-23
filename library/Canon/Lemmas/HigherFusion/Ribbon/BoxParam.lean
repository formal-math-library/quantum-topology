import Canon.HigherFusion.Ribbon.Category
import Canon.Lemmas.HigherFusion.Ribbon.ParameterRestriction

/-!
# The parameters of cells on operators

## Main definitions

* `HigherFusion.boxParam`: the simplex of parameters, functorial in operators of cells.
-/

open CategoryTheory

namespace HigherFusion

/-- The simplex of parameters, functorial in operators of cells. -/
noncomputable abbrev boxParam : BoxCell ⥤ SimplexCategory :=
  BoxCell.toPicture ⋙ pictureParam

end HigherFusion
