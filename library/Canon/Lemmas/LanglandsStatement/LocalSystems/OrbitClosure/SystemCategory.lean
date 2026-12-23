/-
The category of torsor families on two charts, each with a chosen connection.
-/
import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.FamilyCategory
import Canon.Lemmas.LanglandsStatement.LocalSystems.OrbitClosure.Framed

/-!
# The category of two-chart systems

An object consists of a base algebra, a family of torsors on two charts over it, and a connection
on the family. An arrow is a map of families that takes the connection of its source to that of
its target.

* `LanglandsSpectral.TwoChartSystem`: the objects.
* `LanglandsSpectral.TwoChartSystem.algebra`: the functor to algebras that forgets all else.
-/

noncomputable section

universe u

open CategoryTheory ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor
open HopfAlgebra (AffineTorsor)

namespace LanglandsSpectral

variable {K : Type u} [Field K]
variable (A : Type u) [CommRing A] [HopfAlgebra K A]
variable {X : ClassicalLanglands.Picard.TwoChartCurve K} (E : X.CoordinateFields)

/-- A family of torsors on the two charts, over some algebra, along with a connection on it. -/
structure TwoChartSystem :
    Type (u + 1) where
  /-- The torsors and the algebra over which they are defined. -/
  (toChartFamily : ChartFamily A X)
  /-- The chosen connection on these torsors. -/
  (connection :
    toChartFamily.family.Connection E)

namespace TwoChartSystem

instance category :
    Category.{u, u + 1} (TwoChartSystem A E) where
  Hom M N :=
    Subtype fun α : M.toChartFamily ⟶ N.toChartFamily ↦
      α.map.Carries M.connection N.connection
  id M :=
    ⟨𝟙 M.toChartFamily, by
      constructor <;> exact AffineTorsor.Hom.isRestriction_one.2 fun _ ↦ rfl⟩
  comp α β := ⟨α.1 ≫ β.1, β.2.comp α.2⟩
  id_comp α := Subtype.ext <| Category.id_comp α.1
  comp_id α := Subtype.ext <| Category.comp_id α.1
  assoc α β γ := Subtype.ext <| Category.assoc α.1 β.1 γ.1

/-- Forgets the connection of a system, leaving its torsors. -/
def forget :
    TwoChartSystem A E ⥤ ChartFamily A X where
  obj M := M.toChartFamily
  map α := α.1

/-- Takes a system to its base algebra. -/
def algebra :
    TwoChartSystem A E ⥤ CommAlgCat.{u} K :=
  (forget A E).comp (ChartFamily.algebra A X)

end TwoChartSystem

end LanglandsSpectral
