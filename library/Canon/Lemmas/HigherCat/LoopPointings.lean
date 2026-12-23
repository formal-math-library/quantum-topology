import Canon.Lemmas.HigherCat.DeltaPowerMap
import Canon.Lemmas.HigherCat.LabelledDiagram
import Canon.Lemmas.InfinityCat.EndomorphismFamilies

/-!
# The natural numbers as loops at one object and as pointings of it

The families of loops, natural numbers added at one object, and the families of natural numbers
with their order, which are their families of pointings, with the map forgetting the pointings
and the `Γ`-objects of their powers with discrete levels.

## Main definitions

* `HigherCat.loopPointingsFunctor`, `HigherCat.forgetLoopPointings`
* `HigherCat.loops`, `HigherCat.loopPointings`
-/

open CategoryTheory SSet Simplicial Opposite

namespace HigherCat

open InfinityCat

/-- A morphism of pointed families of loops is determined by its pointed map. -/
theorem loopPointing_hom_ext {x y : (EndFam.pointings ℕ).Elements} {f g : x ⟶ y}
    (h : f.1.map = g.1.map) : f = g :=
  Subtype.ext (EndFam.hom_ext h (add_right_cancel (b := SumFam.push g.1.map x.2)
    ((congrArg (fun α => f.1.lab + SumFam.push α x.2) h.symm).trans (f.2.trans g.2.symm))))

/-- The functor from the families of natural numbers, with their order, to the pointed families
of loops: an inequality goes to the difference of its two sides. -/
def loopPointingsFunctor : LabFam (Differences ⦋0⦌) ⥤ (EndFam.pointings ℕ).Elements where
  obj X := ⟨⟨X.card⟩, X.mem⟩
  map {X Y} f := ⟨⟨f.map, fun b => Y.mem b - SumFam.push f.map X.mem b⟩,
    funext fun b => Nat.sub_add_cancel (f.push_le b)⟩
  map_id _ := loopPointing_hom_ext rfl
  map_comp _ _ := loopPointing_hom_ext rfl

/-- The forgetful map from the numbers with their order to the loops. -/
noncomputable def forgetLoopPointings : nerve (LabFam (Differences ⦋0⦌)) ⟶ nerve (EndFam ℕ) :=
  nerveMap loopPointingsFunctor ≫ nerveMap (CategoryOfElements.π (EndFam.pointings ℕ))

/-- The symmetric monoidal `(∞, 1)`-category of the loops, with discrete levels. -/
noncomputable def loops : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1) :=
  deltaPowerFunctor (EndFam.proj ℕ) 0 ⋙ discreteSpace

/-- The symmetric monoidal `(∞, 1)`-category of the numbers with their order. -/
noncomputable def loopPointings : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1) :=
  deltaPowerFunctor (LabFam.proj (Differences ⦋0⦌)) 0 ⋙ discreteSpace

end HigherCat
