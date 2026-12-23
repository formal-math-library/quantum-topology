import Canon.HigherFusion.GappedBoundary.LoopValues
import Canon.Lemmas.FurtherTheory.FusionLoops.DoubleLoops.LoopModel
import Canon.Lemmas.FurtherTheory.FusionLoops.DoubleLoops.TVBoundary
import Canon.Lemmas.FurtherNotions.LoopBraiding.Grids

/-!
# The double loops at a multifusion category

The endomorphisms of the identity of an object that lies over a multifusion category form its
Drinfeld centre, as a linear braided category.

## Main results

* `FurtherTheory.isLoopCategory_of_isEquivalentObj`: equivalent objects have the same double loops.
* `FurtherTheory.isLoopCategory_drinfeldCenter`: the centre is the category of double loops.
-/

open CategoryTheory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace TensorCat HigherFusion

noncomputable section

namespace FurtherTheory

universe v w

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- Equivalent objects of the part have the same linear braided category of double loops. -/
theorem isLoopCategory_of_isEquivalentObj {B : Type w} [Category.{v} B] [Preadditive B]
    [Linear ℂ B] [MonoidalCategory B] [BraidedCategory B] {x y : (E.part.obj (1 : ℕ)).Obj}
    (e : IsEquivalentObj (E.part.obj (1 : ℕ)) x y) (h : E.IsLoopCategory B x) :
    E.IsLoopCategory B y := by
  obtain ⟨c, hc⟩ := h
  have hX := E.isPart.2.1.2.1
  obtain ⟨d', hd'⟩ := FusionLoops.HigherFusion.exists_linear_loopComparisons hX
    (fun z {_} φ => E.IsUnitScalar z φ) e (Supplements.toGridComparisons c) hc
  exact ⟨d'.toLoopComparisons (hX.2 _), hd'⟩

/-- **The double loops at a multifusion category `Φ`** in `Fus` are, linearly and braided, the
Drinfeld centre of `Φ`. -/
theorem isLoopCategory_drinfeldCenter {Φ : FinTensorCat.{0, 0, 1} ℂ} [IsMultifusion ℂ Φ.carrier]
    {y : (E.model.obj (1 : ℕ)).Obj} (hy : IsEquivalentObj (E.tc.obj (1 : ℕ))
      (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) y) (E.pres.obj Φ)) :
    E.IsLoopCategory (DrinfeldCenter Φ.carrier) (objMap (E.incl.app (1 : ℕ)) y) := by
  obtain ⟨c, hc⟩ := FusionLoops.HigherFusion.exists_loopComparisons_centre_of_labels E.pres Φ
    fun c => FusionLoops.HigherFusion.hasLabelFunctor E.pres Φ c
  obtain ⟨d, hd⟩ :=
    FusionLoops.HigherFusion.FusEmbedding.exists_linear_loopComparisons_incl E c hc hy
  exact ⟨d.toLoopComparisons (E.isPart.2.1.2.1.2 _), hd⟩

/-- Over every value of a multifusion category `Φ` there is an object of the part whose double loops
are, linearly and braided, the Drinfeld centre of `Φ`. -/
theorem exists_isLoopCategory_drinfeldCenter {Φ : FinTensorCat.{0, 0, 1} ℂ}
    [IsMultifusion ℂ Φ.carrier] {p : (C.obj (1 : ℕ)).Obj} (hp : E.IsObjValue Φ p) :
    ∃ x : (E.part.obj (1 : ℕ)).Obj, E.IsObjLift x p ∧
      E.IsLoopCategory (DrinfeldCenter Φ.carrier) x :=
  have ⟨_, hy, hy'⟩ := hp
  ⟨_, hy', isLoopCategory_drinfeldCenter E hy⟩

end FurtherTheory
