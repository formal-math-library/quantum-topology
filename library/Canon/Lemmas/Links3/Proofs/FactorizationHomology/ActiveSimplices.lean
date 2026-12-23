/-
The maps of tuples of opens and of discs to finite pointed sets.
-/
import Canon.Bridge.Proofs.InfinityCat.GoodBridge.Straightened
import Canon.Lemmas.Links3.Proofs.FactorizationHomology.OpenTuples
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Descent.LandedSlice
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.OpenTupleUnion
import Canon.Published3.InfinityCat.ActivePart

/-!
# Finite pointed sets under tuples of opens and discs

The tuples of opens of the proofs are the finite families of opens of the ∞-operad of opens, and
Segal's category is that of finite pointed sets.

## Main results

* `Published3.Links.OpenTuples.toGamma_agree`: the finite pointed sets under tuples of opens
  (`Canon.OpenTuple.toGamma`) are those of the ∞-operad of opens
  (`FactorizationHomology.OpenFam.proj`).
* `Published3.Links.OpenTuples.isActiveSimplex_iff`: the simplices of discs and opens that forget no
  point (`Canon.DiscsAndOpens.IsActiveSimplex`) are those of the active part
  (`Published3.activePart`).
-/

open CategoryTheory Opposite Simplicial SSet FactorizationHomology InfinityCat

namespace Published3.Links.OpenTuples

variable {X : Type} [TopologicalSpace X]

/-- Tuples of opens as finite families of opens, with their maps. -/
def toFamFunctor (X : Type) [TopologicalSpace X] : Canon.OpenTuple X ⥤ OpenFam X where
  obj := toFam
  map f := ⟨f.1.toFun, (isIncluded_iff_isHom _ _ _).1 f.2⟩

/-- **The tuples of opens are the finite families of opens.** -/
theorem isEquivalence_toFamFunctor : (toFamFunctor X).IsEquivalence where
  faithful := ⟨fun h => Subtype.ext (Canon.SegalGamma.Hom.ext (congrArg Subtype.val h))⟩
  full := ⟨fun f => ⟨⟨⟨f.1⟩, (isIncluded_iff_isHom _ _ _).2 f.2⟩, rfl⟩⟩
  essSurj := ⟨fun U => ⟨⟨Canon.SegalGamma.mk U.card, U.mem⟩, ⟨Iso.refl _⟩⟩⟩

/-- **The finite pointed sets under tuples of opens** are those of the ∞-operad of opens. -/
theorem toGamma_agree :
    (toFamFunctor X).IsEquivalence ∧ nerveMap (toFamFunctor X) ≫ OpenFam.proj X =
      nerveMap (Canon.OpenTuple.toGamma X ⋙ FinPtd.ofSegal) :=
  ⟨isEquivalence_toFamFunctor, rfl⟩

open Canon (DiscsAndOpens)

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A simplex of discs and opens forgets no point** exactly when it is in the part of the active
morphisms, over finite pointed sets. -/
theorem isActiveSimplex_iff {M : Canon.FramedSubmanifold n E} {m : SimplexCategoryᵒᵖ}
    (x : (DiscsAndOpens.nerve M).obj m) :
    DiscsAndOpens.IsActiveSimplex x ↔
      x ∈ (activePart ((DiscsAndOpens.toGamma M).toNerve ≫ nerveMap FinPtd.ofSegal)).obj m := by
  constructor
  · intro hx i j h a
    let z : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1))) := ⟨⟨i⟩⟩
    let w : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1))) := ⟨⟨j⟩⟩
    let p : (CategoryTheory.nerve (z ⟶ w)).obj (op ⦋0⦌) :=
      ComposableArrows.mk₀ (Canon.CoherentProjection.twoPointPath z w h)
    have h1 := hx z w _ p a
    rw [(DiscsAndOpens.toGamma M).map_app_eq_toNerve_map x (i := z) (j := w) (homOfLE h) p] at h1
    exact h1
  · intro hx a b L p i
    rw [(DiscsAndOpens.toGamma M).map_app_eq_toNerve_map x (homOfLE
      (Canon.CoherentInclusion.down_le ((p : ComposableArrows _ L.unop.len).obj 0))) p]
    exact hx _ _ _ i

end Published3.Links.OpenTuples
