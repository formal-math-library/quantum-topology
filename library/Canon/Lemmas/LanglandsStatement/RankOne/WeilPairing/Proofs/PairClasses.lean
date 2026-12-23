import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ProductLocality
import Canon.Lemmas.DerivedGeometry.LineBundleInvariance
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.LocalClasses
import Canon.Lemmas.LanglandsStatement.RankOne.WeilPairing.Classify
import Canon.Lemmas.MainEquivalence.MovingDivisors.PastedSquares

/-!
# Lines on a product and line bundles on a product of stacks

Let `Z` be the stack of lines and `B` the derived stack of a prestack in groupoids `P`.  A line
bundle on `Z` turns lines on prestacks in groupoids into line bundles.  On `B × V` and on `P × V`
there are the same classes of sheaves, and every line on `P × V` gives a map from `B × V` to `Z`.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.toPrestackPairs β V`: the map `P × V ⟶ B × V` of a map
  `β : P ⟶ B`.
* `LanglandsStatement.StackLine.bundleClass j L M`: the class of the line bundle of a line.

## Main results

* `LanglandsStatement.StackLine.bijective_pullbackClass_pairs`: classes on `B × V` and on `P × V`.
* `LanglandsStatement.StackLine.exists_comp_classify`: the map from `B × V` to `Z` of a line.
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet DerivedGeometry DerivedGeometry.Prestack InfinityCat

namespace DerivedGeometry.ClassicalPrestack

open SatakeTheory.MainEquivalence (prodSecondMap)

variable {k : Type u} [CommRing k] {P V W : ClassicalPrestack k} {B : Prestack k}

/-- The map of pairs `P × V ⟶ B × V` of a map `P ⟶ B`. -/
def toPrestackPairs (β : P.toPrestack ⟶ B) (V : ClassicalPrestack k) :
    (P.prod V).toPrestack ⟶ Prestack.prod B V.toPrestack :=
  Prestack.prod.lift (toPrestackMap (fiberProductFst P.toFinal V.toFinal) ≫ β)
    (toPrestackMap (fiberProductSnd P.toFinal V.toFinal))

/-- The maps of pairs are natural in the second component. -/
theorem toPrestackMap_prodSecondMap_comp (β : P.toPrestack ⟶ B)
    (F : V.toBasedCategory ⥤ᵇ W.toBasedCategory) :
    toPrestackMap (prodSecondMap P F) ≫ toPrestackPairs β W =
      toPrestackPairs β V ≫ Prestack.prod.map (𝟙 _) (toPrestackMap F) := by
  have h₁ : (prodSecondMap P F).comp (fiberProductFst P.toFinal W.toFinal) =
      fiberProductFst P.toFinal V.toFinal := rfl
  have h₂ : (prodSecondMap P F).comp (fiberProductSnd P.toFinal W.toFinal) =
      (fiberProductSnd P.toFinal V.toFinal).comp F := rfl
  refine Prestack.prod.hom_ext ?_ ?_
  · rw [Category.assoc, toPrestackPairs, Prestack.prod.lift_fst, Category.assoc,
      Prestack.prod.map_fst, Category.comp_id, toPrestackPairs, Prestack.prod.lift_fst,
      ← Category.assoc, ← toPrestackMap_comp, h₁]
  · rw [Category.assoc, toPrestackPairs, Prestack.prod.lift_snd, Category.assoc,
      Prestack.prod.map_snd, ← Category.assoc, toPrestackPairs, Prestack.prod.lift_snd,
      ← toPrestackMap_comp, ← toPrestackMap_comp, h₂]

end DerivedGeometry.ClassicalPrestack

namespace LanglandsStatement.StackLine

open ClassicalPrestack LanglandsSpectral.RankOne
open SatakeTheory.MainEquivalence (prodSecondMap)

variable {k : Type u} [Field k] [CharZero k] {P V W : ClassicalPrestack k} {B Z : Prestack k}
  (j : (linePrestack k).toPrestack ⟶ Z)

attribute [local instance] DivisionRing.toRatAlgebra

variable {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌}

variable (L) in
/-- The class of the line bundle of a line, for a line bundle `L` on the stack of lines. -/
def bundleClass (M : StackLine V) : SheafClasses V.toPrestack :=
  pullbackClass (M.classify j) (sheafClass L)

variable {j}

/-- Isomorphic lines have one class. -/
theorem bundleClass_congr {M N : StackLine V} (e : M.Iso N) :
    bundleClass j L M = bundleClass j L N := by
  rw [bundleClass, bundleClass,
    pullbackClass_eq_of_areNaturallyEquivalentOver (areNaturallyEquivalentOver_classify j e)]

/-- The class of an inverse image. -/
theorem bundleClass_pullback (F : V.toBasedCategory ⥤ᵇ W.toBasedCategory) (M : StackLine W) :
    bundleClass j L (M.pullback F) = pullbackClass (toPrestackMap F) (bundleClass j L M) := by
  rw [bundleClass, bundleClass, pullbackClass_pullbackClass,
    pullbackClass_eq_of_areNaturallyEquivalentOver
      (areNaturallyEquivalentOver_classify_pullback j F M)]

variable {β : P.toPrestack ⟶ B}

/-- The class on `B × V` of the inverse image of a line on `P × W`. -/
theorem pullbackClass_pairs_prodMap {c : SheafClasses (Prestack.prod B W.toPrestack)}
    {M : StackLine (P.prod W)} (hc : pullbackClass (toPrestackPairs β W) c = bundleClass j L M)
    (F : V.toBasedCategory ⥤ᵇ W.toBasedCategory) :
    pullbackClass (toPrestackPairs β V)
      (pullbackClass (Prestack.prod.map (𝟙 B) (toPrestackMap F)) c) =
        bundleClass j L (M.pullback (prodSecondMap P F)) := by
  rw [pullbackClass_pullbackClass, ← toPrestackMap_prodSecondMap_comp,
    ← pullbackClass_pullbackClass, hc, bundleClass_pullback]

variable (hβ : IsUniversalMapTo IsDerivedStack β.hom)
include hβ

/-- **Classes of sheaves** on `B × V` and on `P × V` are the same if `B` is the derived stack of
`P`. -/
theorem bijective_pullbackClass_pairs (V : ClassicalPrestack k) :
    Function.Bijective (pullbackClass (toPrestackPairs β V)) :=
  bijective_pullbackClass_of_isLocalAlong fun _ hU => isLocalAlong_prodLift hβ V hU

/-- **A line on `P × V` gives a map from `B × V` to `Z`**. -/
theorem exists_comp_classify (hj : IsUniversalMapTo IsDerivedStack j.hom)
    (M : StackLine (P.prod V)) :
    ∃ w : Prestack.prod B V.toPrestack ⟶ Z, AreNaturallyEquivalentOver Z.proj
      (Prestack.Hom.points (toPrestackPairs β V ≫ w)) (Prestack.Hom.points (M.classify j)) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨w, hw⟩ := (isLocalAlong_prodLift hβ V hj.2.1).exists_comp_areNaturallyEquivalentOver hj.1
    (M.classify j).hom
  exact ⟨ObjectProperty.homMk w, hw⟩

end LanglandsStatement.StackLine

end
