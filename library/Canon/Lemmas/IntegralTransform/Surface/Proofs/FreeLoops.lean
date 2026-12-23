import Canon.Lemmas.DerivedGeometry.RelativeMappingExamples
import Canon.Lemmas.InfinityCat.EquivalenceOverFibration
import Canon.Lemmas.IntegralTransform.Surface.Proofs.CircleStacks

/-!
# Loops are the maps from a circle

The loop space of a stack consists of the maps from a circle to the stack, and it is the
self-intersection of the diagonal (Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld
centers*, Section 2.4).

## Main results

* `IntegralTransform.Surface.exists_isEquivalenceOver_loopStack`: the self-intersection of the
  diagonal is equivalent to the mapping stack out of a circle.
-/

universe u

open CategoryTheory SSet Simplicial HigherCat InfinityCat DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace IntegralTransform.Surface

variable {k : Type u} [CommRing k]

/-- The projection of the mapping stack over the point to the mapping stack is an isomorphism. -/
theorem isIso_fst_mappingStackOver (K : SSet.{u + 1}) (X : Prestack k) :
    IsIso (fibreProduct.fst (mappingStack.map K (toPoint X)) (mappingStack.const K (point k))) := by
  have hK : ∀ {T : Prestack k} (a b : T ⟶ mappingStack K (point k)), a = b := fun a b =>
    ObjectProperty.hom_ext _ ((fibrewisePower.subsingleton_hom_base K _).elim a.hom b.hom)
  have hpt : ∀ {T : Prestack k} (a b : T ⟶ point k), a = b := fun a b =>
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext ((Category.comp_id _).symm.trans
      ((Over.w a.hom).trans ((Over.w b.hom).symm.trans (Category.comp_id _)))))
  have inj := (pathFibreProduct.bijective_projections (f := (mappingStack.map K (toPoint X)).hom)
    (g := (mappingStack.const K (point k)).hom) (T := (mappingStackOver K (toPoint X)).obj)
    (fun T => fibrewisePower.subsingleton_hom_base K T) fun T => ⟨(Over.homMk T.hom
      (Category.comp_id _) : T ⟶ (point k).obj) ≫ (mappingStack.const K (point k)).hom⟩).1
  have hs := pathFibreProduct.lift_projections (f := (mappingStack.map K (toPoint X)).hom)
    (g := (mappingStack.const K (point k)).hom) (𝟙 (mappingStack K X).obj)
    (toPoint (mappingStack K X)).hom ((fibrewisePower.subsingleton_hom_base K _).elim _ _)
  refine ⟨fibreProduct.lift (𝟙 _) (toPoint _) (hK _ _), ObjectProperty.hom_ext _ (inj
    (Prod.ext ?_ (congrArg InducedCategory.Hom.hom (hpt (T := mappingStackOver K (toPoint X))
      (ObjectProperty.homMk _) (ObjectProperty.homMk _))))),
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext hs.1)⟩
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (Over.OverMorphism.ext hs.1)).trans ?_
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The mapping stack over the point is equivalent to the mapping stack. -/
theorem isEquivalenceOver_fst_mappingStackOver (K : SSet.{u + 1}) (X : Prestack k) :
    IsEquivalenceOver (mappingStackOver K (toPoint X)).obj.hom (mappingStack K X).obj.hom
      (fibreProduct.fst (mappingStack.map K (toPoint X))
        (mappingStack.const K (point k))).hom.left := by
  let P := fibreProduct (mappingStack.map K (toPoint X)) (mappingStack.const K (point k))
  let p : P ⟶ mappingStack K X := fibreProduct.fst _ _
  have := animatedAlgebras.quasicategory k
  have hP := P.property.isCoCartesianFibration
  have := hP.1
  have := quasicategory_of_innerFibration P.obj.hom
  have := isIso_fst_mappingStackOver K X
  have : IsIso p.hom.left :=
    inferInstanceAs (IsIso ((Over.forget _).map ((ObjectProperty.ι _).map p)))
  exact (isEquivalence_of_isIso p.hom.left).isEquivalenceOver hP
    (mappingStack K X).property.isCoCartesianFibration (Over.w p.hom)

/-- The singular simplicial sets of homeomorphic spaces in two universes are isomorphic. -/
def singularIso {M : TopCat.{u}} {N : TopCat.{0}} (e : M ≃ₜ N) :
    SSet.uliftFunctor.{u + 1, u}.obj (TopCat.toSSet.obj M) ≅ singular.{u}.obj N :=
  NatIso.ofComponents (fun n => (Equiv.ulift.trans ((M.toSSetObjEquiv n).trans
    (((Homeomorph.refl _).continuousMapCongr e).trans
      ((N.toSSetObjEquiv n).symm.trans Equiv.ulift.symm)))).toIso) fun _ => rfl

/-- **Loops are the maps from a circle.** The loop stack, the self-intersection of the diagonal, is
equivalent to the mapping stack out of a circle. -/
theorem exists_isEquivalenceOver_loopStack (X : Prestack k) (M : TopCat.{u}) (e : M ≃ₜ Circle) :
    ∃ f : loopStack X ⟶ mappingStackOfSpace M X, IsEquivalenceOver (loopStack X).obj.hom
      (mappingStackOfSpace M X).obj.hom f.hom.left := by
  have := animatedAlgebras.quasicategory k
  have hc (Y : Prestack k) := Y.property.isCoCartesianFibration
  obtain ⟨G, -, a, b, -, -, ha, hb⟩ := exists_isEquivalenceOver_loopStackOver_of_circle (toPoint X)
    (TopCat.of UnitAddCircle) (Homeomorph.refl _)
  obtain ⟨a', ha', -⟩ := ha.exists_inverse (hc _)
  have h := ((hb.comp ha' (hc _)).comp (isEquivalenceOver_mappingMap (toPoint X)
    (isWeakEquivalence_of_isIso (singularIso (M := M) (N := TopCat.of UnitAddCircle)
      (e.trans (AddCircle.homeomorphCircle one_ne_zero).symm)).hom)) (hc _)).comp
        (isEquivalenceOver_fst_mappingStackOver _ X) (hc _)
  exact ⟨ObjectProperty.homMk (Over.homMk _ h.1), h⟩

end IntegralTransform.Surface
