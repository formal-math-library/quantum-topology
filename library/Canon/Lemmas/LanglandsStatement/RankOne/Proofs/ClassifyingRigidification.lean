import Canon.DerivedGeometry.MappingPrestack.Proofs.FirstClauses
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Multiplication
import Canon.Lemmas.LanglandsStatement.RankOne.LocalSystemsSplit

/-!
# Rigidified local systems of a commutative group

Over a field of characteristic zero the stack of local systems with values in the classifying
stack of a commutative affine group is the product of the local systems rigidified at a rational
point with the classifying stack, evaluation at the point being the projection.

## Main results

* `LanglandsStatement.exists_isEquivalenceOver_rigidified_prod_classifying`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Simplicial Opposite DerivedGeometry InfinityCat

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Coalgebra.IsCocomm k H] {X : Over (Spec (CommRingCat.of k))} {Z : Prestack k}
  {η : classifyingPoints k H ⟶ Z.obj}

/-- **Local systems of a commutative group are rigidified ones times the classifying stack**,
the rigidification being at the trivial torsor. -/
theorem exists_isEquivalenceOver_rigidified_prod_classifying (hη : IsClassifyingStack k H η)
    (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) :
    ∃ e : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ Z.obj,
      e.left.app (op ⦋0⦌) ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
          (nerveEquiv.symm (CommAlgCat.of k k))) = η.left.app (op ⦋0⦌) (trivialTorsor k H) ∧
      ∃ Φ : Over.mk (pullback.snd
            (pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj) e).hom
            Z.obj.hom ≫ Z.obj.hom) ⟶ (localSystems X Z).obj,
        IsEquivalenceOver (pullback.snd
            (pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj) e).hom
            Z.obj.hom ≫ Z.obj.hom) (localSystems X Z).obj.hom Φ.left ∧
          AreNaturallyEquivalentOver Z.obj.hom
            (Φ.left ≫ (mappingFibration.evalSection (pointSection p) Z.obj).left)
            (pullback.snd
              (pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj) e).hom
              Z.obj.hom) := by
  obtain ⟨m, e, hm, he, -, hv⟩ := ClassicalPrestack.exists_shearMap_translation_classifying
    (isEquivalence_toAnimated k) (fun R => inferInstance)
    (fun R g h => @mul_comm (HopfAlgebra.Points k H R) _ g h) hη
    fun Y hY => isDerivedStack_mappingPrestack ⟨Y, hY⟩ Z hη.2.1
  exact ⟨e, hv.trans (congrArg (η.left.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)),
    exists_isEquivalenceOver_rigidified_prod Z p e m hm he⟩

end LanglandsStatement

end
