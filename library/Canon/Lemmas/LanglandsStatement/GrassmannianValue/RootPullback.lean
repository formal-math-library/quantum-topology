import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictDGPoints
import Canon.Lemmas.LanglandsTheory.Grassmannian.HeckeImage
import Canon.Lemmas.LanglandsTheory.GrassmannianMaps
import Canon.Lemmas.LanglandsTheory.HalfTwist.HeckeWitness
import Canon.Lemmas.LanglandsStatement.GrassmannianValue.HalfTwisted

/-!
# Sheaves on the gerbe of roots, on the Grassmannian of the trivial group

A point of the Grassmannian of the trivial group has one root, a point of the gerbe of square roots
of the trivial line.  A sheaf on this gerbe gives one on the local Hecke spaces, which restricts to
the pullback of crystals on the Grassmannian.

## Main definitions and results

* `LanglandsStatement.grassmannianRoot X n`: the map to the gerbe.
* `LanglandsStatement.grassmannianRestriction_heckeSheaf`: the restriction.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory SSet
open CartesianMonoidalCategory DerivedGeometry InfinityCat ClassicalLanglands LanglandsTheory
open DerivedGeometry.ClassicalPrestack (deRhamMap classicalPoints)

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {n : ℕ}

attribute [local instance] TrivialGroupChain.subsingleton_sectionsOn

/-- A point of the Grassmannian has one root. -/
theorem singleRoot_grassmannianGerbe (A : (grassmannianGerbe k k X n).obj) :
    singleRoot k X ((RootedGrassmannianPoint.toRooted k k X n).obj A) := by
  have h : A.obj.point.chain.operation = FactorisationOperation.identity (heckeColour n) :=
    A.obj.operation_eq
  change Nonempty (RootSet A.obj.point.chain.operation) ∧
    Subsingleton (RootSet A.obj.point.chain.operation)
  rw [h]
  exact ⟨nonempty_rootSet_of_hom_eq_id _ _ rfl, subsingleton_rootSet_of_hom_eq_id _ _⟩

variable (X n) in
/-- The root of a point of the Grassmannian, as a point of the gerbe. -/
def grassmannianRoot : (grassmannianGerbe k k X n).toBasedCategory ⥤ᵇ
    (squareRootGerbe (baseLine k)).toBasedCategory where
  toFunctor := (singleRoot k X).lift (RootedGrassmannianPoint.toRooted k k X n)
    singleRoot_grassmannianGerbe ⋙ singleRootToGerbe k X
  w := rfl

/-- On dg points it is the map from the points over the parts. -/
theorem dgPointsMap_grassmannianRoot :
    grassmannianParts k k X n ≫ singleRootPoints (singleRoot_partChains (X := X) n) =
      Prestack.dgPointsMap (deRhamMap (grassmannianRoot X n)) := by
  refine (ClassicalPrestack.isPullback_classicalPoints _).hom_ext ?_ ?_
  · rw [ClassicalPrestack.dgPointsMap_classicalPoints, Category.assoc,
      classicalPoints_singleRootPoints]
    ext d v
    have h : grassmannianParts k k X n ≫ partChains X (heckeTuple n) =
        classicalPoints _ ≫ nerveMap (RootedGrassmannianPoint.toRooted k k X n) := by
      rw [reassoc_of% Grassmannian.grassmannianParts_point,
        RootedGrassmannianPoint.toHeckeSpace_toChains]
      rfl
    have hcongr : ∀ {m : ℕ} {F G : ComposableArrows (RootedChainPoint.{u, u + 1} k k X) m}
        (_ : F = G) (hF : ∀ i, singleRoot k X (F.obj i)) (hG : ∀ i, singleRoot k X (G.obj i)),
        (singleRoot k X).lift F hF ⋙ singleRootToGerbe k X =
          (singleRoot k X).lift G hG ⋙ singleRootToGerbe k X := by
      rintro m F G rfl hF hG
      rfl
    exact hcongr (ConcreteCategory.congr_hom (NatTrans.congr_app h d) v) _
      fun _ => singleRoot_grassmannianGerbe _
  · rw [Category.assoc, algebra_singleRootPoints, Prestack.dgPointsMap_algebra, grassmannianParts,
      pullback.lift_snd_assoc, pullback.lift_snd]

variable [CharZero k]

/-- **The restriction is the pullback.** -/
theorem grassmannianRestriction_heckeSheaf
    (F : (Prestack.QCoh (squareRootGerbe (baseLine k)).deRham : SSet.{u + 1}) _⦋0⦌) :
    grassmannianRestriction (heckeSheaf X n F) rfl =
      (ClassicalPrestack.dmodPullback (grassmannianRoot X n)).app _ F := by
  refine Subtype.ext (Subtype.ext (Prod.ext ((homVertexEquiv _ _).symm.injective ?_)
    (((vertex_mem_fibre_iff _ _ _).1 (grassmannianRestriction (heckeSheaf X n F) rfl).2).trans
      ((vertex_mem_fibre_iff _ _ _).1 ((ClassicalPrestack.dmodPullback
        (grassmannianRoot X n)).app _ F).2).symm)))
  refine ((homVertexEquiv _ _).symm_apply_apply _).trans (Eq.trans ?_
    (homVertexEquiv_symm_pre_app (Prestack.dgPointsMap (deRhamMap (grassmannianRoot X n))) _).symm)
  rw [← dgPointsMap_grassmannianRoot]
  rfl

end LanglandsStatement

end
