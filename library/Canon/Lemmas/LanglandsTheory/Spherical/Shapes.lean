import Canon.Lemmas.LanglandsTheory.RunPush.RunPushMap
import Canon.Lemmas.LanglandsTheory.Spherical.RootMaps
import Canon.Lemmas.LanglandsTheory.Spherical.SamePosition
import Canon.Lemmas.LanglandsTheory.Spherical.Values

/-!
# Shapes of positions over any algebras

A section whose move has the shape of a position pulls back to one along a morphism of points.  Two
points of one shape over local algebras with square units, at label points that correspond along a
map of the algebras, have a morphism of chains with roots over the map, so a sheaf on the local
Hecke space has values vanishing in the same degrees at them.

## Main results

* `LanglandsTheory.hasPositionShape_of_hom`: shapes pass along morphisms;
* `LanglandsTheory.exists_rootedHom_of_hasPositionShape`: morphisms of chains with roots;
* `LanglandsTheory.valueVanishes_grassmannianRestriction_of_hasPositionShape`: equal vanishing.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite DerivedGeometry InfinityCat
  ClassicalLanglands LanglandsStatement CartesianMonoidalCategory
open scoped MonObj

namespace LanglandsTheory

open LanglandsStatement.FactorisationOperation

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {l : Λ →+ ℤ}

/-- **The shape of a position passes along morphisms of points.** -/
theorem hasPositionShape_of_hom [IsProper X.hom] {A B : RootedGrassmannianPoint k H X 0} (f : A ⟶ B)
    (h : HasPositionShape A P l) : HasPositionShape B P l := by
  obtain ⟨s, hs, a, ϖ, v, hϖ, hv, hb⟩ := h
  obtain ⟨s', hs', hb'⟩ := exists_isMove_push hb f
  obtain ⟨-, e₁, -⟩ := lift_nodes_of_eqToHom (A.operation_eq.trans B.operation_eq.symm)
    f.operation_eq A.isHecke B.isHecke
  let d := ChainPoint.nodeDiscHom f.hom.chain e₁.ge
  refine ⟨s', hs', functionsTestHom X d ≫ a,
    (PuncturedDiscData.isSubtuple (offPush f)).discMap.hom ϖ,
    Units.map (PuncturedDiscData.functionsFunctor.map (offPush f)).hom.toRingHom.toMonoidHom v,
    fun i => ?_, ?_, ?_⟩
  · obtain ⟨p, hp, hpi⟩ := (offPush f).exists_eq i.1 i.2
    rw [← (PuncturedDiscData.isSubtuple (offPush f)).map_pointDiscIdeal
      (i := ⟨p, hp⟩) (j := i) hpi, hϖ, Ideal.map_span, Set.image_singleton]
  · refine (congrArg (fun w => (PuncturedDiscData.functionsFunctor.map (offPush f)).hom w)
      hv).trans ?_
    exact congrArg (fun g => g.hom ϖ)
      (ΓSpecIso_inv_appLE (PuncturedDiscData.isSubtuple (offPush f)).discMap
        (PuncturedDiscData.puncturedAt_le (offPush f)))
  · rw [← cocharacterPoint_comp]
    have hj : functionsTestHom X (offPush f) ≫ functionsTestHom X A.offHom =
        functionsTestHom X B.offHom ≫ functionsTestHom X d := by
      refine (ChainPoint.functionsTestHom_comp A.offHom (offPush f) (A.offHom ≫ offPush f)
        rfl).trans (ChainPoint.functionsTestHom_comp d B.offHom (A.offHom ≫ offPush f) ?_).symm
      change (𝟙 _ ≫ f.hom.chain.map) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ f.hom.chain.map
      simp
    rw [MonObj.comp_mul, ← Category.assoc, hj, Category.assoc] at hb'
    exact hb'

variable [IsSmoothProjectiveCurve X.hom] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]

/-- **Points of one shape have chains with roots related by a morphism** over any map of local
algebras with square units that takes the label point to the label point. -/
theorem exists_rootedHom_of_hasPositionShape (hH : HopfAlgebra.IsReductive k H)
    {A B : RootedGrassmannianPoint k H X 0} [IsLocalRing A.point.chain.algebra]
    [IsLocalRing B.point.chain.algebra]
    (hsq : ∀ c : B.point.chain.algebra, IsUnit c → IsSquare c)
    (g : A.point.chain.algebra ⟶ B.point.chain.algebra)
    (hp : ∀ i, B.point.chain.points i = testHom g ≫ A.point.chain.points
      (labelMap (eqToHom (A.operation_eq.trans B.operation_eq.symm)) i))
    (hA : HasPositionShape A P l) (hB : HasPositionShape B P l) :
    ∃ φ : A.point ⟶ B.point,
      (RootedChainPoint.Hom.chain φ).operation =
          eqToHom (A.operation_eq.trans B.operation_eq.symm) ∧
        (RootedChainPoint.Hom.chain φ).map = g := by
  obtain ⟨f, ho, hg⟩ := exists_chainHom_of_hasPositionShape P l g hp hA hB
  obtain ⟨φ, rfl⟩ := exists_rootedHom_of_chainHom f hsq fun h => exists_runPushMap hH f h
  exact ⟨φ, ho, hg⟩

/-- **At points of one shape over one algebraically closed field with one label point the values of
a sheaf vanish in the same degrees**, one direction. -/
theorem valueVanishes_grassmannianRestriction_of_hasPositionShape
    (hH : HopfAlgebra.IsReductive k H) (M : (localHeckeSheaves k H X) _⦋0⦌)
    (hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0)))
    {y y' : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
      SSet.{u + 1}) _⦋0⦌}
    (halg : (Prestack.dgPoints.algebra _).app _ y = (Prestack.dgPoints.algebra _).app _ y')
    {a b : (grassmannianGerbe k H X 0).obj} (ha : deRhamPointObject _ y = a)
    (hb : deRhamPointObject _ y' = b)
    (g : a.obj.point.chain.algebra ⟶ b.obj.point.chain.algebra)
    (hg : ∃ hR : a.obj.point.chain.algebra = b.obj.point.chain.algebra, g = eqToHom hR)
    [IsLocalRing a.obj.point.chain.algebra] [IsLocalRing b.obj.point.chain.algebra]
    (hsq : ∀ c : b.obj.point.chain.algebra, IsUnit c → IsSquare c)
    (hp : ∀ i, b.obj.point.chain.points i = testHom g ≫ a.obj.point.chain.points
      (labelMap (eqToHom (a.obj.operation_eq.trans b.obj.operation_eq.symm)) i))
    (hy : HasPositionShape ({ a.obj with } : RootedGrassmannianPoint k H X 0) P l)
    (hy' : HasPositionShape ({ b.obj with } : RootedGrassmannianPoint k H X 0) P l)
    {j : ℤ} (h : ValueVanishes _ (grassmannianRestriction M hM) y j) :
    ValueVanishes _ (grassmannianRestriction M hM) y' j := by
  obtain ⟨φ, ho, hm⟩ : ∃ φ : a.obj.point ⟶ b.obj.point,
      (RootedChainPoint.Hom.chain φ).operation =
          eqToHom (a.obj.operation_eq.trans b.obj.operation_eq.symm) ∧
        (RootedChainPoint.Hom.chain φ).map = g :=
    exists_rootedHom_of_hasPositionShape hH (A := ({ a.obj with } : RootedGrassmannianPoint k H X 0))
      (B := ({ b.obj with } : RootedGrassmannianPoint k H X 0)) hsq g hp hy hy'
  subst ha hb
  obtain ⟨hR, rfl⟩ := hg
  exact valueVanishes_grassmannianRestriction_of_hom M hM halg φ
    (h₀ := Prod.ext ((deRhamPointObject _ y).obj.operation_eq.trans
      (deRhamPointObject _ y').obj.operation_eq.symm) hR)
    (Prod.ext (by rw [eqToHom_fst]; exact ho) (by rw [eqToHom_snd]; exact hm)) h

end LanglandsTheory

end
