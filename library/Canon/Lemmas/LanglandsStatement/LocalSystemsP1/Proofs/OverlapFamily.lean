import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingStackOfEquivalence
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ChartExtension
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ProjectiveLineCharts
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.Proofs.DeRhamFinitePoints

/-!
# The family of local systems on the overlap of the charts

On the overlap of the two charts of the projective line the coordinate is a unit, so the universal
connection gives a family of local systems on the overlap parametrised by the stack quotient of
the Lie algebra, trivial along the origin.  This is the family along which local systems on the
two charts are glued.

## Main results

* `LanglandsStatement.ProjectiveLine.exists_overlapFamily`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry InfinityCat Simplicial Opposite

noncomputable section

namespace LanglandsStatement.ProjectiveLine

variable (k : Type u) [Field k]

/-- The structure map of the overlap is separated and locally of finite type. -/
theorem isSeparated_and_locallyOfFiniteType_overlap :
    IsSeparated (pullback (chartIncl k 0) (chartIncl k 1)).hom ∧
      LocallyOfFiniteType (pullback (chartIncl k 0) (chartIncl k 1)).hom := by
  have : LocallyOfFiniteType (chartLine k).hom := by
    refine (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2 ?_
    exact (RingHom.finiteType_algebraMap (A := k) (B := MvPolynomial (Fin 1) k)).2 inferInstance
  have : IsSeparated (chartLine k).hom :=
    inferInstanceAs (IsSeparated (Spec.map _))
  have sq := ((IsPullback.of_hasPullback (chartIncl k 0) (chartIncl k 1)).map
    (Over.forget _)).flip
  have : IsOpenImmersion (pullback.fst (chartIncl k 0) (chartIncl k 1)).left :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq (isOpenImmersion_chartIncl k 1)
  rw [← Over.w (pullback.fst (chartIncl k 0) (chartIncl k 1))]
  exact ⟨inferInstance, inferInstance⟩

variable [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- **The family on the overlap.** It is trivial along the origin, and on the points of `[g/G]` it
is the universal connection along the coordinate. -/
theorem exists_overlapFamily {BG Q : Prestack k}
    (η : (ClassicalPrestack.classifying (affineGroupFunctor k H)).animatedPoints ⟶ BG.obj)
    (η' : (adjointQuotient k H).animatedPoints ⟶ Q.obj) (z : BG.obj ⟶ Q.obj)
    (hη : IsClassifyingStack k H η) (hη' : SSet.IsUniversalMapTo IsDerivedStack η')
    (hz : AreNaturallyEquivalentOver Q.obj.hom (η ≫ z).left
      (ClassicalPrestack.animatedPointsMap (adjointQuotientZero k H) ≫ η').left) :
    let U := pullback (chartIncl k 0) (chartIncl k 1)
    ∃ (Ψ : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k)
      (hΨ : animatedAlgebras.ofAlgebraFunctor k ≫ animatedAlgebras.reducedPiZero k = nerveMap Ψ)
      (e : Ψ ≅ CommAlgCat.nilradicalReduction k)
      (c : Q.obj ⟶ mappingFibration (schemeDeRham U).obj BG.obj),
      AreNaturallyEquivalentOver BG.obj.hom
        (pullback.map BG.obj.hom (schemeDeRham U).obj.hom (localSystems U BG).obj.hom
            (schemeDeRham U).obj.hom (z ≫ c).left (𝟙 _) (𝟙 _)
            ((Category.comp_id _).trans (Over.w (z ≫ c)).symm) (by simp) ≫
          (universalLocalSystem U BG).left)
        (pullback.fst BG.obj.hom (schemeDeRham U).obj.hom) ∧
      AreNaturallyEquivalentOver BG.obj.hom (mappingFibration.uncurry (η' ≫ c)).left
        (chartConnection (Functor.whiskerRight e.hom
          ((Scheme.schemePoints (CommRingCat.of k)).obj U) ≫ overlapUnit k) hΨ ≫ η).left := by
  intro U
  have hE := isEquivalence_toAnimated k
  obtain ⟨_, _⟩ := isSeparated_and_locallyOfFiniteType_overlap k
  obtain ⟨Ψ, hΨ, ⟨e⟩⟩ := exists_reducedPiZero_functor k
  let F := (Scheme.schemePoints (CommRingCat.of k)).obj U
  let fg : ObjectProperty (CommAlgCat.{u} k) := fun B => Algebra.FiniteType k B
  let j := nerveMap fg.ι ≫ animatedAlgebras.ofAlgebraFunctor k
  let i : Over.mk (Prestack.restrictedPoints.base (schemeDeRham U) j ≫ j) ⟶
      (ClassicalPrestack.ofFunctor F).deRham.obj :=
    Over.homMk (Prestack.restrictedPoints.point (schemeDeRham U) j)
      (Prestack.restrictedPoints.point_proj (schemeDeRham U) j)
  obtain ⟨c, hc, hconn⟩ := exists_chartFamily (Functor.whiskerRight e.hom F ≫ overlapUnit k) hΨ hE η η' z
    hη hη' hz (fun Y hY ↦ isDerivedStack_mappingFibration_of_isEquivalence hE hY hη.2.1) i
    (fun V hV ↦ (isUniversalMapTo_restrictedPoints_schemeDeRham hE U).2.2 V hV trivial)
    (fun d ↦ ⟨(nerveEquiv ((Prestack.restrictedPoints.base (schemeDeRham U) j).app (op ⦋0⦌) d)).obj,
      congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌))
        (ComposableArrows.ext₀ rfl)⟩)
  exact ⟨Ψ, hΨ, e, c, hc, hconn⟩

end LanglandsStatement.ProjectiveLine
