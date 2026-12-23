/-
Maps out of the overlap that lead to the family at the origin.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.PuncturedReduction
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.UniversalPushedFamily

/-!
# Maps out of the overlap leading to the origin

Let `c` be a family on the de Rham overlap that is the universal connection at the points of
`[g/G]`, and `f : A → T` a surjection with kernel of square zero.  At the origin over `T` its
sections are the constant family; so a map out of the overlap at `A` that leads to it is in the
component of the value of `c` at a point whose vector is killed by `f`.

## Main results

* `LanglandsStatement.ProjectiveLine.π₀_mk_pushedSections_universal`
* `LanglandsStatement.ProjectiveLine.mem_reached_overlap_of_transports`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Simplicial MonoidalCategory CartesianMonoidalCategory
open Opposite InfinityCat InfinityCat.mappingFibration InfinityCat.LeftLocalization
open DerivedGeometry DerivedGeometry.DeRhamLine DerivedGeometry.DeRhamLine.LinePoint
open DerivedGeometry.TorsorValues DerivedGeometry.ClassicalPrestack
open HigherCat (reached)
open SSet (edgeClass overFibreMap)
open scoped TensorProduct

noncomputable section

namespace LanglandsStatement.ProjectiveLine

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]

attribute [local instance] algebraRatOf

variable {Ψ : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k} (e : Ψ ≅ CommAlgCat.nilradicalReduction k)
  (hΨ : animatedAlgebras.ofAlgebraFunctor k ≫ animatedAlgebras.reducedPiZero k = nerveMap Ψ)
  {BG Q : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
  (η' : (adjointQuotient k H).animatedPoints ⟶ Q.obj)
  {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
  (hψη : AreNaturallyEquivalentOver BG.obj.hom
    (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left)
  (c : Q.obj ⟶ mappingFibration
    (ClassicalPrestack.ofFunctor (overlapPoints (k := k))).deRham.obj BG.obj)
  (hc : AreNaturallyEquivalentOver BG.obj.hom (uncurry (η' ≫ c)).left
    (chartConnection (overlapUnitOf e) hΨ ≫ η).left)

include hψη hc in
/-- **The sections of `c` at a small vector** are the torsors of the universal connection at its
pushes. -/
theorem π₀_mk_pushedSections_universal {A : CommAlgCat.{u} k} {T : Type u} [CommRing T]
    [Algebra k T] {f : A →ₐ[k] T} (a : SmallVectors H f) :
    SSet.π₀.mk ((pointsFamily A (adjointActedFunctor k H) η' ≫ overFibreMap c _ ≫
        pushedSections (isReducedCoordinate_overlap k) e A hΨ BG.obj).app _
          (nerveEquiv.symm a.obj)) =
      SSet.π₀.mk ((toMapOver (chartValues (isReducedCoordinate_overlap k) e A) ψ).app (op ⦋0⦌)
        (nerveEquiv.symm
          ((curried (universalTorsors_forget (H := H) e f)).obj (upSmall.{u}.obj a)))) := by
  obtain ⟨h, K, hK₀, hK₁, hK, hh⟩ :=
    exists_homotopy_pushedUniversal (η' := η') e hΨ hψη c hc A
  refine (π₀_mk_pushedSections (isReducedCoordinate_overlap k) e hΨ A (adjointActedFunctor k H) η'
    c K hK₀ hK₁ hK _).trans ?_
  refine (congrArg (fun t ↦ SSet.π₀.mk (h.app (op ⦋0⦌) t))
    (nerveMap_app_mk₀ (smallVectorsIncl H f) a).symm).trans ?_
  refine (congrArg SSet.π₀.mk (ConcreteCategory.congr_hom (NatTrans.congr_app (hh f) (op ⦋0⦌))
    (nerveEquiv.symm a))).trans ?_
  exact congrArg (fun t ↦ SSet.π₀.mk
    ((toMapOver (chartValues (isReducedCoordinate_overlap k) e A) ψ).app (op ⦋0⦌) t))
    (ComposableArrows.ext₀ rfl)

include hψη hc in
/-- At the origin the sections of `c` are the constant family. -/
theorem π₀_mk_pushedSections_origin (T : CommAlgCat.{u} k) :
    SSet.π₀.mk ((pushedSections (isReducedCoordinate_overlap k) e T hΨ BG.obj).app _
        ((overFibreMap c _).app _ ((pointsFamily T (adjointActedFunctor k H) η').app _
          (nerveEquiv.symm (⟨(1 : (pointReduction k H T).ker)⟩ :
            ActedFunctor.PointsOver (adjointActedFunctor k H) T))))) =
      SSet.π₀.mk ((familyPoints (isReducedCoordinate_overlap k) e T ψ).app _
        (nerveEquiv.symm (TorsorFamily.constant H T puncturedFinitePoints))) := by
  let o : SmallVectors H (AlgHom.id k T) :=
    ⟨⟨(1 : (pointReduction k H T).ker)⟩,
      (congrArg _ (form_tangentVector_one (k := k) (H := H) (R := T))).trans (map_zero _)⟩
  refine (π₀_mk_pushedSections_universal e hΨ η' hψη c hc o).trans ?_
  obtain ⟨α⟩ := nonempty_hom_universalFamily_one (k := k) (H := H) (A := T)
  obtain ⟨g⟩ := nonempty_hom_curried_universal (H := H) e o
  refine (SSet.π₀.sound ((nerve.edgeMk g).map (toMapOver (chartValues
    (isReducedCoordinate_overlap k) e T) ψ))).symm.trans ?_
  refine (π₀_mk_familyPoints (isReducedCoordinate_overlap k) e T
    (TorsorFamily.constant H T puncturedFinitePoints)).symm ▸ ?_
  exact SSet.π₀.sound ((nerve.edgeMk ((TorsorFamily.toSmallSection H T puncturedFinitePoints).map
    α)).map (toMapOver (chartValues (isReducedCoordinate_overlap k) e T) ψ))

include hψη hc in
/-- **A map out of the overlap that leads to the origin comes from a small vector.** -/
theorem mem_reached_overlap_of_transports [Algebra.Smooth k H]
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    {A T : CommAlgCat.{u} k} (φ : A ⟶ T) (hsurj : Function.Surjective φ.hom)
    (hsq : ∀ x y, φ.hom x = 0 → φ.hom y = 0 → x * y = 0)
    (hps : HigherCat.IsWeakEquivalence
      (pushedSections (isReducedCoordinate_overlap k) e A hΨ BG.obj))
    {y : (pullback (mappingFibration
        (ClassicalPrestack.ofFunctor (overlapPoints (k := k))).deRham.obj BG.obj).hom
      (SSet.const (X := Δ[0])
        ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))) _⦋0⦌}
    (hy : Transports (edgeClass (discreteEdge φ)) y
      ((overFibreMap c _).app _ ((pointsFamily T (adjointActedFunctor k H) η').app _
        (nerveEquiv.symm (⟨(1 : (pointReduction k H T).ker)⟩ :
          ActedFunctor.PointsOver (adjointActedFunctor k H) T))))) :
    y ∈ reached ((nerveMap (smallVectorsIncl H φ.hom) ≫
      pointsFamily A (adjointActedFunctor k H) η') ≫ overFibreMap c _) := by
  obtain ⟨a, ha⟩ := exists_smallVector_of_transports e hΨ hψ φ hsurj hsq hy
    (π₀_mk_pushedSections_origin e hΨ η' hψη c hc T)
  refine ⟨nerveEquiv.symm a, hps.bijective_mapπ₀.1 ?_⟩
  refine (SSet.mapπ₀_mk _ _).trans (Eq.trans ?_ (SSet.mapπ₀_mk _ _).symm)
  refine Eq.trans ?_ ha.symm
  refine Eq.trans ?_ (π₀_mk_pushedSections_universal e hΨ η' hψη c hc a)
  exact congrArg (fun t ↦ SSet.π₀.mk ((pointsFamily A (adjointActedFunctor k H) η' ≫
      overFibreMap c _ ≫ pushedSections (isReducedCoordinate_overlap k) e A hΨ BG.obj).app _ t))
    (nerveMap_app_mk₀ (smallVectorsIncl H φ.hom) a)

end LanglandsStatement.ProjectiveLine

end
