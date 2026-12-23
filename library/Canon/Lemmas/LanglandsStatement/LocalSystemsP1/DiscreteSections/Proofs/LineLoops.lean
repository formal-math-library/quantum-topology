/-
The trivial family on the line at ordinary algebras.
-/
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.TorsorSlice
import Canon.Lemmas.InfinityCat.FibreTransportsEquivalence
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ChartConnection
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.LineConstants
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.Proofs.DeRhamFinitePoints

/-!
# Loops at the trivial torsor of the trivial family on the line

Over an ordinary algebra a map from `BG` to the local systems on the affine line whose adjunct is
the projection is a weak equivalence from the component of the trivial torsor to that of its image.
In particular it is one on loops at each point that comes from an arrow out of the trivial torsor.

## Main results

* `LanglandsStatement.ProjectiveLine.isWeakEquivalence_restrictFull_line`
* `LanglandsStatement.ProjectiveLine.isWeakEquivalence_pathsMap_line`
* `DerivedGeometry.app_mem_reached_slice_torsorVertex`
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open AlgebraicGeometry InfinityCat InfinityCat.mappingFibration InfinityCat.LeftLocalization
open DerivedGeometry DerivedGeometry.DeRhamLine DerivedGeometry.DeRhamLine.LinePoint
open DerivedGeometry.TorsorValues
open HigherCat (restrictFull liftFull reached pathsMap)
open SSet (leftFibrations overFibreMap)

noncomputable section

namespace DerivedGeometry

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {S : Over (animatedAlgebras k : SSet.{u + 1})} (η : classifyingPoints k H ⟶ S)

/-- **Arrows out of the trivial torsor over an algebra end in its component.** -/
theorem app_mem_reached_slice_torsorVertex (hS : leftFibrations S.hom)
    (hk : IsStronglyInitial ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k k))))
    (A : CommAlgCat.{u} k)
    (t : (pullback (sliceEnd (torsorVertex H η) ≫ S.hom)
      (SSet.const (X := Δ[0])
        ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))) _⦋0⦌) :
    (overFibreMap (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
        Over.mk (sliceEnd (torsorVertex H η) ≫ S.hom) ⟶ S) _).app _ t ∈
      reached (pointsFamily A (ActedFunctor.point (affineGroupFunctor k H)) η) := by
  let v := (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm A)
  let P := pullback (sliceEnd (torsorVertex H η) ≫ S.hom) (SSet.const (X := Δ[0]) v)
  let w : (slice (torsorVertex H η)) _⦋0⦌ :=
    (torsorSlice H η).app _ (nerveEquiv.symm (⟨A, (1 : (affineGroupFunctor k H).obj A)⟩ :
      Translation k H))
  have hw : (sliceEnd (torsorVertex H η)).app _ w =
      η.left.app (op ⦋0⦌) (nerveEquiv.symm (Translation.torsor A : TrivialTorsors k H)) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (torsorSlice_sliceEnd H η) _) _).trans
      (congrArg (η.left.app _) (nerveMap_app_mk₀ _ _))
  have hwv : (sliceEnd (torsorVertex H η) ≫ S.hom).app _ w = v :=
    (congrArg (S.hom.app _) hw).trans
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) _) _).trans
        (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app _) (nerveMap_app_mk₀ _ _)))
  let t₀ : P _⦋0⦌ := SSet.yonedaEquiv (pullback.lift (SSet.const w) (𝟙 _)
    ((SSet.const_comp _ _).trans ((congrArg (fun z ↦ SSet.const z) hwv).trans
      (Category.id_comp _).symm)))
  have hP : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
      (pullback.snd (sliceEnd (torsorVertex H η) ≫ S.hom) (SSet.const (X := Δ[0]) v)) :=
    MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u + 1}).rlp)
      (IsPullback.of_hasPullback _ _) (rlp_slice_torsorVertex H η hS hk)
  obtain ⟨ε⟩ := SSet.KanHomotopy.nonempty_edge_of_rlp _ hP (e₀ := t₀) (e₁ := t)
    ((SSet.Edge.id _).ofEq rfl
      (SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)))
  refine ⟨nerveEquiv.symm (⟨PUnit.unit⟩ :
    ActedFunctor.PointsOver (ActedFunctor.point (affineGroupFunctor k H)) A), ?_⟩
  refine Eq.trans ?_ (SSet.π₀.sound (ε.map (overFibreMap (Over.homMk (sliceEnd (torsorVertex H η))
    rfl : Over.mk (sliceEnd (torsorVertex H η) ≫ S.hom) ⟶ S) _)))
  refine congrArg SSet.π₀.mk (SSet.yonedaEquiv.symm.injective (pullback.hom_ext ?_
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)))
  rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
  refine congrArg SSet.yonedaEquiv.symm ?_
  have hg : pointsFamily A (ActedFunctor.point (affineGroupFunctor k H)) η ≫ pullback.fst _ _ =
      nerveMap (ActedFunctor.PointsOver.incl _ A) ≫ η.left := pullback.lift_fst _ _ _
  refine ((ConcreteCategory.congr_hom (NatTrans.congr_app hg _) _).trans
    ?_ : _ = (sliceEnd (torsorVertex H η)).app _ w).trans ?_
  · exact (congrArg (η.left.app (op ⦋0⦌)) (nerveMap_app_mk₀
      (ActedFunctor.PointsOver.incl (ActedFunctor.point (affineGroupFunctor k H)) A)
      ⟨PUnit.unit⟩)).trans hw.symm
  have ht₀ : (pullback.fst (sliceEnd (torsorVertex H η) ≫ S.hom)
      (SSet.const (X := Δ[0]) v)).app _ t₀ = w :=
    (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (pullback.lift_fst _ _ _)).trans (SSet.yonedaEquiv_const w))
  have hm : overFibreMap (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
      Over.mk (sliceEnd (torsorVertex H η) ≫ S.hom) ⟶ S) v ≫ pullback.fst _ _ =
        pullback.fst _ _ ≫ sliceEnd (torsorVertex H η) := pullback.lift_fst _ _ _
  refine ((ConcreteCategory.congr_hom (NatTrans.congr_app hm (op ⦋0⦌)) t₀).trans ?_).symm
  exact congrArg ((sliceEnd (torsorVertex H η)).app (op ⦋0⦌)) ht₀

end DerivedGeometry

namespace LanglandsStatement.ProjectiveLine

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]

attribute [local instance] algebraRatOf

/-- **The trivial family on the line at an algebra.** -/
theorem isWeakEquivalence_restrictFull_line (hT : InfinityCat.IsEquivalence (toAnimated k))
    {BG : Prestack k} (η : classifyingPoints k H ⟶ BG.obj)
    {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    (hψη : AreNaturallyEquivalentOver BG.obj.hom
      (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left)
    (f : BG.obj ⟶ mappingFibration (schemeDeRham (chartLine k)).obj BG.obj)
    (hf : (uncurry f).left = pullback.fst _ _) (A : CommAlgCat.{u} k) :
    HigherCat.IsWeakEquivalence (restrictFull (overFibreMap f _)
      (HigherCat.app_mem_reached_comp
        (pointsFamily A (ActedFunctor.point (affineGroupFunctor k H)) η)
        (overFibreMap f
          ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A))))) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨Ψ, hΨ, ⟨e⟩⟩ := exists_reducedPiZero_functor k
  have : LocallyOfFiniteType (chartLine k).hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
      ((RingHom.finiteType_algebraMap (A := k) (B := MvPolynomial (Fin 1) k)).2 inferInstance)
  have : IsSeparated (chartLine k).hom := inferInstanceAs (IsSeparated (Spec.map _))
  have := full_curried_line (H := H) e A
  have := faithful_curried_line (H := H) e A
  refine isWeakEquivalence_restrictFull_trivialFamily (isReducedCoordinate_chartLine k) e hΨ A η hψ
    hψη f hf ?_
  refine isWeakEquivalence_pushedSections (isReducedCoordinate_chartLine k) e A hΨ BG.obj hT
    BG.property ?_
  exact isLocalAlong_pointsMap (isReducedCoordinate_chartLine k) e hΨ
    (leftFibrations_hom BG.property)
    ((isUniversalMapTo_restrictedPoints_schemeDeRham hT (chartLine k)).2.2 _
      (leftFibrations_hom BG.property) trivial)

/-- **Loops of the trivial family on the line** at the trivial torsor. -/
theorem isWeakEquivalence_pathsMap_line (hT : InfinityCat.IsEquivalence (toAnimated k))
    {BG : Prestack k} (η : classifyingPoints k H ⟶ BG.obj)
    {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    (hψη : AreNaturallyEquivalentOver BG.obj.hom
      (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left)
    (f : BG.obj ⟶ mappingFibration (schemeDeRham (chartLine k)).obj BG.obj)
    (hf : (uncurry f).left = pullback.fst _ _) (A : CommAlgCat.{u} k)
    {x : (pullback BG.obj.hom (SSet.const (X := Δ[0])
      ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))) _⦋0⦌}
    (hx : x ∈ reached (pointsFamily A (ActedFunctor.point (affineGroupFunctor k H)) η)) :
    HigherCat.IsWeakEquivalence
      (pathsMap (overFibreMap f _) (SSet.const (X := Δ[0]) x) (SSet.const (X := Δ[0]) x)) := by
  have := animatedAlgebras.quasicategory k
  have := kanComplex_fibre_of_leftFibration BG.property
    ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A))
  have := kanComplex_fibre_of_leftFibration
    (leftFibrations_hom (N := (schemeDeRham (chartLine k)).obj) BG.property)
    ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A))
  exact HigherCat.isWeakEquivalence_pathsMap_of_restrictFull
    (isWeakEquivalence_restrictFull_line hT η hψ hψη f hf A) hx

end LanglandsStatement.ProjectiveLine

end
