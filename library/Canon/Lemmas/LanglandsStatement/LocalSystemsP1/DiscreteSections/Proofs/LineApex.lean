/-
The trivial family on the line over an infinitesimal extension.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.FamilyReduction
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.Proofs.LineLoops

/-!
# The trivial family on the line over an infinitesimal extension

Let `φ : R' → R` be a surjection with kernel of square zero.  A map out of the line at `R'` that
leads to the component of the trivial family at `R` is in that of the trivial family at `R'`, as a
family of torsors on the line with constant reduction is constant.

## Main results

* `LanglandsStatement.ProjectiveLine.mem_reached_line_of_transports`
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open AlgebraicGeometry InfinityCat InfinityCat.mappingFibration InfinityCat.LeftLocalization
open DerivedGeometry DerivedGeometry.DeRhamLine DerivedGeometry.DeRhamLine.LinePoint
open DerivedGeometry.TorsorValues DerivedGeometry.ClassicalPrestack
open HigherCat (reached)
open SSet (leftFibrations overFibreMap edgeClass)

noncomputable section

namespace LanglandsStatement.ProjectiveLine

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]

attribute [local instance] algebraRatOf

omit [CharZero k] in
/-- The sections of the trivial family at a point over `A` are the constant family. -/
theorem π₀_mk_pushedSections_constant {E : ObjectProperty (LinePoint k)}
    {F : CommAlgCat.{u} k ⥤ Type u} {c : ∀ R : CommAlgCat.{u} k, F.obj R → R}
    (hc : IsReducedCoordinate E F c) {Ψ : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k}
    (e : Ψ ≅ CommAlgCat.nilradicalReduction k)
    (hΨ : animatedAlgebras.ofAlgebraFunctor k ≫ animatedAlgebras.reducedPiZero k = nerveMap Ψ)
    {BG : Prestack k} (η : classifyingPoints k H ⟶ BG.obj)
    {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
    (hψη : AreNaturallyEquivalentOver BG.obj.hom
      (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left)
    (f : BG.obj ⟶ mappingFibration (ClassicalPrestack.ofFunctor F).deRham.obj BG.obj)
    (hf : (uncurry f).left = pullback.fst _ _) (A : CommAlgCat.{u} k)
    {x : (pullback BG.obj.hom (SSet.const (X := Δ[0])
      ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))) _⦋0⦌}
    (hx : x ∈ reached (pointsFamily A (ActedFunctor.point (affineGroupFunctor k H)) η)) :
    SSet.π₀.mk ((pushedSections hc e A hΨ BG.obj).app _ ((overFibreMap f _).app _ x)) =
      SSet.π₀.mk ((familyPoints hc e A ψ).app _
        (nerveEquiv.symm (TorsorFamily.constant H A E))) := by
  obtain ⟨v, hv⟩ := hx
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective v
  refine (congrArg (fun t ↦ SSet.mapπ₀ (pushedSections hc e A hΨ BG.obj)
    (SSet.mapπ₀ (overFibreMap f _) t)) hv.symm).trans ?_
  refine (π₀_mk_pushedSections_trivialFamily hc e hΨ A η hψη f hf a).trans ?_
  obtain ⟨g⟩ := nonempty_hom_curried_constant (H := H) hc e A (upSmall.{u}.obj a)
  refine (π₀_mk_familyPoints hc e A (TorsorFamily.constant H A E)).symm ▸ ?_
  exact (SSet.π₀.sound ((nerve.edgeMk g).map (toMapOver (chartValues hc e A) ψ))).symm

/-- **A map out of the line that leads to the trivial family is a trivial family.** -/
theorem mem_reached_line_of_transports [Algebra.Smooth k H]
    (hT : InfinityCat.IsEquivalence (toAnimated k)) {BG : Prestack k}
    (η : classifyingPoints k H ⟶ BG.obj)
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
    (hf : (uncurry f).left = pullback.fst _ _) {R' R : CommAlgCat.{u} k} (φ : R' ⟶ R)
    (hsurj : Function.Surjective φ.hom) (hsq : ∀ x y, φ.hom x = 0 → φ.hom y = 0 → x * y = 0)
    {x₀ : (pullback BG.obj.hom (SSet.const (X := Δ[0])
      ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R)))) _⦋0⦌}
    (hx₀ : x₀ ∈ reached (pointsFamily R (ActedFunctor.point (affineGroupFunctor k H)) η))
    {y : (pullback (mappingFibration (schemeDeRham (chartLine k)).obj BG.obj).hom
      (SSet.const (X := Δ[0])
        ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R')))) _⦋0⦌}
    (hy : Transports (edgeClass (discreteEdge φ)) y ((overFibreMap f _).app _ x₀)) :
    y ∈ reached (pointsFamily R' (ActedFunctor.point (affineGroupFunctor k H)) η ≫
      overFibreMap f _) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨Ψ, hΨ, ⟨e⟩⟩ := exists_reducedPiZero_functor k
  have : LocallyOfFiniteType (chartLine k).hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
      ((RingHom.finiteType_algebraMap (A := k) (B := MvPolynomial (Fin 1) k)).2 inferInstance)
  have : IsSeparated (chartLine k).hom := inferInstanceAs (IsSeparated (Spec.map _))
  let hc := isReducedCoordinate_chartLine k
  have hps : ∀ A : CommAlgCat.{u} k,
      HigherCat.IsWeakEquivalence (pushedSections hc e A hΨ BG.obj) := fun A ↦
    isWeakEquivalence_pushedSections hc e A hΨ BG.obj hT BG.property
      (isLocalAlong_pointsMap hc e hΨ (leftFibrations_hom BG.property)
        ((isUniversalMapTo_restrictedPoints_schemeDeRham hT (chartLine k)).2.2 _
          (leftFibrations_hom BG.property) trivial))
  obtain ⟨S', hS⟩ := (isWeakEquivalence_familyPoints hc e R' ψ hψ).bijective_mapπ₀.2
    (SSet.π₀.mk ((pushedSections hc e R' hΨ BG.obj).app _ y))
  obtain ⟨S₀, rfl⟩ := SSet.π₀.mk_surjective S'
  obtain ⟨S, rfl⟩ := nerveEquiv.symm.surjective S₀
  replace hS := ((SSet.mapπ₀_mk _ _).symm.trans hS).symm
  obtain ⟨r⟩ := exists_baseMap_of_transports hc e hΨ φ hψ hy hS
    (π₀_mk_pushedSections_constant hc e hΨ η hψη f hf R hx₀)
  obtain ⟨i⟩ := TorsorFamily.nonempty_iso_constant_line hsurj hsq r
  let pt : (nerve (ActedFunctor.PointsOver
      (ActedFunctor.point (affineGroupFunctor k H)) R')) _⦋0⦌ :=
    nerveEquiv.symm (⟨PUnit.unit⟩ :
      ActedFunctor.PointsOver (ActedFunctor.point (affineGroupFunctor k H)) R')
  refine ⟨pt, (hps R').bijective_mapπ₀.1 ?_⟩
  refine (SSet.mapπ₀_mk _ _).trans (Eq.trans ?_ (SSet.mapπ₀_mk _ _).symm)
  refine Eq.trans ?_ hS.symm
  refine Eq.trans ?_ (SSet.π₀.sound ((nerve.edgeMk i.inv).map (familyPoints hc e R' ψ)))
  exact π₀_mk_pushedSections_constant hc e hΨ η hψη f hf R' (HigherCat.app_mem_reached _ pt)

end LanglandsStatement.ProjectiveLine

end
