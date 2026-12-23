import Canon.Lemmas.InfinityCat.DescendsSmallModel
import Canon.Lemmas.InfinityCat.LeftAnodyneDescent
import Canon.Lemmas.InfinityCat.StronglyInitialContraction
import Canon.Lemmas.InfinityCat.StronglyInitialEquivalence
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.FurtherNotions.ModuleDiagrams.InitialVertex

/-!
# Diagrams of points that determine the sheaves

Quasi-coherent sheaves on a prestack `Y` are the limit of the module categories over all its points,
over any diagram equivalent to it, and over any diagram with an initial vertex whose image is an
initial point: for an affine prestack the identity point is enough.

## Main results

* `FurtherNotions.isEquivalence_diagramRestriction`
* `FurtherNotions.isEquivalence_diagramRestriction_of_isStronglyInitial`
* `FurtherNotions.isEquivalence_diagramRestriction_spec`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat DerivedGeometry
open InfinityCat.MarkedPair (Descends baseAt)

namespace FurtherNotions

variable {k : Type u} [CommRing k] (Y : Prestack k) {K : SSet.{u + 1}} (a : K ⟶ Y.points)

/-- The points of a prestack form a quasicategory. -/
theorem quasicategory_points : Quasicategory Y.points := by
  have := animatedAlgebras.quasicategory k
  have : InnerFibration Y.proj := Y.2.innerFibration
  exact quasicategory_of_innerFibration Y.proj

/-- The point with a dg algebra of a presented simplex is naturally equivalent to its image. -/
theorem areNaturallyEquivalent_presented :
    AreNaturallyEquivalent (presentedSimplex Y a ≫ a)
      (Prestack.diagramPointsMap Y (equivalentPoints.map a) ≫ (Prestack.dgPoints Y).ι ≫
        fst _ _) := by
  have := quasicategory_points Y
  refine ⟨invertibleArrows.cylinder (presentedArrow Y a), ?_, ?_,
    invertibleArrows.isInvertibleTransformation_cylinder _⟩
  · refine (invertibleArrows.cylinder_ev _ 0).trans ?_
    ext m x
    exact x.1.1.2.symm
  · exact invertibleArrows.cylinder_ev _ 1

variable [Algebra ℚ k]

/-- **Equivalent diagrams**: restriction to a diagram equivalent to that of all points is an
equivalence. -/
theorem isEquivalence_diagramRestriction {a : K ⟶ Y.points} (ha : InfinityCat.IsEquivalence a) :
    InfinityCat.IsEquivalence (Prestack.diagramRestriction Y a) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hK : Quasicategory K := ha.1
  have hr := trivialFibrations_presentedSimplex Y a
  have hD := quasicategory_of_trivialFibrations hr
  have h : InfinityCat.IsEquivalence (presentedSimplex Y a) :=
    isEquivalence_of_trivialFibration _ fun n =>
      hr _ (MorphismProperty.monomorphisms.infer_property _)
  rw [Prestack.isEquivalence_diagramRestriction_iff]
  exact MarkedPair.descends_of_isEquivalence (isCoCartesianFamily_moduleFamilyProj k).1 _
    ((SatakeTheory.AnimatedEquivalence.isEquivalence_dgPoints_fst Y).of_comp_right
      ((h.comp ha).of_areNaturallyEquivalent (areNaturallyEquivalent_presented Y a)))

/-- **Initial points**: restriction to a diagram with an initial vertex whose image is an initial
point is an equivalence. -/
theorem isEquivalence_diagramRestriction_of_isStronglyInitial {κ : K _⦋0⦌}
    (hκ : IsStronglyInitial κ) (hy : IsStronglyInitial (a.app _ κ)) :
    InfinityCat.IsEquivalence (Prestack.diagramRestriction Y a) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have := quasicategory_points Y
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  have hr := trivialFibrations_presentedSimplex Y a
  obtain ⟨s, -, hs, -⟩ := exists_section_homotopy_over (presentedSimplex Y a) fun n =>
    hr _ (MorphismProperty.monomorphisms.infer_property _)
  let x := s.app _ κ
  let m := Prestack.diagramPointsMap Y (equivalentPoints.map a)
  have hxκ : (presentedSimplex Y a).app _ x = κ :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hs _) κ
  have hx : IsStronglyInitial x :=
    (isStronglyInitial_app_iff_of_trivialFibration hr x).1 (hxκ.symm ▸ hκ)
  have hw : IsStronglyInitial (m.app _ x) := by
    obtain ⟨e, he⟩ := (areNaturallyEquivalent_presented Y a).exists_edge x
    obtain ⟨I⟩ := he.nonempty_invStruct
    refine (SatakeTheory.AnimatedEquivalence.isEquivalence_dgPoints_fst Y).isStronglyInitial_of_app
      (IsStronglyInitial.of_invStruct ?_ I)
    exact (congrArg (fun z => IsStronglyInitial (a.app _ z)) hxκ).mpr hy
  rw [Prestack.isEquivalence_diagramRestriction_iff]
  refine Descends.of_comp_right (r' := SSet.yonedaEquiv.symm x)
    (MarkedPair.descends_of_leftAnodyne hq hx.leftAnodyne _) ?_
  rw [yonedaEquiv_symm_comp]
  exact MarkedPair.descends_of_leftAnodyne hq hw.leftAnodyne _

/-- **Affine prestacks**: restriction from `Spec A` to its identity point is an equivalence. -/
theorem isEquivalence_diagramRestriction_spec (A : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) :
    InfinityCat.IsEquivalence (Prestack.diagramRestriction (Prestack.Spec A)
      (SSet.const (X := (Δ[0] : SSet.{u + 1})) (Prestack.Spec.identityPoint A))) := by
  have := animatedAlgebras.quasicategory k
  refine isEquivalence_diagramRestriction_of_isStronglyInitial _ _
    (κ := stdSimplex.obj₀Equiv.symm 0)
    (fun n σ _ => ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩) ?_
  · rw [const_app_zero]
    exact HomInitial.isStronglyInitial_identity _

end FurtherNotions
