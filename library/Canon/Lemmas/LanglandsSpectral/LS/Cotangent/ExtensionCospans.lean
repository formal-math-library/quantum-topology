import Canon.Lemmas.InfinityCat.CoherentFunctorDiagram
import Canon.Lemmas.InfinityCat.LeftSectionsUnion
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DeformationFamilies
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.LinearDeformations

/-!
# Deformations and pullback squares of modules

Over a constant base a left fibration is local along the inclusion of a cospan in a square, so
deformations take a square of modules to a pullback as soon as the prestack takes the square of
extensions to one.

## Main results

* `LanglandsSpectral.isWeakEquivalence_precomp_cospanShape_const`.
* `LanglandsSpectral.isLocalAlong_deformationsOver_square`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry
open DerivedGeometry.CotangentSpacePoint (pointVertex)

noncomputable section

namespace LanglandsSpectral

variable {B X : SSet.{u}} [Quasicategory B] {q : X ⟶ B}

/-- Over a constant base a restriction between diagrams with initial vertices joined by an edge is
a weak equivalence. -/
theorem isWeakEquivalence_precomp_const (hq : leftFibrations q) {A C : SSet.{u}} (g : A ⟶ C)
    (b : B _⦋0⦌) {v' : A _⦋0⦌} {v : C _⦋0⦌}
    (ha' : leftAnodyne (SSet.const v' : (Δ[0] : SSet.{u}) ⟶ A))
    (ha : leftAnodyne (SSet.const v : (Δ[0] : SSet.{u}) ⟶ C)) (c : Edge v (g.app _ v'))
    {p : C ⟶ B} (hb : p = SSet.const b) {p' : A ⟶ B} (hp : g ≫ p = p') :
    HigherCat.IsWeakEquivalence (mapOver.precomp g hp q) := by
  subst hb hp
  refine HigherCat.IsWeakEquivalence.of_comp_right (mapOver.isWeakEquivalence_evalTo hq
    (rfl : (g ≫ SSet.const b).app _ v' = _) ha') ?_
  have hv : (SSet.const b : C ⟶ B).app _ (g.app _ v') = (g ≫ SSet.const b).app _ v' := rfl
  have h := mapOver.isWeakEquivalence_evalTo_of_isInvertibleEdge hq hv c ha
    (InfinityCat.isInvertibleEdge_of_edge_eq (f := Edge.id b)
      (by rw [Edge.map_edge]; simp [SSet.const]
          exact congrArg (fun m => B.map m b) (congrArg Quiver.Hom.op
            (SimplexCategory.isTerminalZero.hom_ext _ _)))
      (InfinityCat.isInvertibleEdge_id b))
  have e := mapOver.precomp_evalTo q g (rfl : g ≫ SSet.const b = _) rfl hv rfl
  exact e.symm ▸ h

/-- **Over a constant base the maps out of a square are the maps out of its cospan.** -/
theorem isWeakEquivalence_precomp_cospanShape_const {B X : SSet.{u + 1}} [Quasicategory B]
    {q : X ⟶ B} (hq : leftFibrations q) (b : B _⦋0⦌) :
    HigherCat.IsWeakEquivalence (mapOver.precomp cospanShape.{u}
      (SSet.comp_const cospanShape b) q) := by
  obtain ⟨⟨vl, hvl, al⟩, ⟨vr, hvr, ar⟩, vo, hvo, ao⟩ := exists_leg_vertices.{u + 1}
  let d : nerve (AsSmall.{u + 1} WalkingCospan) ⟶ B := SSet.const b
  let f := nerve.edgeMk
    ((AsSmall.up : WalkingCospan ⥤ AsSmall.{u + 1} WalkingCospan).map WalkingCospan.Hom.inr)
  have hf : f.edge ∈ (rightLeg.{u + 1}).obj (op ⦋1⦌) :=
    (mem_objectSubcomplex_iff _).2 fun i => by fin_cases i <;> nofun
  have hmeet : HigherCat.IsWeakEquivalence (mapOver.precomp
      (Subcomplex.homOfLE (inf_le_right : leftLeg.{u + 1} ⊓ rightLeg ≤ _))
      (by rw [← Category.assoc, Subcomplex.homOfLE_ι] :
        _ ≫ rightLeg.ι ≫ d = (leftLeg.{u + 1} ⊓ rightLeg).ι ≫ d) q) := by
    refine isWeakEquivalence_precomp_const hq _ b ao ar ?_ (SSet.comp_const _ _) _
    exact Edge.mk ⟨f.edge, hf⟩ (Subtype.ext (f.src_eq.trans hvr.symm))
      (Subtype.ext (f.tgt_eq.trans hvo.symm))
  have hleg := mapOver.isWeakEquivalence_precomp_union q d hq leftLeg_sup_rightLeg _ hmeet
  refine HigherCat.IsWeakEquivalence.of_comp_right hleg ?_
  rw [mapOver.precomp_precomp]
  refine isWeakEquivalence_precomp_const hq _ b al
    (CategoryTheory.leftAnodyne_const_asSmall WithInitial.starInitial) ?_ rfl _
  exact (nerve.edgeMk (AsSmall.up.map (WithInitial.homTo WalkingCospan.left))).ofEq rfl
    (congrArg (cospanShape.app (op ⦋0⦌)) hvl).symm

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k} {Y : Prestack k} {σ : Y.points _⦋0⦌}

/-- **Deformations take a square of modules to a pullback when the prestack does so for the square
of extensions.** -/
theorem isLocalAlong_deformationsOver_square (hσ : Y.proj.app _ σ = pointVertex K)
    (S : WithInitial WalkingCospan ⥤ SimplicialObject (ModuleCat.{u} K))
    (hY : IsLocalAlong (Over.homMk cospanShape rfl :
      Over.mk (cospanShape ≫ moduleDiagram S ≫ extensionsDiagram K) ⟶
        Over.mk (moduleDiagram S ≫ extensionsDiagram K)) Y.obj) :
    IsLocalAlong (Over.homMk cospanShape rfl :
      Over.mk (cospanShape ≫ moduleDiagram S) ⟶ Over.mk (moduleDiagram S))
        (deformationsOver K Y σ) :=
  have := animatedAlgebras.quasicategory k
  isLocalAlong_deformationsOver_of_extensions (moduleDiagram S) hσ cospanShape hY
    (isWeakEquivalence_precomp_cospanShape_const Y.property (constantPoint K))

end LanglandsSpectral

end
