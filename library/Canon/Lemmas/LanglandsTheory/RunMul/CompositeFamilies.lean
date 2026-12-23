import Canon.Lemmas.LanglandsTheory.RunMul.RunComposite
import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.CompositeFamilies

/-!
# Composites of relative determinants of runs at the stages of one rank

The relative determinants of the parts of a split run compose at the stages of one rank: an element
is composed of two exactly when the maps at these stages are composites after extension to the disc
of the whole run.

## Main results

* `LanglandsTheory.RunMul.isRunComposite_iff_family`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
open LanglandsStatement.ChainPoint HopfAlgebra
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.RunMul

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {P : ChainPoint.{u, w} X (hopfGroup k H)} {D₁ D₂ D₃ : RootSet P.operation}
  (h : RootSet.IsSplit D₁ D₂ D₃)

include hH in
/-- **Composites are composites at the stages of one rank.** -/
theorem isRunComposite_iff_family {a₁ : P.RunDet D₁} {a₂ : P.RunDet D₂} {a₃ : P.RunDet D₃} :
    P.IsRunComposite h a₁ a₂ a₃ ↔
      P.IsFamilyComposite h (RunDet.family a₁) (RunDet.family a₂) (RunDet.family a₃) :=
  RelativeDet.isComposite_iff_ranked (isComposable_agreeing hH P h.agreesOff_before_middle
      h.agreesOff_middle_after D₃.agreesOff_before_after)
    (isStageRestriction_sectionsRestrict hH P h.labels_left h.agreesOff_before_middle
      D₁.agreesOff_before_after h.before_le_left h.middle_le_left fun _ ha _ =>
        mem_labels_left h ha)
    (isStageRestriction_sectionsRestrict hH P h.labels_right h.agreesOff_middle_after
      D₂.agreesOff_before_after h.middle_le_right h.after_le_right fun _ ha _ =>
        mem_labels_right h ha)
    (GraphUnion.exists_graphsUnionIdeal_pow_le P _) (GraphUnion.exists_graphsUnionIdeal_pow_le P _)
    (GraphUnion.exists_graphsUnionIdeal_pow_le P _)
    (exists_stage_le_lattice hH P h.agreesOff_before_middle)
    (exists_stage_le_lattice hH P h.agreesOff_middle_after)
    (exists_stage_le_lattice hH P D₃.agreesOff_before_after)
    (exists_isDiscExtension hH P h.labels_left h.agreesOff_before_middle D₁.agreesOff_before_after
      h.before_le_left h.middle_le_left fun _ ha _ => mem_labels_left h ha)
    (exists_isDiscExtension hH P h.labels_right h.agreesOff_middle_after D₂.agreesOff_before_after
      h.middle_le_right h.after_le_right fun _ ha _ => mem_labels_right h ha)

end LanglandsTheory.RunMul
