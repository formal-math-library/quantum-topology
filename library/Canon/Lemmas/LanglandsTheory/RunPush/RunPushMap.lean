import Canon.Lemmas.LanglandsSpectral.HK.RunLattices
import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.ParamChange
import Canon.Lemmas.LanglandsTheory.RunPush.SectionsBaseChange
import Canon.Lemmas.LanglandsSpectral.HK.RunPush.DiscQuotientChange
import Canon.Lemmas.LanglandsSpectral.HK.RunPush.PushAgreeing

/-!
# Pullback of the relative determinant of a run along a morphism of chains on discs

A morphism of chains takes the disc of a run of the whole onto the disc of the run of the part
over it, modulo the powers of the ideals of the graphs by extension of scalars, and takes agreeing
pairs to agreeing pairs.  So every element of the relative determinant has exactly one pullback,
semilinearly, and the pullbacks span.

## Main results

* `LanglandsTheory.isParamChange_pushSections`
* `LanglandsTheory.exists_runPushMap`, `LanglandsTheory.isRunPushed_iff_family`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
open LanglandsStatement.ChainPoint LanglandsStatement.RankedDet HopfAlgebra

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {A B : ChainPoint.{u, w} X (hopfGroup k H)} (g : ChainPoint.Hom A B)
  {L : Set (FactorisationOperation.Label A.operation)}
  {L' : Set (FactorisationOperation.Label B.operation)}
  (hL : L = FactorisationOperation.labelMap g.operation '' L')
  {m m' : ChainNode A.operation} {n n' : ChainNode B.operation}
  (h : ChainNode.AgreesOff m m' L) (h' : ChainNode.AgreesOff n n' L')
  (hb : m.around L ≤ (n.around L').lift g.operation)
  (ha : m'.around L ≤ (n'.around L').lift g.operation)

include hH hL h h' hb ha in
/-- **The sections around the labels change their parameters along a morphism of chains.** -/
theorem isParamChange_pushSections :
    letI := g.map.hom.toRingHom.toAlgebra
    IsParamChange (PuncturedDiscData.functionsFunctor.map (pushDiscHom g (L := L) (L' := L') hb.1)).hom.toRingHom
      (pushSections g hb) (pushSections g ha) (A.graphsSumIdeal L) (B.graphsSumIdeal L')
      (A.agreeing h) (B.agreeing h') := by
  let _ := g.map.hom.toRingHom.toAlgebra
  have hcov : ∀ p ∈ (A.discOn L).points,
      testHom (pushDiscHom g (L := L) (L' := L') hb.1).map ≫ p ∈ (B.discOn L').points :=
    testHom_comp_mem_points g hL
  have hA := eq_zero_of_mem_agreeing hH A h
  have hB := eq_zero_of_mem_agreeing hH B h'
  exact
    { map_algebraMap := fun r => PuncturedDiscData.functionsFunctor_baseHom (pushDiscHom g (L := L) (L' := L') hb.1) r
      exists_pow_le := exists_pow_graphsFunctionsIdeal_le (pushDiscHom g (L := L) (L' := L') hb.1) hcov
      exists_quotient_change := fun e => exists_quotient_change_functions (pushDiscHom g (L := L) (L' := L') hb.1)
        (discOn_punctured A) (discOn_punctured B) hcov e
      isBaseChangeMap₀ := isBaseChangeMap_pullback (f := pushDiscHom g (L := L) (L' := L') hb.1) (pushTorsor g hb)
      isBaseChangeMap₁ := isBaseChangeMap_pullback (f := pushDiscHom g (L := L) (L' := L') hb.1) (pushTorsor g ha)
      mem := fun p hp => push_mem_agreeing g hL hb ha hp
      injective₀ := hA.1
      injective₁ := hA.2
      injective₀' := hB.1
      injective₁' := hB.2
      directed := exists_stage_le_agreeing hH A h
      directed' := exists_stage_le_agreeing hH B h' }

include hH in
/-- **The relative determinant of a run pulls back** along a morphism of chains, by a semilinear
map whose values span. -/
theorem exists_runPushMap {D : RootSet A.operation} {D' : RootSet B.operation}
    (hD : RootSet.IsComap g.operation D D') :
    ∃ p : A.RunDet D →ₛₗ[g.map.hom.toRingHom] B.RunDet D',
      Submodule.span B.algebra (Set.range p) = ⊤ ∧
        ∀ a b, ChainPoint.IsRunPushed g hD a b ↔ b = p a :=
  RelativeDet.exists_pushMap (isParamChange_pushSections hH g (labels_eq_image hD)
      D.agreesOff_before_after D'.agreesOff_before_after hD.before_le_lift hD.after_le_lift)
    (GraphUnion.graphsSumIdeal_le A _) (GraphUnion.exists_graphsUnionIdeal_pow_le A _)
    (GraphUnion.exists_graphsUnionIdeal_pow_le B _)
    (exists_stage_le_lattice hH A D.agreesOff_before_after)
    (exists_stage_le_lattice hH B D'.agreesOff_before_after)
    (nonempty_stage_agreeing hH A D.agreesOff_before_after)

include hH in
/-- Pullback of the relative determinant of a run is read off at the stages of one rank. -/
theorem isRunPushed_iff_family {D : RootSet A.operation} {D' : RootSet B.operation}
    (hD : RootSet.IsComap g.operation D D') (a : A.RunDet D) (b : B.RunDet D') :
    ChainPoint.IsRunPushed g hD a b ↔
      RankedDet.IsPushedBy (pushBefore g hD) (pushAfter g hD) (RunDet.family a) (RunDet.family b) :=
  (nonempty_stage_agreeing hH A D.agreesOff_before_after).elim fun s =>
    RelativeDet.isPushedBy_iff_ranked (isParamChange_pushSections hH g (labels_eq_image hD)
        D.agreesOff_before_after D'.agreesOff_before_after hD.before_le_lift hD.after_le_lift)
      (GraphUnion.graphsSumIdeal_le A _) (GraphUnion.exists_graphsUnionIdeal_pow_le A _)
      (GraphUnion.exists_graphsUnionIdeal_pow_le B _)
      (exists_stage_le_lattice hH A D.agreesOff_before_after) s a b

end LanglandsTheory
