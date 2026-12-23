import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.IdleChains
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.UnitImageChains
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.StepCuts

/-!
# The steps on trivial modifications are trivial

When the modification of a chain on the curve is trivial, the bundles at the two cuts of a chain
on the disc to which it maps agree.  So two steps, each the chain of one colour of a trivial
modification, have a trivial first step.

See more: Gaitsgory's outline for GL(2), on spherical units.

## Main results

* `LanglandsTheory.UnitLocus.cutsExtend_of_hasTrivialModification`
* `LanglandsTheory.HeckeAction.firstStepExtends_of_trivialModification`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory ClassicalLanglands InfinityCat
  LanglandsStatement LanglandsSpectral LanglandsStatement.HeckeActionOperad
  LanglandsStatement.FactorisationOperation
open LanglandsTheory.Hecke (IsMapOver topNode le_topNode)
open LanglandsTheory.Translations (stepsOperation)
open LanglandsTheory.UnitAssociative (IsStep FirstStepExtends)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **The bundles at the cuts agree on the disc when they agree on the curve.** -/
theorem UnitLocus.cutsExtend_of_hasTrivialModification
    {A : GlobalChain.{u, u + 1} X (hopfGroup k H)} (hA : UnitLocus.HasTrivialModification A)
    {B : ColourChain.{u, u + 1} X (hopfGroup k H)} (v : CrossChain A B)
    (hB : (colour B.chain.operation).isHecke = true)
    (h₀ : v.operation.lift (B.node ((ChainPoint.startNode hB).around Set.univ)) =
      (GlobalCut.start A.operation).1)
    (h₁ : v.operation.lift (B.node ((ChainPoint.endNode hB).around Set.univ)) =
      (UnitLocus.endCut A.operation).1)
    (h₂ : v.operation.lift (B.node ((ChainPoint.startNode hB).offPoints Set.univ)) = wholeNode _) :
    UnitLocus.CutsExtend B.chain (ChainPoint.startNode hB) (ChainPoint.endNode hB) := by
  let m₀ : ChainNode B.chain.operation := (ChainPoint.startNode hB).around Set.univ
  let m₁ : ChainNode B.chain.operation := (ChainPoint.endNode hB).around Set.univ
  let m : ChainNode B.chain.operation := (ChainPoint.startNode hB).offPoints Set.univ
  have le₀ : m₀ ≤ m := ChainNode.around_le_offPoints _ _
  have le₁ : m₁ ≤ m := ChainNode.AgreesOff.around_le fun _ _ _ _ _ => trivial
  have hle₀ : v.operation.lift (B.node m₀) ≤ v.operation.lift (B.node m) :=
    h₀ ▸ h₂ ▸ le_wholeNode _
  have hle₁ : v.operation.lift (B.node m₁) ≤ v.operation.lift (B.node m) :=
    h₁ ▸ h₂ ▸ le_wholeNode _
  have hc₁ : (v.operation.lift (B.node m₁)).punctured = ∅ := h₁ ▸ (UnitLocus.endCut _).2
  have hcut : UnitLocus.CutsAgree A hle₀ hle₁ hc₁ := by
    have conv : ∀ {a₀ a₁ au : GlobalNode A.operation} (_ : a₀ = (GlobalCut.start A.operation).1)
        (_ : a₁ = (UnitLocus.endCut A.operation).1) (_ : au = wholeNode A.operation) (p₀ : a₀ ≤ au)
        (p₁ : a₁ ≤ au) (q₁ : a₁.punctured = ∅), UnitLocus.CutsAgree A p₀ p₁ q₁ := by
      rintro _ _ _ rfl rfl rfl _ _ _
      exact hA
    exact conv h₀ h₁ h₂ hle₀ hle₁ hc₁
  obtain ⟨d, hd⟩ := UnitLocus.exists_discHom B.chain.points (n₀ := m₀) (n₁ := m₁) rfl rfl
  have hn : UnitLocus.NodesAgree B.chain le₀ le₁ d :=
    UnitLocus.nodesAgree_of_cutsAgree v Set.univ_nonempty le₀ le₁ hle₀ hle₁ hc₁ d hd hcut
  obtain ⟨T, hT⟩ := UnitLocus.exists_finset_nodesAgree B.chain (n₀ := m₀) (n₁ := m₁) (m := m) le₀
    le₁ rfl rfl rfl
  have hsub : Set.univ ⊆ labelMap (𝟙 B.chain.operation) '' Set.univ :=
    fun j _ => ⟨j, trivial, labelMap_id j⟩
  have h0 := (hT B.chain (𝟙 B.chain) le₀ le₁ d hd (ChainNode.lift_id _).ge (ChainNode.lift_id _).ge
    (ChainNode.lift_id _).ge rfl rfl rfl hsub).1 hn
  exact ⟨d, hd, (hT B.chain (𝟙 B.chain) (le_topNode hB _ ∅) (le_topNode hB _ ∅) d hd
    (ChainNode.lift_id _).ge (ChainNode.lift_id _).ge
    ((le_topNode hB (ChainPoint.startNode hB) Set.univ).trans (ChainNode.lift_id _).ge)
    rfl rfl rfl hsub).2 h0⟩

namespace HeckeAction

variable {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}

/-- **Two steps on a trivial modification have a trivial first step.** -/
theorem firstStepExtends_of_trivialModification (z : DroppedChain χ hχ)
    {C : RootedChainPoint.{u, u + 1} k H X}
    (hC : C.chain.operation = ColourOperation.toFactorisation.obj (colourIdentity.{u} 0))
    (m : (trivialModification χ hχ 0).obj ((toForgetChain χ hχ 0).obj z) ⟶
      Collage.right (.inl ⟨colourIdentity.{u} 0, C, hC⟩))
    (hm : IsMapOver (HeckeChain.toBase χ hχ)
      ((unitInsertion.{u + 1} 0).toBaseOperation.map (unitSingle.{u + 1} 0).longToInsert) m)
    {Y : RootedChainPoint.{u, u + 1} k H X} (h : IsStep (p := 1) 0 Y C)
    (e : stepsOperation.{u} 1 = Y.chain.operation) : FirstStepExtends Y.chain e := by
  have hCh : (colour C.chain.operation).isHecke = true := LoopFamilies.isHecke_of_eq hC rfl
  refine UnitAssociative.firstStepExtends_of_cutsExtend hCh ?_ h e
  obtain ⟨ha, hb, hA', hp⟩ := hm
  obtain ⟨A₀ | P₀, ez⟩ := z
  swap
  · exact (false_of_right ez).elim
  rcases hMA : (trivialModification χ hχ 0).obj ((toForgetChain χ hχ 0).obj ⟨.left A₀, ez⟩) with
    A | P
  · obtain ⟨x, hx⟩ := exists_crossChain χ hχ m hMA rfl
    have hop : A.chain.operation = UnitLocus.actingOperation 0 := by
      have := ha
      rw [hMA] at this
      exact operation_eq_of_toOperationObj this
    have hx' : HEq x.operation (toColourOperation.{u} 0) :=
      hx.symm.trans ((heq_of_eq (congrArg Prod.fst hp)).trans
        (((conj_eqToHom_iff_heq' _ _ ha hb.symm).1 rfl).trans
          (InsertionData.operationHom_heq rfl rfl _ _ HEq.rfl HEq.rfl)))
    obtain ⟨h₀, h₁, h₂⟩ := lift_toColourOperation 0 x hop rfl hx' hCh
    exact UnitLocus.cutsExtend_of_hasTrivialModification
      (hasTrivialModification_modifiedObj 0 χ hχ
        (a := ⟨_, .left A₀, ez⟩) hMA) x hCh h₀ h₁ h₂
  · cases hMA

end HeckeAction

end LanglandsTheory

end
