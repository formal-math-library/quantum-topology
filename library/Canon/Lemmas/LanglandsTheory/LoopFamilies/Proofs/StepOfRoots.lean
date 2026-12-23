import Canon.Lemmas.LanglandsTheory.LoopFamilies.Proofs.StepParts
import Canon.Lemmas.LanglandsTheory.LoopFamilies.StepTransfer
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.StepPositions

/-!
# Positions of the steps of chains with roots, read on the chains

The step after the inputs before `i` of a chain of steps with roots over the field has the position
of the point of the Grassmannian that is its `i`-th step.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.

## Main results

* `LanglandsTheory.LoopFamilies.hasStepPosition_of_isStep`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra InfinityCat LanglandsStatement
  LanglandsStatement.FactorisationOperation
open LanglandsTheory.Hecke (topNode IsMapOver)
open LanglandsTheory.UnitAssociative
open LanglandsTheory.Translations (stepsOperation isHecke_stepsOperation precedes_stepsOperation)
open SatakeTheory.PointFibre

namespace LanglandsTheory.LoopFamilies

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} {ht : IsUniformizerAt x t}
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {p : ℕ}

/-- **The step of a chain has the position of its point of the Grassmannian.** -/
theorem hasStepPosition_of_isStep {i : Fin (p + 1)} {Y : RootedChainPoint.{u, u + 1} k H X}
    {G : RootedGrassmannianPoint k H X 0} (h : IsStep i Y G.point)
    (hY : ∀ j, Y.chain.points j = constantPoint x (Y.chain.algebra : Type u))
    (e : Y.chain.algebra ≅ CommAlgCat.of k k) (hop : stepsOperation p = Y.chain.operation)
    {c c' : ChainNode (stepsOperation.{u} p)} (hc : c.inputs = {a : Fin (p + 1) | a < i})
    (hc' : c'.inputs = {a : Fin (p + 1) | a ≤ i}) {l : Λ →+ ℤ} (hl : G.HasPosition P l) :
    HasStepPosition ht P hY e (nodeAt hop c) (nodeAt hop c') l := by
  obtain ⟨Q, S, f, m, g, hf, hm, hg⟩ := h
  obtain ⟨eY, eQ, fo, hfa, fm⟩ := chain_of_isMapOver hf
  obtain ⟨eS, eQ', mo, hma, mm⟩ := chain_of_isMapOver hm
  obtain ⟨eS', eG, go, hga, gm⟩ := chain_of_isMapOver hg
  have : IsIso f.chain.map := fm ▸ (eqToIso hfa).isIso_hom
  have : IsIso m.chain.map := mm ▸ (eqToIso hma).isIso_hom
  have : IsIso g.chain.map := gm ▸ (eqToIso hga).isIso_hom
  have hQh : (colour Q.chain.operation).isHecke = true := isHecke_of_eq eQ.symm rfl
  have hSh : (colour S.chain.operation).isHecke = true := isHecke_of_eq eS.symm rfl
  have hYh : (colour Y.chain.operation).isHecke = true :=
    isHecke_of_eq hop.symm (isHecke_stepsOperation p)
  obtain ⟨⟨hb₁, hl₁⟩, hb₂, hl₂⟩ := below_stepSpan.{u} i
  obtain ⟨hlQ, hs₁, he₁, ht₁⟩ := lift_ends eS eQ' mo hb₁ hl₁ hSh hQh
  obtain ⟨-, hs₂, he₂, ht₂⟩ := lift_ends eS' eG go hb₂ hl₂ hSh G.isHecke
  obtain ⟨hl₀, hs₀, he₀⟩ := lift_stepPart i hc hc'
  have hQ := points_image f.chain hY
  have hS := points_of_image m.chain hlQ hQ
  let eQk : Q.chain.algebra ≅ CommAlgCat.of k k := eqToIso hfa.symm ≪≫ e
  let eSk : S.chain.algebra ≅ CommAlgCat.of k k := eqToIso hma ≪≫ eQk
  let eGk : G.point.chain.algebra ≅ CommAlgCat.of k k := eqToIso hga.symm ≪≫ eSk
  have h₂ : HasStepPosition ht P hS eSk (ChainPoint.startNode hSh) (ChainPoint.endNode hSh) l :=
    hasStepPosition_of_image g.chain ht₂.ge hs₂.ge he₂.ge
      (hasStepPosition_of_hasPosition G (points_image g.chain hS) eGk hl)
  have h₁ : HasStepPosition ht P hQ eQk (ChainPoint.startNode hQh) (ChainPoint.endNode hQh) l :=
    hasStepPosition_image m.chain ht₁ hs₁ he₁ h₂
  have hlf := surjective_transport hop eQ fo hl₀
  have hT : topNode hYh ≤ (topNode hQh).lift f.chain.operation :=
    ⟨Set.subset_univ _, fun j _ _ => (hlf j).imp fun _ hi => ⟨trivial, hi⟩,
      fun _ _ j _ _ => (hlf j).imp fun _ hi => ⟨trivial, hi⟩⟩
  obtain ⟨n₀, n₁⟩ := nodeAt_endNodes eQ rfl hQh
  refine hasStepPosition_of_image f.chain hT ?_ ?_ h₁
  · rw [← n₀]
    exact (lift_transport hop eQ fo hs₀).ge
  · rw [← n₁]
    exact (lift_transport hop eQ fo he₀).ge

end LanglandsTheory.LoopFamilies

end
