import Canon.Lemmas.LanglandsTheory.Family.Proofs.LocalUniversalEdges
import Canon.Lemmas.LanglandsTheory.Hecke.CrossRoots.Fibrations
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.EquivalenceTransport
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.KeptColours
import Canon.Lemmas.LanglandsTheory.UnitAssociative.OneStepMove
import Canon.Lemmas.LanglandsTheory.UnitAssociative.StepOperations

/-!
# Outputs with one input

At an output of an operator with one input the part at the start has the nodes and runs of that at
the end, so for a reductive group pullback along the transports between them is an equivalence and
the move of a universal value there is a quasi-isomorphism at a single input.  Of three steps the
last is alone under the second output when the first two are joined, and the first under the first
output when the last two are.

## Main results

* `LanglandsTheory.isEquivalence_pullFunctor_of_uniqueInputs`
* `LanglandsTheory.isQuasiIsoAt_moveEdge_of_uniqueInputs`,
  `LanglandsTheory.isCoCartesianEdge_moveEdge_of_uniqueInputs`
* `LanglandsTheory.UnitAssociative.eq_of_joinFirst_eq_one`,
  `LanglandsTheory.UnitAssociative.eq_of_joinLast_eq_zero`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory SSet InfinityCat DerivedGeometry DerivedGeometry.Koszul
  ClassicalLanglands LanglandsStatement LanglandsSpectral
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))}

/-- The part at the start of an output with one input has the nodes and runs of that at the
end. -/
theorem isBijectivePart_pushHom {σ : ComposableArrows FactorisationOperad.{u + 1} 1}
    {r : Fin (FactorisationOperad.toFinPtd.obj (σ.obj 1)).card}
    (h : ∀ p q, positionMap FactorisationOperad.toFinPtd
          (σ.map (homOfLE (Fin.zero_le 1))) p = some r →
        positionMap FactorisationOperad.toFinPtd
          (σ.map (homOfLE (Fin.zero_le 1))) q = some r → p = q) :
    Hecke.IsBijectivePart ((SubOperation.toOperation σ).map (pushHom r)) := by
  refine Hecke.isBijectivePart_of_uniqueInputs _ (σ.map_id 1) fun x hx p q hp hq => ?_
  have hg : σ.map (homOfLE (le_refl (1 : Fin 2))) = 𝟙 _ := σ.map_id 1
  have hxr : x = r := by
    have hx' : positionMap FactorisationOperad.toFinPtd
        (σ.map (homOfLE (le_refl (1 : Fin 2)))) x = some r := hx
    rw [hg, positionMap_id] at hx'
    exact Option.some_injective _ hx'
  exact h p q (hp.trans (congrArg some hxr)) (hq.trans (congrArg some hxr))

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
  [IsSmoothProjectiveCurve X.hom] (hH : HopfAlgebra.IsReductive k H)
  {σ : ComposableArrows FactorisationOperad.{u + 1} 1}
  {r : Fin (FactorisationOperad.toFinPtd.obj (σ.obj 1)).card}
  (h : ∀ p q, positionMap FactorisationOperad.toFinPtd
        (σ.map (homOfLE (Fin.zero_le 1))) p = some r →
      positionMap FactorisationOperad.toFinPtd
        (σ.map (homOfLE (Fin.zero_le 1))) q = some r → p = q)

include hH h in
/-- **Pullback along the transports of an output with one input is an equivalence.** -/
theorem isEquivalence_pullFunctor_of_uniqueInputs
    (T : PartTransport
      (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X)
      (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (pushHom r)) :
    (T.pullFunctor (moduleFamilyProj k)).IsEquivalence := by
  obtain ⟨hL, -⟩ := leftFibrations_chains (X := X) hH
  have hW : SSet.leftFibrations (lift (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) :=
    (CartesianMonoidalCategory.hom_ext _ _ (lift_fst _ _) (lift_snd _ _) :
      lift (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X) =
        (automorphicPoints k H X).hom) ▸ MorphismProperty.of_isPullback
          (P := leftHornInclusions.rlp) (IsPullback.of_hasPullback _ _).flip hL
  exact Hecke.isEquivalence_pullFunctor_of_fibre (exists_isHomLift_of_leftFibrations hL)
    (existsUnique_factor_of_leftFibrations hL) (isPullback_localChains k H X) hW
    (fun R _ => Hecke.isEquivalence_fiber_rootedTransport_of_isBijectivePart
      (invertible_runDet_chainPoint hH) (fun {_ _} f {_ _} e => exists_runPushMap hH f e)
      (fun P _ _ _ e => RunMul.exists_runCompositeMap hH P e)
      (fun {_ _} f {_ _ _ _ _ _} h₁ h₂ h₃ e e' {_ _ _ _ _ _} =>
        isRunComposite_of_isRunPushed hH f h₁ h₂ h₃ e e')
      (exists_isHomLift_of_leftFibrations hL) (existsUnique_factor_of_leftFibrations hL)
      (isBijectivePart_pushHom h) R) T

include hH h in
/-- **The move at an output with one input of a universal value is a quasi-isomorphism.** -/
theorem isQuasiIsoAt_moveEdge_of_uniqueInputs
    {s : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) σ ⟶ moduleFamily k}
    (hs : IsCorrespondenceSection
      (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X)
      (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k) σ s)
    (hu : IsUniversalValue hs (pushHom r) (𝟙 _))
    (a : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
    (ha : (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X).app _ a =
      ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj
        (partAtLevel FactorisationOperad.toFinPtd σ (le_refl 0) (Fin.zero_le 1) r)))
    {p j} (hp : fibre (levelEdgeMap
      ((moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1) r a ha).map s)).indexHom j = {p}) :
    ((levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1) r a ha).map s)).maps
      j).IsQuasiIsoAt p :=
  isQuasiIsoAt_moveEdge_of_isUniversalValue hs a ha hu
    (isEquivalence_pullFunctor_of_uniqueInputs hH h) hp

include hH h in
/-- **The move at an output with one input of a universal value is coCartesian.** -/
theorem isCoCartesianEdge_moveEdge_of_uniqueInputs
    {s : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) σ ⟶ moduleFamily k}
    (hs : IsCorrespondenceSection
      (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X)
      (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k) σ s)
    (hu : IsUniversalValue hs (pushHom r) (𝟙 _))
    (a : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
    (ha : (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X).app _ a =
      ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj
        (partAtLevel FactorisationOperad.toFinPtd σ (le_refl 0) (Fin.zero_le 1) r))) :
    IsCoCartesianEdge (moduleFamilyProj k)
      ((moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1) r a ha).map s).edge :=
  isCoCartesianEdge_moveEdge_of_isUniversalValue hs a ha hu
    (isEquivalence_pullFunctor_of_uniqueInputs hH h)

namespace UnitAssociative

/-- With the first two of three steps joined, the last is alone under the second output. -/
theorem eq_of_joinFirst_eq_one : ∀ p q : Fin 3, joinFirst p = 1 → joinFirst q = 1 → p = q := by
  decide

/-- With the last two of three steps joined, the first is alone under the first output. -/
theorem eq_of_joinLast_eq_zero : ∀ p q : Fin 3, joinLast p = 0 → joinLast q = 0 → p = q := by
  decide

end UnitAssociative

end LanglandsTheory

end
