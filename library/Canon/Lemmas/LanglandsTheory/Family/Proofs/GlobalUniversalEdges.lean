import Canon.Lemmas.LanglandsTheory.Family.GlobalFromUniversalValues
import Canon.Lemmas.LanglandsTheory.Family.LeftFibrationNerve
import Canon.Lemmas.LanglandsTheory.Family.Proofs.DGPointPushes

/-!
# Edges with universal values of the sheaves on the global spaces

When the chains on the curve form a left fibration and transport of chains along the push of each
output is universally left adjointable on de Rham prestacks, every object over the start of an
operator has an edge over it with universal values at all outputs.

## Main results

* `LanglandsTheory.isPullback_globalChains`: the points over animated algebras are the chains over
  the reduced algebras.
* `LanglandsTheory.exists_edge_isUniversalGlobalEdge`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet
  LanglandsSpectral

noncomputable section

namespace LanglandsTheory

/-- Chains in a product with a category with small morphisms are pairs of chains. -/
theorem heckeOperationChains_lift {k : Type u} [Field k] {C : Type (u + 1)} [Category.{u} C]
    (q : C ⥤ HeckeOperationWithAlgebra k) :
    lift (smallNerveMap (q ⋙ CategoryTheory.Prod.fst _ _))
        (nerveMap (q ⋙ CategoryTheory.Prod.snd _ _)) ≫ heckeOperationChains = nerveMap q :=
  rfl

/-- Pairs of chains are determined by the chain in the product. -/
theorem mono_heckeOperationChains (k : Type u) [Field k] :
    Mono (heckeOperationChains (k := k)) := by
  rw [NatTrans.mono_iff_mono_app]
  refine fun d => (mono_iff_injective _).2 fun x y h => ?_
  exact Prod.ext (congrArg (fun z : ComposableArrows (HeckeOperationWithAlgebra k) _ =>
    z ⋙ CategoryTheory.Prod.fst _ _) h) (congrArg
      (fun z : ComposableArrows (HeckeOperationWithAlgebra k) _ =>
        z ⋙ CategoryTheory.Prod.snd _ _) h)

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

/-- The points of the global spaces over operations and animated algebras are the chains over the
operations and the reduced algebras. -/
theorem isPullback_globalChains :
    IsPullback (globalAutomorphicPoints.toChains χ hχ)
      (lift (globalAutomorphicPoints.toOperation χ hχ) (globalAutomorphicPoints.toAlgebras χ hχ))
      (lift (smallNerveMap (HeckeChain.toBase χ hχ ⋙ CategoryTheory.Prod.fst _ _))
        (nerveMap (HeckeChain.toBase χ hχ ⋙ CategoryTheory.Prod.snd _ _)))
      (nerve HeckeOperation.{u} ◁ animatedAlgebras.reducedPiZero k) := by
  have := mono_heckeOperationChains k
  have e : lift (globalAutomorphicPoints.toOperation χ hχ)
      (globalAutomorphicPoints.toAlgebras χ hχ) = (globalAutomorphicPoints χ hχ).hom :=
    CartesianMonoidalCategory.hom_ext _ _ (lift_fst _ _) (lift_snd _ _)
  rw [e]
  refine IsPullback.mk' ((cancel_mono (heckeOperationChains (k := k))).1 ?_)
    (fun T φ φ' h₁ h₂ => pullback.hom_ext h₂ h₁) fun T a b h =>
      ⟨pullback.lift b a ?_, pullback.lift_snd _ _ _, pullback.lift_fst _ _ _⟩
  · simp only [Category.assoc, heckeOperationChains_lift]
    exact pullback.condition.symm
  · exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ heckeOperationChains (k := k)) h.symm)).trans
      ((Category.assoc _ _ _).trans (congrArg (a ≫ ·) (heckeOperationChains_lift _)))

variable [CharZero k]

/-- **Edges with universal values over every operator**, from universal left adjointability of
transport of chains along the pushes of the outputs. -/
theorem exists_edge_isUniversalGlobalEdge
    (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    (hU : ∀ (σ : ComposableArrows HeckeActionOperad.{u + 1} 1)
      (c : Fin (HeckeActionOperad.toFinPtd.obj (σ.obj 1)).card),
      Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
        (operationTransport (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG)
          (existsUnique_factor_of_leftFibrations hG)
          ((SubOperation.toOperation σ).map (pushHom c)))))
    (x : (globalHeckeSheaves χ hχ) _⦋0⦌) (f : (nerve HeckeActionOperad.{u + 1}) _⦋1⦌)
    (hf : (nerve HeckeActionOperad.{u + 1}).δ 1 f = (globalProjection χ hχ).app _ x) :
    ∃ e, (globalHeckeSheaves χ hχ).δ 1 e = x ∧ (globalProjection χ hχ).app _ e = f ∧
      IsUniversalGlobalEdge χ hχ e := by
  have := quasicategory_dgAlgebra k
  have hp : IsCoCartesianFibration (moduleFamilyProj k) :=
    isCoCartesianFibration_moduleFamilyProj k
  have hW := leftFibrations_globalOperations χ hχ hG
  have hWa : SSet.leftFibrations (lift (globalAutomorphicPoints.toOperation χ hχ)
      (globalAutomorphicPoints.toAlgebras χ hχ)) :=
    (CartesianMonoidalCategory.hom_ext _ _ (lift_fst _ _) (lift_snd _ _) :
      lift (globalAutomorphicPoints.toOperation χ hχ) (globalAutomorphicPoints.toAlgebras χ hχ) =
        (globalAutomorphicPoints χ hχ).hom) ▸ MorphismProperty.of_isPullback
          (P := leftHornInclusions.rlp) (IsPullback.of_hasPullback _ _).flip hG
  obtain ⟨s, hs, h₁, hu⟩ := exists_edge_isUniversalValue hp hW
    (hasPartitionExtensions_moduleFamilyProj k)
    (hasUniversalPushes_of_transports (exists_isHomLift_of_leftFibrations hG)
      (existsUnique_factor_of_leftFibrations hG) (isPullback_globalChains χ hχ) hWa (hU f))
    x hf.symm
  exact ⟨⟨f, s, hs⟩, h₁, rfl, fun c => hu c (𝟙 _) fun i => ⟨i, rfl⟩⟩

end LanglandsTheory
