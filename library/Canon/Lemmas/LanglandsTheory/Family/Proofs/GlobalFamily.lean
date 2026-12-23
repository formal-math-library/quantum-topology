import Canon.Lemmas.LanglandsTheory.Family.Proofs.GlobalLift
import Canon.Lemmas.LanglandsTheory.Family.Proofs.InitialFromUniversalValues
import Canon.Lemmas.LanglandsTheory.Hecke.GlobalFromTensorBaseChange
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.TwistKept
import Canon.Lemmas.LanglandsTheory.HeckeSteps.Steps

/-!
# The automorphic family over operators made of steps

The automorphic family is a coCartesian fibration once transports along pushes of colours and of
the module are universally left adjointable and the changes under first operators that are steps
satisfy base change of tensor products: every operator is a composite of steps, and edges with
universal values are initial and keep the twists.

## Main results

* `LanglandsTheory.isCoCartesianFibration_globalAutomorphicFamily_of_pushes`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet
  LanglandsSpectral LanglandsStatement.HeckeActionOperad

noncomputable section

namespace LanglandsTheory

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  [SSet.Quasicategory (DGAlgebra k)] [SSet.Quasicategory (DGAlgebra k ⊗ NFin.{u + 1})]
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

/-- **The automorphic family is a coCartesian fibration** from universal left adjointability of
the pushes and base change of tensor products under steps. -/
theorem isCoCartesianFibration_globalAutomorphicFamily_of_pushes
    (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    (hC : ∀ {a b : HeckeActionOperad.{u + 1}} (h : a ⟶ b) (c : Fin b.points.index.card)
      (f : (KeptOperation.toWhole algebraEmbedding).obj ⟨a, b, h, c⟩ ⟶
        (KeptOperation.toWhole algebraEmbedding).obj ⟨b, b, 𝟙 b, c⟩),
      f.pre = h → f.post = 𝟙 b → Prestack.IsUniversallyLeftAdjointable
        (ClassicalPrestack.deRhamMap (operationTransport (HeckeChain.toBase χ hχ)
          (exists_isHomLift_of_leftFibrations hG) (existsUnique_factor_of_leftFibrations hG) f)))
    (hM : ∀ {a b : HeckeActionOperad.{u + 1}} (h : a ⟶ b)
      (f : (ModuleOperation.toOperationObj ⟨a, b, h⟩) ⟶
        ModuleOperation.toOperationObj ⟨b, b, 𝟙 b⟩),
      f.pre = h → f.post = 𝟙 b → Prestack.IsUniversallyLeftAdjointable
        (ClassicalPrestack.deRhamMap (operationTransport (HeckeChain.toBase χ hχ)
          (exists_isHomLift_of_leftFibrations hG) (existsUnique_factor_of_leftFibrations hG) f)))
    (change : ∀ (t : (globalHeckeSheaves χ hχ) _⦋2⦌) ⦃a b : HeckeActionOperad.{u + 1}⦄
      (f : a ⟶ b), HeckeSteps.steps f →
        (globalProjection χ hχ).app _ ((globalHeckeSheaves χ hχ).δ 2 t) = ComposableArrows.mk₁ f →
          ∀ c, ∃ (T : PartTransport (globalOperations χ hχ)
              (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k))
              (initialPush (σ := t.1) c))
            (S : Fin (middlePart (σ := t.1) c).leaves.card → Hecke.PartSquare T),
              (∀ i, (S i).left = Hecke.leafStart i) ∧ (∀ i, (S i).right = Hecke.leafEnd i) ∧
                (Hecke.partsChange T S).IsTensorBaseChange
                  (isCoCartesianFamily_moduleFamilyProj (k := k))) :
    IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ) :=
  isCoCartesianFibration_globalAutomorphicFamily_of_tensorBaseChange χ hχ hG
    (exists_halfTwisted_universalGlobalEdge χ hχ hG hC hM
      (Hecke.isHalfTwisted_end_of_isUniversalGlobalEdge χ hχ hG))
    (isInitialGlobalEdge_of_isUniversalGlobalEdge χ hχ hG) HeckeSteps.steps (fun _ _ f => HeckeSteps.multiplicativeClosure_steps f) change

end LanglandsTheory

end
