import Canon.Lemmas.LanglandsTheory.Family.Proofs.GlobalUniversalEdges
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.PushKinds

/-!
# Lifts with universal values at half-twisted objects

Over every operator a half-twisted object of the sheaves on the global spaces has an edge with
universal values and a half-twisted end, once transports along pushes of colours and of the module
are universally left adjointable and universal values keep the twists.

## Main results

* `LanglandsTheory.exists_halfTwisted_universalGlobalEdge`
-/

universe u

open CategoryTheory AlgebraicGeometry SSet Simplicial Opposite DerivedGeometry InfinityCat
open ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsStatement.HeckeActionOperad

noncomputable section

namespace LanglandsTheory

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

/-- **Edges with universal values and half-twisted ends over every operator**: the lift clause of
`isCoCartesianFibration_globalAutomorphicFamily_of_universalValues`. -/
theorem exists_halfTwisted_universalGlobalEdge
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
    (htwist : ∀ e, IsUniversalGlobalEdge χ hχ e →
      IsHalfTwistedOnCurve χ hχ ((globalHeckeSheaves χ hχ).δ 1 e) ∧
          IsHalfTwisted ((globalHeckeSheaves.keepColours χ hχ).app _
            ((globalHeckeSheaves χ hχ).δ 1 e)) →
        IsHalfTwistedOnCurve χ hχ ((globalHeckeSheaves χ hχ).δ 0 e) ∧
          IsHalfTwisted ((globalHeckeSheaves.keepColours χ hχ).app _
            ((globalHeckeSheaves χ hχ).δ 0 e)))
    (x : (globalHeckeSheaves χ hχ) _⦋0⦌)
    (hx : IsHalfTwistedOnCurve χ hχ x ∧
      IsHalfTwisted ((globalHeckeSheaves.keepColours χ hχ).app _ x))
    (f : (nerve HeckeActionOperad.{u + 1}) _⦋1⦌)
    (hf : (nerve HeckeActionOperad.{u + 1}).δ 1 f = (globalProjection χ hχ).app _ x) :
    ∃ e, (globalHeckeSheaves χ hχ).δ 1 e = x ∧
      (IsHalfTwistedOnCurve χ hχ ((globalHeckeSheaves χ hχ).δ 0 e) ∧
        IsHalfTwisted ((globalHeckeSheaves.keepColours χ hχ).app _
          ((globalHeckeSheaves χ hχ).δ 0 e))) ∧
      (globalProjection χ hχ).app _ e = f ∧ IsUniversalGlobalEdge χ hχ e := by
  obtain ⟨e, rfl, hef, he⟩ := exists_edge_isUniversalGlobalEdge χ hχ hG
    (Hecke.isUniversallyLeftAdjointable_pushHom χ hχ _ _ hC hM) x f hf
  exact ⟨e, rfl, htwist e he hx, hef, he⟩

end LanglandsTheory

end
