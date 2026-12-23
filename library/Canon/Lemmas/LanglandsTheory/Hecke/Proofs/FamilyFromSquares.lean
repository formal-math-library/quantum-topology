import Canon.Lemmas.LanglandsTheory.Family.Proofs.GlobalFamily
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.ChangedPosition
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.PushKinds

/-!
# The automorphic family from squares of operations

The automorphic family is a coCartesian fibration when pushes of colours and of the module are
universally left adjointable, objects correspond along transports at kept positions, and the
square of operations of the changed position of a step is a pullback of objects.

## Main results

* `LanglandsTheory.Hecke.isUniversallyLeftAdjointable_push_of_kinds`
* `LanglandsTheory.Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_squares`
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  Opposite Limits ClassicalLanglands DerivedGeometry SSet InfinityCat LanglandsStatement
  LanglandsSpectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Hecke

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

/-- **Pushes of all positions are universally left adjointable** when those of colours and of
the module are. -/
theorem isUniversallyLeftAdjointable_push_of_kinds
    (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    (hC : ∀ {a b : HeckeActionOperad.{u + 1}} (h : a ⟶ b) (c : Fin b.points.index.card)
      (f : (KeptOperation.toWhole HeckeActionOperad.algebraEmbedding).obj ⟨a, b, h, c⟩ ⟶
        (KeptOperation.toWhole HeckeActionOperad.algebraEmbedding).obj ⟨b, b, 𝟙 b, c⟩),
      f.pre = h → f.post = 𝟙 b → Prestack.IsUniversallyLeftAdjointable
        (ClassicalPrestack.deRhamMap (operationTransport (HeckeChain.toBase χ hχ)
          (exists_isHomLift_of_leftFibrations hG) (existsUnique_factor_of_leftFibrations hG) f)))
    (hM : ∀ {a b : HeckeActionOperad.{u + 1}} (h : a ⟶ b)
      (f : (ModuleOperation.toOperationObj ⟨a, b, h⟩) ⟶
        ModuleOperation.toOperationObj ⟨b, b, 𝟙 b⟩),
      f.pre = h → f.post = 𝟙 b → Prestack.IsUniversallyLeftAdjointable
        (ClassicalPrestack.deRhamMap (operationTransport (HeckeChain.toBase χ hχ)
          (exists_isHomLift_of_leftFibrations hG) (existsUnique_factor_of_leftFibrations hG) f)))
    {a b : HeckeActionOperad.{u + 1}} (h : a ⟶ b)
    (r : Fin (HeckeActionOperad.toFinPtd.obj b).card)
    (f : (⟨a, b, h, r⟩ : Operation HeckeActionOperad.toFinPtd.{u + 1}) ⟶ ⟨b, b, 𝟙 b, r⟩)
    (h₁ : f.pre = h) (h₂ : f.post = 𝟙 b) :
    Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
      (operationTransport (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG)
        (existsUnique_factor_of_leftFibrations hG) f)) := by
  have key : ∀ {ρ σ : Operation HeckeActionOperad.toFinPtd.{u + 1}} (_ : ρ = ⟨a, b, h, r⟩)
      (_ : σ = ⟨b, b, 𝟙 b, r⟩) (f₀ : ρ ⟶ σ), f₀.pre ≍ h → f₀.post ≍ 𝟙 b →
      Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
        (operationTransport (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG)
          (existsUnique_factor_of_leftFibrations hG) f₀)) →
      Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
        (operationTransport (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG)
          (existsUnique_factor_of_leftFibrations hG) f)) := by
    intro ρ σ hρ hσ f₀ e₁ e₂ H
    subst hρ hσ
    rwa [show f = f₀ from Operation.Hom.ext (h₁.trans (eq_of_heq e₁).symm)
      (h₂.trans (eq_of_heq e₂).symm)]
  let F := (SubOperation.toOperation (π := HeckeActionOperad.toFinPtd.{u + 1})
    (ComposableArrows.mk₁ h)).map (pushHom (σ := ComposableArrows.mk₁ h) r)
  have U := isUniversallyLeftAdjointable_pushHom χ hχ (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) hC hM (ComposableArrows.mk₁ h) r
  have e₁ : F.pre ≍ h := HEq.rfl
  have e₂ : F.post ≍ 𝟙 b := heq_of_eq ((ComposableArrows.mk₁ h).map_id 1)
  refine key ?_ ?_ F e₁ e₂ U
  · rfl
  · exact congrArg (fun g : b ⟶ b => (⟨b, b, g, r⟩ : Operation HeckeActionOperad.toFinPtd.{u + 1}))
      ((ComposableArrows.mk₁ h).map_id 1)

/-- **The automorphic family is a coCartesian fibration**, from properties of the transports of
chains and of the squares of operations at changed positions. -/
theorem isCoCartesianFibration_globalAutomorphicFamily_of_squares
    (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    (hW : SSet.leftFibrations (lift (globalAutomorphicPoints.toOperation χ hχ)
      (globalAutomorphicPoints.toAlgebras χ hχ)))
    (hC : ∀ {a b : HeckeActionOperad.{u + 1}} (h : a ⟶ b) (c : Fin b.points.index.card)
      (f : (KeptOperation.toWhole HeckeActionOperad.algebraEmbedding).obj ⟨a, b, h, c⟩ ⟶
        (KeptOperation.toWhole HeckeActionOperad.algebraEmbedding).obj ⟨b, b, 𝟙 b, c⟩),
      f.pre = h → f.post = 𝟙 b → Prestack.IsUniversallyLeftAdjointable
        (ClassicalPrestack.deRhamMap (operationTransport (HeckeChain.toBase χ hχ)
          (exists_isHomLift_of_leftFibrations hG) (existsUnique_factor_of_leftFibrations hG) f)))
    (hM : ∀ {a b : HeckeActionOperad.{u + 1}} (h : a ⟶ b)
      (f : (ModuleOperation.toOperationObj ⟨a, b, h⟩) ⟶
        ModuleOperation.toOperationObj ⟨b, b, 𝟙 b⟩),
      f.pre = h → f.post = 𝟙 b → Prestack.IsUniversallyLeftAdjointable
        (ClassicalPrestack.deRhamMap (operationTransport (HeckeChain.toBase χ hχ)
          (exists_isHomLift_of_leftFibrations hG) (existsUnique_factor_of_leftFibrations hG) f)))
    (hkept : ∀ {a b : HeckeActionOperad.{u + 1}} (h : a ⟶ b)
      (r : Fin (HeckeActionOperad.toFinPtd.obj b).card), HeckeSteps.IsKeptPosition h r →
        ∀ f : (⟨a, b, h, r⟩ : Operation HeckeActionOperad.toFinPtd.{u + 1}) ⟶ ⟨b, b, 𝟙 b, r⟩,
          f.pre = h → f.post = 𝟙 b → ObjectsCorrespond χ hχ hG f)
    (hbelow : ∀ {a b z : HeckeActionOperad.{u + 1}} (h : a ⟶ b) (g : b ⟶ z)
      (r : Fin (HeckeActionOperad.toFinPtd.obj z).card),
      (∀ d, positionMap HeckeActionOperad.toFinPtd g d = some r →
        HeckeSteps.IsKeptPosition h d) →
        ∀ f : (⟨a, z, h ≫ g, r⟩ : Operation HeckeActionOperad.toFinPtd.{u + 1}) ⟶ ⟨b, z, g, r⟩,
          f.pre = h → f.post = 𝟙 z → ObjectsCorrespond χ hχ hG f)
    (hsquare : ∀ {a b z : HeckeActionOperad.{u + 1}} (h : a ⟶ b) (g : b ⟶ z)
      (d : Fin (HeckeActionOperad.toFinPtd.obj b).card)
      (r : Fin (HeckeActionOperad.toFinPtd.obj z).card),
      positionMap HeckeActionOperad.toFinPtd g d = some r → ¬ HeckeSteps.IsKeptPosition h d →
      (∀ d', positionMap HeckeActionOperad.toFinPtd g d' = some r → d' ≠ d →
        HeckeSteps.IsKeptPosition h d') →
      ∀ (e : (⟨a, z, h ≫ g, r⟩ : Operation HeckeActionOperad.toFinPtd.{u + 1}) ⟶ ⟨b, z, g, r⟩)
        (f : (⟨a, z, h ≫ g, r⟩ : Operation HeckeActionOperad.toFinPtd.{u + 1}) ⟶ ⟨a, b, h, d⟩)
        (e' : (⟨a, b, h, d⟩ : Operation HeckeActionOperad.toFinPtd.{u + 1}) ⟶ ⟨b, b, 𝟙 b, d⟩)
        (f' : (⟨b, z, g, r⟩ : Operation HeckeActionOperad.toFinPtd.{u + 1}) ⟶ ⟨b, b, 𝟙 b, d⟩),
        e.pre = h → e.post = 𝟙 z → f.pre = 𝟙 a → f.post = g → e'.pre = h → e'.post = 𝟙 b →
          f'.pre = 𝟙 b → f'.post = g → IsObjectPullback (HeckeChain.toBase χ hχ) e f e' f') :
    IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ) := by
  have := quasicategory_dgAlgebra k
  have := LanglandsSpectral.quasicategory_moduleBase k
  refine isCoCartesianFibration_globalAutomorphicFamily_of_pushes χ hχ hG hC hM
    fun t _ _ f hf ht c => ?_
  have hs := isStep_of_edge χ hχ t hf ht
  obtain ⟨T, S, hl, hr, hS⟩ := exists_changedPosition χ hχ hG hW hsquare
    (isUniversallyLeftAdjointable_push_of_kinds χ hχ hG hC hM) t hs c
  exact ⟨T, S, hl, hr, isTensorBaseChange_of_isStep χ hχ hG hkept hbelow t hs c S hl hr hS⟩

end LanglandsTheory.Hecke

end
