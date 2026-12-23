import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.CoreSquare
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.StepChanges
import Canon.Lemmas.LanglandsTheory.Hecke.SegalJoin.LeafSquares

/-!
# The changed position of a step

In a triangle on the global spaces whose first operator is a step there are squares of transports
at the positions of the middle level under an output such that the position that is not kept keeps
universal arrows under tensoring, when its square of operations is a pullback of objects and its
push is universally left adjointable.

## Main results

* `LanglandsTheory.Hecke.exists_changedPosition`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet
  LanglandsSpectral

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Hecke

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
  [Quasicategory (DGAlgebra k)] [Quasicategory (DGAlgebra k ⊗ NFin.{u + 1})]

/-- **Squares at the changed position of a step**, from pullbacks of objects at it and universal
left adjointability of its push. -/
theorem exists_changedPosition (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    (hW : SSet.leftFibrations (lift (globalAutomorphicPoints.toOperation χ hχ)
      (globalAutomorphicPoints.toAlgebras χ hχ)))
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
          f'.pre = 𝟙 b → f'.post = g → IsObjectPullback (HeckeChain.toBase χ hχ) e f e' f')
    (hpush : ∀ {a b : HeckeActionOperad.{u + 1}} (h : a ⟶ b)
      (r : Fin (HeckeActionOperad.toFinPtd.obj b).card)
      (f : (⟨a, b, h, r⟩ : Operation HeckeActionOperad.toFinPtd.{u + 1}) ⟶ ⟨b, b, 𝟙 b, r⟩),
      f.pre = h → f.post = 𝟙 b → Prestack.IsUniversallyLeftAdjointable
        (ClassicalPrestack.deRhamMap (operationTransport (HeckeChain.toBase χ hχ)
          (exists_isHomLift_of_leftFibrations hG) (existsUnique_factor_of_leftFibrations hG) f)))
    (t : (globalHeckeSheaves χ hχ) _⦋2⦌)
    (hstep : HeckeSteps.IsStep (t.1.map (homOfLE (Fin.zero_le (1 : Fin 3)))))
    (c : Fin (HeckeActionOperad.toFinPtd.obj (t.1.obj 2)).card) :
    ∃ (T : PartTransport (globalOperations χ hχ)
        (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k))
        (initialPush (σ := t.1) c))
      (S : Fin (middlePart (σ := t.1) c).leaves.card → PartSquare T),
        (∀ i, (S i).left = leafStart i) ∧ (∀ i, (S i).right = leafEnd i) ∧
          ∀ i, ¬ HeckeSteps.IsKeptPosition (t.1.map (homOfLE (Fin.zero_le (1 : Fin 3))))
              (leafPosition (c := c) i) →
            (partsChange T S).KeepsTensor (isCoCartesianFamily_moduleFamilyProj (k := k)) i := by
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFibration_moduleFamilyProj k).1
  have : Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  have hlift := exists_isHomLift_of_leftFibrations hG
  obtain ⟨T, S, hl, hr, -, hS⟩ := exists_leafSquares hlift
    (existsUnique_factor_of_leftFibrations hG) (isPullback_globalChains χ hχ) hW (σ := t.1) c
  refine ⟨dgTransport T, fun i => dgPartSquare (S i), hl, hr, fun i hi => ?_⟩
  -- the square of operations of a position
  have sq : ∀ {a b z : HeckeActionOperad.{u + 1}} (h : a ⟶ b) (g : b ⟶ z) (w : a ⟶ z)
      (g' : b ⟶ b) (_ : h ≫ g = w) (_ : g' = 𝟙 b)
      (d : Fin (HeckeActionOperad.toFinPtd.obj b).card)
      (r : Fin (HeckeActionOperad.toFinPtd.obj z).card),
      positionMap HeckeActionOperad.toFinPtd g d = some r → ¬ HeckeSteps.IsKeptPosition h d →
      (∀ d', positionMap HeckeActionOperad.toFinPtd g d' = some r → d' ≠ d →
        HeckeSteps.IsKeptPosition h d') →
      ∀ (e : (⟨a, z, w, r⟩ : Operation HeckeActionOperad.toFinPtd.{u + 1}) ⟶ ⟨b, z, g, r⟩)
        (f : (⟨a, z, w, r⟩ : Operation HeckeActionOperad.toFinPtd.{u + 1}) ⟶ ⟨a, b, h, d⟩)
        (e' : (⟨a, b, h, d⟩ : Operation HeckeActionOperad.toFinPtd.{u + 1}) ⟶ ⟨b, b, g', d⟩)
        (f' : (⟨b, z, g, r⟩ : Operation HeckeActionOperad.toFinPtd.{u + 1}) ⟶ ⟨b, b, g', d⟩),
        e.pre = h → e.post = 𝟙 z → f.pre = 𝟙 a → f.post = g → e'.pre = h → e'.post = 𝟙 b →
          f'.pre = 𝟙 b → f'.post = g →
          IsObjectPullback (HeckeChain.toBase χ hχ) e f e' f' ∧
            Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
              (operationTransport (HeckeChain.toBase χ hχ) hlift
                (existsUnique_factor_of_leftFibrations hG) e')) := by
    intro a b z h g w g' hw hg' d r h₁ h₂ h₃ e f e' f' p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈
    subst hw hg'
    exact ⟨hsquare h g d r h₁ h₂ h₃ e f e' f' p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈, hpush h d e' p₅ p₆⟩
  obtain ⟨hP, hU⟩ := sq _ _ _ _ (SubOperation.map_map _ _) (t.1.map_id 1) (leafPosition i) c
    (map_leafPosition i) hi
    (fun d' _ hne => by
      by_contra hd
      exact hne (hstep.eq_of_not_isKeptPosition hd hi))
    ((SubOperation.toOperation t.1).map (initialPush c))
    ((SubOperation.toOperation t.1).map (toLeafStart i))
    ((SubOperation.toOperation t.1).map (leafPush i))
    ((SubOperation.toOperation t.1).map (toLeafEnd i))
    rfl (t.1.map_id 2) (t.1.map_id 0) rfl rfl (t.1.map_id 1) (t.1.map_id 1) rfl
  obtain ⟨-, h₂, -, φ, hφ₁, hφ₂, hφ₃, hφ⟩ := hS i hP
  refine keepsTensor_dgPartSquare hW T S i φ hφ₁ hφ₂ hφ₃ hφ
    (h₂.isUniversallyLeftAdjointable _ _ _ _ ?_)
  have key : ∀ {x₁ y₁ x₂ y₂ : SubOperation HeckeActionOperad.toFinPtd t.1} (a₁ : x₁ ⟶ y₁)
      (a₂ : x₂ ⟶ y₂), x₁ = x₂ → y₁ = y₂ → Prestack.IsUniversallyLeftAdjointable
        (ClassicalPrestack.deRhamMap (operationTransport (HeckeChain.toBase χ hχ) hlift
          (existsUnique_factor_of_leftFibrations hG) ((SubOperation.toOperation t.1).map a₁))) →
      Prestack.IsUniversallyLeftAdjointable
        (ClassicalPrestack.deRhamMap (operationTransport (HeckeChain.toBase χ hχ) hlift
          (existsUnique_factor_of_leftFibrations hG) ((SubOperation.toOperation t.1).map a₂))) := by
    intro x₁ y₁ x₂ y₂ a₁ a₂ hx hy H
    subst hx hy
    rwa [Subsingleton.elim (α := SubOperation.Hom _ _) a₂ a₁]
  exact key (leafPush i) _ (hl i).symm (hr i).symm hU

end LanglandsTheory.Hecke

end
