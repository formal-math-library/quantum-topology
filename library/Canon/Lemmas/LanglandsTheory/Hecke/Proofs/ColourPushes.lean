import Canon.Lemmas.LanglandsTheory.Hecke.OutputPart
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.ColourJoin

/-!
# Pushes of outputs that are colours

The push of an output that is a colour is, on the operations of colours, the map to the part at
the output.  So transports of chains of Hecke actions along such pushes are universally left
adjointable when transports of chains with roots to the parts at outputs are.

## Main results

* `LanglandsTheory.Hecke.isUniversallyLeftAdjointable_colourPush`
-/

universe u

open CategoryTheory AlgebraicGeometry SSet Simplicial Opposite DerivedGeometry InfinityCat
open ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsStatement.HeckeActionOperad

noncomputable section

namespace LanglandsTheory.Hecke

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
  (hlift : ∀ (a : HeckeChain χ hχ) {d : HeckeOperationWithAlgebra k}
    (f : (HeckeChain.toBase χ hχ).obj a ⟶ d),
    ∃ (b : HeckeChain χ hχ) (φ : a ⟶ b), (HeckeChain.toBase χ hχ).IsHomLift f φ)
  (hfac : ∀ {a b c : HeckeChain χ hχ} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (HeckeChain.toBase χ hχ).obj b ⟶ (HeckeChain.toBase χ hχ).obj c),
    (HeckeChain.toBase χ hχ).map φ ≫ w = (HeckeChain.toBase χ hχ).map g →
      ∃! χ' : b ⟶ c, (HeckeChain.toBase χ hχ).map χ' = w ∧ φ ≫ χ' = g)
  (hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
    (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
    ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
      (RootedChainPoint.toBase k H X).IsHomLift f φ)
  (hR' : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
    (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
      ∃! m : b ⟶ c, (RootedChainPoint.toBase k H X).map m = w ∧ φ ≫ m = g)

/-- **Transports along pushes of colours are universally left adjointable** when those of chains
with roots to the parts at outputs are. -/
theorem isUniversallyLeftAdjointable_colourPush
    (hOut : ∀ ρ : FactorisationOperation.{u + 1}, Prestack.IsUniversallyLeftAdjointable
      (ClassicalPrestack.deRhamMap
        (operationTransport (RootedChainPoint.toBase k H X) hR hR' (toOutputPart ρ))))
    {a b : HeckeActionOperad.{u + 1}} (h : a ⟶ b) (c : Fin b.points.index.card)
    (f : (KeptOperation.toWhole algebraEmbedding).obj ⟨a, b, h, c⟩ ⟶
      (KeptOperation.toWhole algebraEmbedding).obj ⟨b, b, 𝟙 b, c⟩)
    (h₁ : f.pre = h) (h₂ : f.post = 𝟙 b) :
    Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
      (operationTransport (HeckeChain.toBase χ hχ) hlift hfac f)) := by
  have key : ∀ (ρ : FactorisationOperation.{u + 1}) (g : ρ.tgt ⟶ ρ.tgt) (_ : g = 𝟙 ρ.tgt)
      (o : ρ ⟶ ⟨ρ.tgt, ρ.tgt, g, ρ.root⟩), o.pre = ρ.hom → o.post = 𝟙 ρ.tgt →
      Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
        (operationTransport (RootedChainPoint.toBase k H X) hR hR' o)) := by
    intro ρ g hg o e₁ e₂
    subst hg
    rw [show o = toOutputPart ρ from Operation.Hom.ext e₁ e₂]
    exact hOut ρ
  exact isUniversallyLeftAdjointable_colourTransport χ hχ hlift hfac hR hR'
    (τ := ⟨a, b, h, c⟩) (σ := ⟨b, b, 𝟙 b, c⟩) f
    (key (ColourOperation.toFactorisation.obj ⟨a, b, h, c⟩) _ (algebraPart.map_id b) _
      (congrArg algebraPart.map h₁) ((congrArg algebraPart.map h₂).trans (algebraPart.map_id b)))

end LanglandsTheory.Hecke

end
