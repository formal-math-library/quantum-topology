import Canon.Lemmas.LanglandsTheory.Family.RaisedValues
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.ScalarTransport

/-!
# Pushes of outputs, by the kind of the output

The push of an output of an operator leads from the operation over the output to the identity
operation of its tuple.  It keeps the kind of the output.  So universal left adjointability of the
transports along pushes with a colour or the module as output gives it along all pushes, as those
with a scalar output are equivalences.

## Main results

* `LanglandsTheory.Hecke.isUniversallyLeftAdjointable_pushHom`
-/

universe u

open CategoryTheory AlgebraicGeometry SSet Simplicial Opposite DerivedGeometry InfinityCat
open ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsStatement.HeckeActionOperad

noncomputable section

namespace LanglandsTheory.Hecke

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
  (hlift : ∀ (a : HeckeChain χ hχ) {d : HeckeOperationWithAlgebra k}
    (f : (HeckeChain.toBase χ hχ).obj a ⟶ d),
    ∃ (b : HeckeChain χ hχ) (φ : a ⟶ b), (HeckeChain.toBase χ hχ).IsHomLift f φ)
  (hfac : ∀ {a b c : HeckeChain χ hχ} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (HeckeChain.toBase χ hχ).obj b ⟶ (HeckeChain.toBase χ hχ).obj c),
    (HeckeChain.toBase χ hχ).map φ ≫ w = (HeckeChain.toBase χ hχ).map g →
      ∃! χ' : b ⟶ c, (HeckeChain.toBase χ hχ).map χ' = w ∧ φ ≫ χ' = g)

/-- **Transports along the pushes of all outputs are universally left adjointable** when those
along the pushes of colours and of the module are. -/
theorem isUniversallyLeftAdjointable_pushHom
    (hC : ∀ {a b : HeckeActionOperad.{u + 1}} (h : a ⟶ b) (c : Fin b.points.index.card)
      (f : (KeptOperation.toWhole algebraEmbedding).obj ⟨a, b, h, c⟩ ⟶
        (KeptOperation.toWhole algebraEmbedding).obj ⟨b, b, 𝟙 b, c⟩),
      f.pre = h → f.post = 𝟙 b → Prestack.IsUniversallyLeftAdjointable
        (ClassicalPrestack.deRhamMap
          (operationTransport (HeckeChain.toBase χ hχ) hlift hfac f)))
    (hM : ∀ {a b : HeckeActionOperad.{u + 1}} (h : a ⟶ b)
      (f : (ModuleOperation.toOperationObj ⟨a, b, h⟩) ⟶
        ModuleOperation.toOperationObj ⟨b, b, 𝟙 b⟩),
      f.pre = h → f.post = 𝟙 b → Prestack.IsUniversallyLeftAdjointable
        (ClassicalPrestack.deRhamMap
          (operationTransport (HeckeChain.toBase χ hχ) hlift hfac f)))
    (σ : ComposableArrows HeckeActionOperad.{u + 1} 1)
    (c : Fin (HeckeActionOperad.toFinPtd.obj (σ.obj 1)).card) :
    Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
      (operationTransport (HeckeChain.toBase χ hχ) hlift hfac
        ((SubOperation.toOperation σ).map (pushHom c)))) := by
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFibration_moduleFamilyProj k).1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have key : ∀ {a b : HeckeActionOperad.{u + 1}} (h : a ⟶ b) (g : b ⟶ b) (_ : g = 𝟙 b)
      (r : Fin (HeckeActionOperad.toFinPtd.obj b).card)
      (f : (⟨a, b, h, r⟩ : Operation HeckeActionOperad.toFinPtd.{u + 1}) ⟶ ⟨b, b, g, r⟩),
      f.pre = h → f.post = 𝟙 b → Prestack.IsUniversallyLeftAdjointable
        (ClassicalPrestack.deRhamMap
          (operationTransport (HeckeChain.toBase χ hχ) hlift hfac f)) := by
    intro a b h g hg r f h₁ h₂
    subst hg
    change Fin b.positions at r
    induction r using Fin.addCases with
    | left i => exact hC h i f h₁ h₂
    | right i =>
      induction i using Fin.lastCases with
      | last => exact hM h f h₁ h₂
      | cast j =>
        exact isUniversallyLeftAdjointable_scalarTransport hlift hfac
          (s := ⟨a, b, h, j⟩) (t := ⟨b, b, 𝟙 b, j⟩) f
  exact key _ _ (σ.map_id 1) c _ rfl (σ.map_id 1)

end LanglandsTheory.Hecke

end
