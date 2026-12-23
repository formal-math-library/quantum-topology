import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.KeptColours
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.KeptModule
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.KeptScalars

/-!
# Objects correspond below kept positions

Along a part with nothing after it in which every position under the output is kept, objects
correspond: the output is a colour, a scalar or the module, settled by chains with roots on discs,
by algebras alone and by chains on the curve.

## Main results

* `LanglandsTheory.Hecke.objectsCorrespond_below`, `LanglandsTheory.Hecke.objectsCorrespond_kept`:
  objects correspond below and at every kept position.
-/

universe u

open CategoryTheory AlgebraicGeometry SSet DerivedGeometry InfinityCat
open ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsStatement.HeckeActionOperad
open scoped TensorProduct

noncomputable section

namespace LanglandsTheory.Hecke

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
  (hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
    (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
    ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
      (RootedChainPoint.toBase k H X).IsHomLift f φ)
  (hR' : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
    (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
      ∃! m : b ⟶ c, (RootedChainPoint.toBase k H X).map m = w ∧ φ ≫ m = g)
  (hinv : ∀ (P : ChainPoint.{u, u + 1} X (hopfGroup k H)) (D : RootSet P.operation),
    Module.Invertible P.algebra (P.RunDet D))
  (hpush : ∀ {P Q : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
    {D : RootSet P.operation} {E : RootSet Q.operation}
    (h : RootSet.IsComap f.operation D E),
    ∃ p : P.RunDet D →ₛₗ[f.map.hom.toRingHom] Q.RunDet E,
      Submodule.span Q.algebra (Set.range p) = ⊤ ∧
        ∀ a b, ChainPoint.IsRunPushed f h a b ↔ b = p a)
  (hmul : ∀ (P : ChainPoint.{u, u + 1} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet P.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃),
    ∃ c : P.RunDet D₁ ⊗[P.algebra] P.RunDet D₂ →ₗ[P.algebra] P.RunDet D₃,
      ∀ a₁ a₂ a₃, P.IsRunComposite h a₁ a₂ a₃ ↔ a₃ = c (a₁ ⊗ₜ a₂))
  (hcomp : ∀ {P Q : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
    {D₁ D₂ D₃ : RootSet P.operation} {E₁ E₂ E₃ : RootSet Q.operation}
    (h₁ : RootSet.IsComap f.operation D₁ E₁) (h₂ : RootSet.IsComap f.operation D₂ E₂)
    (h₃ : RootSet.IsComap f.operation D₃ E₃) (h : RootSet.IsSplit D₁ D₂ D₃)
    (h' : RootSet.IsSplit E₁ E₂ E₃) {a₁ a₂ a₃ b₁ b₂ b₃},
    ChainPoint.IsRunPushed f h₁ a₁ b₁ → ChainPoint.IsRunPushed f h₂ a₂ b₂ →
      ChainPoint.IsRunPushed f h₃ a₃ b₃ → P.IsRunComposite h a₁ a₂ a₃ →
        Q.IsRunComposite h' b₁ b₂ b₃)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))

include hR hR' hinv hpush hmul hcomp in
/-- **Objects correspond below kept positions.** -/
theorem objectsCorrespond_below {a b z : HeckeActionOperad.{u + 1}} (h : a ⟶ b)
    {g : b ⟶ z} {w : a ⟶ z} (r : Fin (HeckeActionOperad.toFinPtd.obj z).card)
    (hbelow : ∀ d, positionMap HeckeActionOperad.toFinPtd g d = some r →
      HeckeSteps.IsKeptPosition h d)
    (f : (⟨a, z, w, r⟩ : Operation HeckeActionOperad.toFinPtd.{u + 1}) ⟶ ⟨b, z, g, r⟩)
    (hpre : f.pre = h) (hpost : f.post = 𝟙 z) : ObjectsCorrespond χ hχ hG f := by
  change Fin z.positions at r
  induction r using Fin.addCases with
  | left c =>
    exact objectsCorrespond_colour_below χ hχ hR hR' hinv hpush hmul hcomp hG h c hbelow f
      hpre hpost
  | right i =>
    induction i using Fin.lastCases with
    | last => exact objectsCorrespond_module_below χ hχ hG h hbelow f hpre hpost
    | cast s => exact objectsCorrespond_scalar χ hχ hG s s f

include hR hR' hinv hpush hmul hcomp in
/-- **Objects correspond at kept positions.** -/
theorem objectsCorrespond_kept {a b : HeckeActionOperad.{u + 1}} (h : a ⟶ b)
    (r : Fin (HeckeActionOperad.toFinPtd.obj b).card) (hr : HeckeSteps.IsKeptPosition h r)
    (f : (⟨a, b, h, r⟩ : Operation HeckeActionOperad.toFinPtd.{u + 1}) ⟶ ⟨b, b, 𝟙 b, r⟩)
    (hpre : f.pre = h) (hpost : f.post = 𝟙 b) : ObjectsCorrespond χ hχ hG f :=
  objectsCorrespond_below χ hχ hR hR' hinv hpush hmul hcomp hG h r
    (fun d hd => Option.some_injective _
      ((congrFun (positionMap_id (π := HeckeActionOperad.toFinPtd) b) d).symm.trans hd) ▸ hr)
    f hpre hpost

end LanglandsTheory.Hecke

end
