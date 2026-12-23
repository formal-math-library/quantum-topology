import Canon.LanglandsStatement.SatakeFunctor.AutomorphicFamily
import Canon.Lemmas.InfinityCat.NerveLeftFibration
import Canon.Lemmas.LanglandsSpectral.HK.RootLines.RootedPointPush

/-!
# Chains with roots on discs are cofibred in groupoids over operations and algebras

When the relative determinants of runs are invertible and have images along morphisms of chains,
compatible with composing two runs, every map out of the operation and algebra of a chain with
roots lifts and every morphism of chains with roots is cocartesian.

## Main results

* `LanglandsSpectral.leftFibrations_rootedChainPoint_toBase`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite ClassicalLanglands InfinityCat LanglandsStatement
open scoped TensorProduct

namespace LanglandsSpectral

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

section Hypotheses

variable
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

include hinv hpush hmul hcomp in
/-- A map out of the operation and algebra of a chain with roots lifts. -/
theorem rootedChainPoint_exists_lift (A : RootedChainPoint.{u, u + 1} k H X)
    {S : OperationWithAlgebra k} (f : (RootedChainPoint.toBase k H X).obj A ⟶ S) :
    ∃ (B : RootedChainPoint.{u, u + 1} k H X) (m : A ⟶ B),
      (RootedChainPoint.toBase k H X).IsHomLift f m := by
  obtain ⟨ρ, R⟩ := S
  obtain ⟨B, m, rfl, rfl, h₁, h₂⟩ := exists_rootedChainPoint_push hinv hpush hmul hcomp A
    (ρ := ρ) f.1 (R := R) f.2
  obtain rfl : (RootedChainPoint.toBase k H X).map m = f :=
    Prod.ext ((Category.comp_id _).symm.trans h₁) ((Category.comp_id _).symm.trans h₂)
  exact ⟨B, m, IsHomLift.map _ m⟩

include hpush in
/-- Every morphism of chains with roots is cocartesian over operations and algebras. -/
theorem rootedChainPoint_existsUnique_factor_toBase {A B C : RootedChainPoint.{u, u + 1} k H X}
    (m : A ⟶ B) (l : A ⟶ C)
    (w : (RootedChainPoint.toBase k H X).obj B ⟶ (RootedChainPoint.toBase k H X).obj C)
    (h : (RootedChainPoint.toBase k H X).map m ≫ w = (RootedChainPoint.toBase k H X).map l) :
    ∃! χ : B ⟶ C, (RootedChainPoint.toBase k H X).map χ = w ∧ m ≫ χ = l := by
  obtain ⟨χ, ⟨h₁, h₂, h₃⟩, huniq⟩ := rootedChainPoint_existsUnique_factor hpush m l w.1 w.2
    (congrArg Prod.fst h) (congrArg Prod.snd h)
  exact ⟨χ, ⟨Prod.ext h₁ h₂, h₃⟩, fun χ' h' =>
    huniq χ' ⟨congrArg Prod.fst h'.1, congrArg Prod.snd h'.1, h'.2⟩⟩

include hinv hpush hmul hcomp in
/-- **The chains with roots on discs form a left fibration over operations and algebras.** -/
theorem leftFibrations_rootedChainPoint_toBase :
    SSet.leftFibrations (nerveMap (RootedChainPoint.toBase.{u} k H X)) :=
  leftFibrations_nerveMap_of_existsUnique _
    (fun A _ f => rootedChainPoint_exists_lift hinv hpush hmul hcomp A f)
    fun {_ _} φ _ g w h => rootedChainPoint_existsUnique_factor_toBase hpush φ g w h

end Hypotheses

end LanglandsSpectral
