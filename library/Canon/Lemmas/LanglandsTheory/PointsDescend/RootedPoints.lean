import Canon.Lemmas.LanglandsTheory.PointsDescend.Chains
import Canon.Lemmas.LanglandsTheory.PointsDescend.Roots

/-!
# Points with chains and roots descend to algebras of finite type

Every chain with roots over a reduced algebra receives, over the same operation, a morphism from
one over a reduced algebra of finite type: the chain descends, and then its roots.

## Main result

* `LanglandsTheory.exists_rootedChainPoint_point_descend`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry HopfAlgebra ClassicalLanglands LanglandsStatement
open RightComodule (IsNormalizedIntegral)
open scoped TensorProduct

namespace LanglandsTheory

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]

/-- **A chain with roots over a reduced algebra receives a morphism over the same operation from
one over a reduced algebra of finite type.** -/
theorem exists_rootedChainPoint_point_descend {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
    (hinv : ∀ (P : ChainPoint.{u, w} X (hopfGroup k H)) (D : RootSet P.operation),
      Module.Invertible P.algebra (P.RunDet D))
    (hpush : ∀ {P Q : ChainPoint.{u, w} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
      {D : RootSet P.operation} {E : RootSet Q.operation}
      (h : RootSet.IsComap f.operation D E),
      ∃ p : P.RunDet D →ₛₗ[f.map.hom.toRingHom] Q.RunDet E,
        Submodule.span Q.algebra (Set.range p) = ⊤ ∧
          ∀ a b, ChainPoint.IsRunPushed f h a b ↔ b = p a)
    (hmul : ∀ (P : ChainPoint.{u, w} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet P.operation}
      (h : RootSet.IsSplit D₁ D₂ D₃),
      ∃ c : P.RunDet D₁ ⊗[P.algebra] P.RunDet D₂ →ₗ[P.algebra] P.RunDet D₃,
        ∀ a₁ a₂ a₃, P.IsRunComposite h a₁ a₂ a₃ ↔ a₃ = c (a₁ ⊗ₜ a₂))
    (hcomp : ∀ {P Q : ChainPoint.{u, w} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
      {D₁ D₂ D₃ : RootSet P.operation} {E₁ E₂ E₃ : RootSet Q.operation}
      (h₁ : RootSet.IsComap f.operation D₁ E₁) (h₂ : RootSet.IsComap f.operation D₂ E₂)
      (h₃ : RootSet.IsComap f.operation D₃ E₃) (h : RootSet.IsSplit D₁ D₂ D₃)
      (h' : RootSet.IsSplit E₁ E₂ E₃) {a₁ a₂ a₃ b₁ b₂ b₃},
      ChainPoint.IsRunPushed f h₁ a₁ b₁ → ChainPoint.IsRunPushed f h₂ a₂ b₂ →
        ChainPoint.IsRunPushed f h₃ a₃ b₃ → P.IsRunComposite h a₁ a₂ a₃ →
          Q.IsRunComposite h' b₁ b₂ b₃)
    (A : RootedChainPoint.{u, w} k H X) [IsReduced A.chain.algebra] :
    ∃ (B : RootedChainPoint.{u, w} k H X) (m : B ⟶ A)
      (hop : B.chain.operation = A.chain.operation),
      (RootedChainPoint.Hom.chain m).operation = eqToHom hop ∧
        Algebra.FiniteType k B.chain.algebra ∧ IsReduced B.chain.algebra := by
  obtain ⟨C, f, hC, hf, hft, -⟩ := exists_chainPoint_descend hμ A.chain
  have : IsIso f.operation := hf ▸ inferInstance
  obtain ⟨B, m, g, hB, hBt, hinj, hgm, hg⟩ :=
    exists_rootedChainPoint_descend hinv hpush hmul hcomp A f hft
  refine ⟨B, m, hB.trans hC, ?_, hBt, isReduced_of_injective _ hinj⟩
  have h : g.operation ≫ (RootedChainPoint.Hom.chain m).operation = eqToHom hC :=
    (congrArg ChainPoint.Hom.operation hgm).trans hf
  rw [hg] at h
  rw [← cancel_epi (eqToHom hB.symm), h, eqToHom_trans]

end LanglandsTheory
