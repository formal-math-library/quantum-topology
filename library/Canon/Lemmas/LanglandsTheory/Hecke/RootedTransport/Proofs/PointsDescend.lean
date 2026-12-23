import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.Forget
import Canon.Lemmas.LanglandsTheory.PointsDescend.RootedPoints

/-!
# Chains with roots over an operation come from algebras of finite type

The descent of chains with roots, in the fibre over one operation: the input on points of
`LanglandsTheory.Hecke.isUniversallyLeftAdjointable_rootedTransport`.

## Main result

* `LanglandsTheory.Hecke.exists_rootedFibre_descend`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra ClassicalLanglands LanglandsStatement
open RightComodule (IsNormalizedIntegral)
open scoped TensorProduct

namespace LanglandsTheory.Hecke

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]

/-- **Every reduced point with chains and roots over an operation receives one over a reduced
algebra of finite type.** -/
theorem exists_rootedFibre_descend {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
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
    {σ : FactorisationOperation.{u + 1}} (x : RootedFibre k H X σ)
    (hx : IsReduced x.1.chain.algebra) :
    ∃ v : RootedFibre k H X σ, Nonempty (v ⟶ x) ∧
      Algebra.FiniteType k v.1.chain.algebra ∧ IsReduced v.1.chain.algebra := by
  obtain ⟨B, m, hop, hm, hB, hB'⟩ :=
    exists_rootedChainPoint_point_descend hμ hinv hpush hmul hcomp x.1
  exact ⟨⟨B, hop.trans x.2⟩, ⟨⟨m, IsHomLift.of_fac' _ _ _ (hop.trans x.2) x.2 (by
    change (RootedChainPoint.Hom.chain m).operation = _
    rw [hm]
    simp only [Category.id_comp]
    exact (eqToHom_trans _ _).symm)⟩⟩, hB, hB'⟩

end LanglandsTheory.Hecke
