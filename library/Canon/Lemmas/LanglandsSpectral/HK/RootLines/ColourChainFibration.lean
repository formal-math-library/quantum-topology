import Canon.LanglandsStatement.GlobalAutomorphicPoints
import Canon.Lemmas.LanglandsSpectral.HK.RootLines.RootedPointPush

/-!
# Chains with roots over colour operations are cofibred in groupoids over operations and algebras

An operation with a colour as output only adds the operation of Hecke actions to the chain with
roots, and maps of those are maps of the whole operations, so lifts and unique factorisations come
from those of the chains with roots.

## Main results

* `LanglandsSpectral.rootedColourChain_exists_lift`,
  `LanglandsSpectral.rootedColourChain_existsUnique_factor`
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
/-- A map out of the colour operation and algebra of a chain with roots lifts. -/
theorem rootedColourChain_exists_lift (B : RootedColourChain.{u, u + 1} k H X)
    {τ : ColourOperation.{u + 1}} {R : CommAlgCat.{u} k}
    (f : (RootedColourChain.toBase k H X).obj B ⟶ (τ.whole, R)) :
    ∃ (B' : RootedColourChain.{u, u + 1} k H X) (m : B ⟶ B'),
      (RootedColourChain.toBase k H X).IsHomLift f m := by
  obtain ⟨P, m, hρ, rfl, h₁, h₂⟩ := exists_rootedChainPoint_push hinv hpush hmul hcomp B.point
    (eqToHom B.operation_eq ≫ ColourOperation.toFactorisation.map (f.1 : B.operation ⟶ τ))
    (R := R) f.2
  let m' : B ⟶ ⟨τ, P, hρ⟩ := ⟨f.1, m, by rw [h₁, eqToHom_trans_assoc]; simp⟩
  have e : (RootedColourChain.toBase k H X).map m' = f :=
    Prod.ext rfl ((Category.comp_id _).symm.trans h₂)
  exact ⟨_, m', e.subst (motive := fun t => (RootedColourChain.toBase k H X).IsHomLift t m')
    (IsHomLift.map _ m')⟩

include hpush in
/-- Every morphism of chains with roots over colour operations is cocartesian. -/
theorem rootedColourChain_existsUnique_factor {A B C : RootedColourChain.{u, u + 1} k H X}
    (φ : A ⟶ B) (g : A ⟶ C)
    (w : (RootedColourChain.toBase k H X).obj B ⟶ (RootedColourChain.toBase k H X).obj C)
    (h : (RootedColourChain.toBase k H X).map φ ≫ w = (RootedColourChain.toBase k H X).map g) :
    ∃! m : B ⟶ C, (RootedColourChain.toBase k H X).map m = w ∧ φ ≫ m = g := by
  let o : B.operation ⟶ C.operation := w.1
  have key : ∀ {D E : RootedColourChain.{u, u + 1} k H X} (q : D ⟶ E),
      (RootedChainPoint.Hom.chain q.point).operation = eqToHom D.operation_eq ≫
        ColourOperation.toFactorisation.map q.operation ≫ eqToHom E.operation_eq.symm :=
    fun q => by rw [← q.operation_eq]; simp
  obtain ⟨χ, ⟨h₁, h₂, h₃⟩, huniq⟩ := rootedChainPoint_existsUnique_factor hpush φ.point g.point
    (eqToHom B.operation_eq ≫ ColourOperation.toFactorisation.map o ≫
      eqToHom C.operation_eq.symm) w.2
    (by
      rw [key φ, key g, ← show φ.operation ≫ o = g.operation from congrArg Prod.fst h,
        Functor.map_comp]
      simp)
    (congrArg Prod.snd h)
  refine ⟨⟨o, χ, by rw [h₁]; simp⟩, ⟨Prod.ext rfl h₂,
    RootedColourChain.Hom.ext' (congrArg Prod.fst h) h₃⟩, ?_⟩
  rintro m ⟨hm, hm'⟩
  have hop : m.operation = o := congrArg Prod.fst hm
  refine RootedColourChain.Hom.ext' hop
    (huniq m.point ⟨?_, congrArg Prod.snd hm, congrArg RootedColourChain.Hom.point hm'⟩)
  rw [key m, hop]

end Hypotheses

end LanglandsSpectral
