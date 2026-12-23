import Canon.Lemmas.LanglandsTheory.Hecke.CrossRoots.Fibrations
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.KeptCorrespond
import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.ChainBase
import Canon.Lemmas.LanglandsTheory.Hecke.SegalSquare.ColourGlue
import Canon.Lemmas.LanglandsTheory.Hecke.SegalSquare.ColourRoots
import Canon.Lemmas.LanglandsTheory.Hecke.SegalSquare.ModuleObjects
import Canon.Lemmas.LanglandsTheory.Hecke.SegalSquare.Proofs.ModuleSquare

/-!
# Squares at changed positions under the module for a reductive group

For a reductive group objects correspond at kept positions, chains with roots glue over composites
with kept middle colours, and chains on the curve glue with chains on discs over one colour that is
not kept, roots along with them.  So the squares of operations at changed positions under the
module are pullbacks of objects of chains.

## Main results

* `LanglandsTheory.Hecke.isObjectPullback_module_of_reductive`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet InfinityCat DerivedGeometry MonoidalCategory
open ClassicalLanglands LanglandsStatement LanglandsStatement.HeckeActionOperad LanglandsSpectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Hecke

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

include hH in
/-- **Squares at changed positions under the module are pullbacks of objects of chains** for a
reductive group. -/
theorem isObjectPullback_module_of_reductive
    {a b z : HeckeActionOperad.{u + 1}} (h : a ⟶ b) (g : b ⟶ z)
    (d : Fin (toFinPtd.obj b).card)
    (hd : positionMap toFinPtd g d = some (ModuleOperation.modulePosition z))
    (hk : ¬ HeckeSteps.IsKeptPosition h d)
    (hothers : ∀ d', positionMap toFinPtd g d' = some (ModuleOperation.modulePosition z) →
      d' ≠ d → HeckeSteps.IsKeptPosition h d')
    (e : (⟨a, z, h ≫ g, ModuleOperation.modulePosition z⟩ : Operation toFinPtd.{u + 1}) ⟶
      ⟨b, z, g, ModuleOperation.modulePosition z⟩)
    (f : (⟨a, z, h ≫ g, ModuleOperation.modulePosition z⟩ : Operation toFinPtd.{u + 1}) ⟶
      ⟨a, b, h, d⟩)
    (e' : (⟨a, b, h, d⟩ : Operation toFinPtd.{u + 1}) ⟶ ⟨b, b, 𝟙 b, d⟩)
    (f' : (⟨b, z, g, ModuleOperation.modulePosition z⟩ : Operation toFinPtd.{u + 1}) ⟶
      ⟨b, b, 𝟙 b, d⟩)
    (he₁ : e.pre = h) (he₂ : e.post = 𝟙 z) (hf₁ : f.pre = 𝟙 a) (hf₂ : f.post = g)
    (he₁' : e'.pre = h) (he₂' : e'.post = 𝟙 b) (hf₁' : f'.pre = 𝟙 b) (hf₂' : f'.post = g) :
    IsObjectPullback (HeckeChain.toBase χ hχ) e f e' f' := by
  obtain ⟨hL, hG⟩ := leftFibrations_chains (X := X) hH
  have hpush : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
      {D : RootSet A.operation} {E : RootSet B.operation}
      (h : RootSet.IsComap f.operation D E),
      ∃ p : A.RunDet D →ₛₗ[f.map.hom.toRingHom] B.RunDet E,
        Submodule.span B.algebra (Set.range p) = ⊤ ∧
          ∀ x y, ChainPoint.IsRunPushed f h x y ↔ y = p x :=
    fun {_ _} f {_ _} h => exists_runPushMap hH f h
  have hcomp : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
      {D₁ D₂ D₃ : RootSet A.operation} {E₁ E₂ E₃ : RootSet B.operation}
      (h₁ : RootSet.IsComap f.operation D₁ E₁) (h₂ : RootSet.IsComap f.operation D₂ E₂)
      (h₃ : RootSet.IsComap f.operation D₃ E₃) (h : RootSet.IsSplit D₁ D₂ D₃)
      (h' : RootSet.IsSplit E₁ E₂ E₃) {a₁ a₂ a₃ b₁ b₂ b₃},
      ChainPoint.IsRunPushed f h₁ a₁ b₁ → ChainPoint.IsRunPushed f h₂ a₂ b₂ →
        ChainPoint.IsRunPushed f h₃ a₃ b₃ → A.IsRunComposite h a₁ a₂ a₃ →
          B.IsRunComposite h' b₁ b₂ b₃ :=
    fun {_ _} f {_ _ _ _ _ _} h₁ h₂ h₃ h h' {_ _ _ _ _ _} =>
      isRunComposite_of_isRunPushed hH f h₁ h₂ h₃ h h'
  refine isObjectPullback_module (hG L χ hχ)
    (fun h r hr f e₁ e₂ => objectsCorrespond_kept χ hχ (exists_isHomLift_of_leftFibrations hL)
      (existsUnique_factor_of_leftFibrations hL) (invertible_runDet_chainPoint (X := X) hH) hpush
      (fun P _ _ _ h => RunMul.exists_runCompositeMap hH P h) hcomp _ h r hr f
      e₁ e₂)
    (fun h g hk P Q E pE qE _ _ hP hQ hE h₁ h₂ _ =>
      SegalSquare.exists_moduleObject h g hk P Q E pE qE hP hQ hE h₁ h₂)
    (fun h g c hc hH' hk hm P B₀ E₀ pc qc _ _ hP hB₀ hE₀ h₁ h₂ _ => ?_)
    h g d hd hk hothers e f e' f' he₁ he₂ hf₁ hf₂ he₁' he₂' hf₁' hf₂'
  obtain ⟨C, hC, u₀, vc₀, hu₀, hvc₀, _, _, w⟩ :=
    SegalSquare.exists_colourChain h g hc hH' hk hm.1 pc.chain
      (RootedColourChain.Hom.colourChain qc) hP hB₀ hE₀ h₁ h₂
  exact SegalSquare.exists_rooted_colourObject hχ h g c hc hH' hk hm.1 P B₀ E₀ pc qc hP hB₀ hE₀
    h₂ (fun h => RunMul.exists_runCompositeMap hH _ h) hC u₀ vc₀ hu₀ hvc₀ w

end LanglandsTheory.Hecke

end
