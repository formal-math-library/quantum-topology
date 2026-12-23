import Canon.Lemmas.LanglandsTheory.SegalLocal.ColourMorphisms
import Canon.Lemmas.LanglandsTheory.SegalLocal.GluedRoots

/-!
# Chains glued along squares of operations have roots

Over a square of operations along which chains glue, roots on the parts of a glued chain give
roots on it, with morphisms to the parts that agree over the common one.  The squares at a changed
colour are such squares.

## Main results

* `LanglandsTheory.exists_roots_of_square`
* `LanglandsTheory.Hecke.subsingleton_comap_changedColour`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry InfinityCat ClassicalLanglands LanglandsStatement
open LanglandsStatement.FactorisationOperation
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

/-- Morphisms named by equal operations have runs of one input over alike. -/
theorem subsingleton_comap_of_eq {ρY ρV ρY' ρV' : FactorisationOperation.{w}} {opy : ρY ⟶ ρV}
    (h : ∀ G : RootSet ρV, G.carrier.Subsingleton → (RootSet.comap opy G).carrier.Subsingleton)
    (eY : ρY' = ρY) (eV : ρV' = ρV) {opy' : ρY' ⟶ ρV'}
    (hpy : opy' = eqToHom eY ≫ opy ≫ eqToHom eV.symm) (G : RootSet ρV')
    (hG : G.carrier.Subsingleton) : (RootSet.comap opy' G).carrier.Subsingleton := by
  subst eY eV
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hpy
  subst hpy
  exact h G hG

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hinv : ∀ (A : ChainPoint.{u, u + 1} X (hopfGroup k H)) (D : RootSet A.operation),
    Module.Invertible A.algebra (A.RunDet D))
  (hpush : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    {D : RootSet A.operation} {E : RootSet B.operation}
    (h : RootSet.IsComap f.operation D E),
    ∃ p : A.RunDet D →ₛₗ[f.map.hom.toRingHom] B.RunDet E,
      Submodule.span B.algebra (Set.range p) = ⊤ ∧
        ∀ x y, ChainPoint.IsRunPushed f h x y ↔ y = p x)
  (hmul : ∀ (P : ChainPoint.{u, u + 1} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet P.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃),
    ∃ c : P.RunDet D₁ ⊗[P.algebra] P.RunDet D₂ →ₗ[P.algebra] P.RunDet D₃,
      Function.Bijective c ∧ ∀ a₁ a₂ a₃, P.IsRunComposite h a₁ a₂ a₃ ↔ a₃ = c (a₁ ⊗ₜ a₂))
  (hcomp : ∀ {P Q : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
    {D₁ D₂ D₃ : RootSet P.operation} {E₁ E₂ E₃ : RootSet Q.operation}
    (h₁ : RootSet.IsComap f.operation D₁ E₁) (h₂ : RootSet.IsComap f.operation D₂ E₂)
    (h₃ : RootSet.IsComap f.operation D₃ E₃) (h : RootSet.IsSplit D₁ D₂ D₃)
    (h' : RootSet.IsSplit E₁ E₂ E₃) {a₁ a₂ a₃ b₁ b₂ b₃},
    ChainPoint.IsRunPushed f h₁ a₁ b₁ → ChainPoint.IsRunPushed f h₂ a₂ b₂ →
      ChainPoint.IsRunPushed f h₃ a₃ b₃ → P.IsRunComposite h a₁ a₂ a₃ →
        Q.IsRunComposite h' b₁ b₂ b₃)
  (hassoc : ∀ (P : ChainPoint.{u, u + 1} X (hopfGroup k H))
    {D₁ D₂ D₃ D₁₂ D₂₃ D : RootSet P.operation} (h₁₂ : RootSet.IsSplit D₁ D₂ D₁₂)
    (h : RootSet.IsSplit D₁₂ D₃ D) (h₂₃ : RootSet.IsSplit D₂ D₃ D₂₃)
    (h' : RootSet.IsSplit D₁ D₂₃ D) {a₁ a₂ a₃ a₁₂ a₂₃ a},
    P.IsRunComposite h₁₂ a₁ a₂ a₁₂ → P.IsRunComposite h a₁₂ a₃ a →
      P.IsRunComposite h₂₃ a₂ a₃ a₂₃ → P.IsRunComposite h' a₁ a₂₃ a)
  (hswap : ∀ (P : ChainPoint.{u, u + 1} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet P.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃) (h' : RootSet.IsSplit D₂ D₁ D₃) {a₁ a₂ a₃},
    P.IsRunComposite h a₁ a₂ a₃ → P.IsRunComposite h' a₂ a₁ a₃)
  {ρ ρU ρY ρV : FactorisationOperation.{u + 1}} {ou : ρ ⟶ ρU} {ov : ρ ⟶ ρY} {opu : ρU ⟶ ρV}
  {opy : ρY ⟶ ρV} (hG : IsGluingSquare ou ov opu opy)
  (hV : ∀ G : RootSet ρV, G.carrier.Subsingleton → (RootSet.comap opy G).carrier.Subsingleton)

include hinv hpush hmul hcomp hassoc hswap hG hV in
/-- **A chain glued along a square from chains with roots has roots**, with morphisms to the parts
that agree over the common one. -/
theorem exists_roots_of_square {U Y V : RootedChainPoint.{u, u + 1} k H X} (ψu : U ⟶ V)
    (ψy : Y ⟶ V) (P : ChainPoint.{u, u + 1} X (hopfGroup k H)) (cu : ChainPoint.Hom P U.chain)
    (cv : ChainPoint.Hom P Y.chain) (eP : P.operation = ρ) (eU : U.chain.operation = ρU)
    (eY : Y.chain.operation = ρY) (eV : V.chain.operation = ρV)
    (hu : (RootedChainPoint.Hom.chain ψu).operation = eqToHom eU ≫ opu ≫ eqToHom eV.symm)
    (hy : (RootedChainPoint.Hom.chain ψy).operation = eqToHom eY ≫ opy ≫ eqToHom eV.symm)
    (hcu : cu.operation = eqToHom eP ≫ ou ≫ eqToHom eU.symm)
    (hcv : cv.operation = eqToHom eP ≫ ov ≫ eqToHom eY.symm)
    (hmu : IsIso cu.map) (hmv : IsIso cv.map) (_ : IsIso (RootedChainPoint.Hom.chain ψu).map)
    (hmy : IsIso (RootedChainPoint.Hom.chain ψy).map)
    (hsq : ChainPoint.Hom.comp cu (RootedChainPoint.Hom.chain ψu) =
      ChainPoint.Hom.comp cv (RootedChainPoint.Hom.chain ψy)) :
    ∃ (W : RootedChainPoint.{u, u + 1} k H X) (i : ChainPoint.Hom W.chain P) (φu : W ⟶ U)
      (φy : W ⟶ Y), (∃ e : W.chain.operation = P.operation, i.operation = eqToHom e) ∧
        (∃ e : W.chain.algebra = P.algebra, i.map = eqToHom e) ∧
        RootedChainPoint.Hom.chain φu = ChainPoint.Hom.comp i cu ∧
        RootedChainPoint.Hom.chain φy = ChainPoint.Hom.comp i cv ∧ φu ≫ ψu = φy ≫ ψy := by
  have hG' := hG.of_eq eP eU eY eV (ou' := cu.operation) (ov' := cv.operation)
    (opu' := (RootedChainPoint.Hom.chain ψu).operation)
    (opy' := (RootedChainPoint.Hom.chain ψy).operation) hcu hcv hu hy
  obtain ⟨W, rfl, φu, φy, hφu, hφy, h⟩ := exists_rootedPoint_of_gluing hinv hpush hmul hcomp
    (subsingleton_comap_of_eq hV eY eV hy) cu cv hsq hG'.exists_run hG'.overRun hG'.afterRun
    hassoc hswap
  exact ⟨W, ChainPoint.Hom.id W.chain, φu, φy, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, hφu, hφy, h⟩

namespace Hecke

open LanglandsStatement.HeckeActionOperad

/-- Of the parts at a colour, that after has one input over a run of one input of the common. -/
theorem subsingleton_comap_changedColour {b z : HeckeActionOperad.{u + 1}} {g : b ⟶ z}
    {d : Fin b.points.index.card} {c : Fin z.points.index.card}
    {f' : (⟨b, z, g, c⟩ : ColourOperation.{u + 1}) ⟶ ⟨b, b, 𝟙 b, d⟩} (hf₁' : f'.pre = 𝟙 b)
    (G : RootSet (ColourOperation.toFactorisation.obj (⟨b, b, 𝟙 b, d⟩ : ColourOperation.{u + 1})))
    (hG : G.carrier.Subsingleton) :
    (RootSet.comap (ColourOperation.toFactorisation.map f') G).carrier.Subsingleton :=
  subsingleton_comap_of_pre_id (congrArg (fun m => m.points) hf₁') G hG

end Hecke

end LanglandsTheory

end
