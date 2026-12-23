import Canon.Lemmas.LanglandsTheory.DetRatio.RunDiscSquare
import Canon.Lemmas.LanglandsSpectral.HK.DetTorsion.SquareMap

/-!
# Classes of a run over the algebra of the discs

The class of a section on the disc of a run is semilinear over the algebra, read as the functions
on the base; it identifies the sections at a node modulo the stage with the classes over the
whole base.

## Main definitions

* `LanglandsTheory.runParamHom`: the algebra as functions on the whole base.
* `LanglandsTheory.runClassLinear`, `LanglandsTheory.range_runClassLinear`

## Main results

* `LanglandsTheory.runClass_smul`
-/

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.SchemeTorsor ClassicalLanglands HopfAlgebra LanglandsStatement
open LanglandsStatement.RankedDet LanglandsSpectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {A : GlobalChain.{u, w} X (hopfGroup k H)}
  {B : ColourChain.{u, w} X (hopfGroup k H)}

/-- The classes over the whole base are a module over all functions there. -/
instance moduleClassTop {S : Over (Spec (CommRingCat.of k))} [IsAffine S.left]
    {c : DiscSquare H (X ⊗ S)} {F F' : c.Side} {V : FDComod.{u, u} k H} {M : ℕ} :
    Module Γ(S.left, (⊤ : S.left.Opens))
      (ClassModule c F F' V M ⟨⊤, isAffineOpen_top S.left⟩) :=
  (fun W : S.left.affineOpens =>
    (inferInstance : Module Γ(S.left, W.1) (ClassModule c F F' V M W)))
    ⟨⊤, isAffineOpen_top S.left⟩

variable (B) in
/-- The algebra of the discs as the functions on the whole base. -/
abbrev runParamHom : B.chain.algebra →+* Γ((testScheme B.chain.algebra).left, (runBase B).1) :=
  (Scheme.ΓSpecIso (CommRingCat.of B.chain.algebra)).inv.hom

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- Every function on the whole base is an element of the algebra, once. -/
theorem bijective_runParamHom : Function.Bijective (runParamHom B) :=
  ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of B.chain.algebra)).inv

instance : RingHomSurjective (runParamHom B) :=
  ⟨bijective_runParamHom.2⟩

variable (f : CrossChain A B) {L : Set (FactorisationOperation.Label B.chain.operation)}
  {n n' n₀ : ChainNode B.chain.operation} (hL : L.Nonempty)
  (h : ChainNode.AgreesOff n n₀ L) (h' : ChainNode.AgreesOff n' n₀ L)

omit [Algebra.FiniteType k H] in
variable (L n₀) in
/-- Functions on the base act on the disc as the elements of the algebra do. -/
theorem discBaseHom_runParamHom (a : B.chain.algebra) :
    discBaseHom (runDiscSquare f L n₀) (runBase B) (runParamHom B a) =
      runFunctions f L n₀ ((runDisc B.chain L).baseHom a) :=
  appLE_runParam B L a

/-- **The class of a multiple is the multiple of the class.** -/
theorem runClass_smul (e : ℕ) (a : B.chain.algebra) (t : B.chain.SectionsOn L n') :
    runClass f hL h h' e (a • t) = runParamHom B a • runClass f hL h h' e t := by
  refine Eq.trans ?_ (smul_classMk (adjointComodule k H) (W := runBase B) (runParamHom B a)
    (runBaseSection f hL h' t)).symm
  refine congrArg (classMk (runDiscSquare f L n₀) (runSide f hL h) (runSide f hL h')
    (adjointComodule k H) e (runBase B)) ?_
  exact (runGlobal_smul f (hL := hL) h' ((runDisc B.chain L).baseHom a) t).trans
    (congrArg (fun r : Γ((runDiscSquare f L n₀).D.left, (⊤ : (runDiscSquare f L n₀).D.left.Opens))
      => r • runGlobal f hL h' t) (discBaseHom_runParamHom f L n₀ a).symm)

/-- The class of a section on the disc, semilinearly over the algebra. -/
def runClassLinear (e : ℕ) : B.chain.SectionsOn L n' →ₛₗ[runParamHom B]
    ClassModule (runDiscSquare f L n₀) (runSide f hL h) (runSide f hL h') (adjointComodule k H) e
      (runBase B) where
  toFun := runClass f hL h h' e
  map_add' := runClass_add f (hL := hL) h h' e
  map_smul' := runClass_smul f hL h h' e

/-- The semilinear class is the class. -/
theorem runClassLinear_apply (e : ℕ) (t : B.chain.SectionsOn L n') :
    runClassLinear f hL h h' e t = runClass f hL h h' e t :=
  rfl

/-- The kernel of the class is the stage. -/
theorem ker_runClassLinear (hn : ChainNode.AgreesOff n n' L) (e : ℕ) :
    (runClassLinear f hL h h' e).ker =
      ((powerStage (B.chain.graphsSumIdeal L) (B.chain.agreeing hn) e).map
        (LinearMap.snd _ _ _)).restrictScalars B.chain.algebra :=
  Submodule.ext fun t => runClass_eq_zero f (hL := hL) h h' hn e t

/-- The semilinear class is onto. -/
theorem range_runClassLinear (e : ℕ) : (runClassLinear f hL h h' e).range = ⊤ :=
  LinearMap.range_eq_top.2 (surjective_runClass f (hL := hL) h h' e)

end LanglandsTheory

end
