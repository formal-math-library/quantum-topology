import Canon.Lemmas.LanglandsTheory.DetRatio.PostcompSides
import Canon.Lemmas.LanglandsTheory.DetRatio.PushedReading

/-!
# Readings along morphisms of chains on discs

Semilinear maps of the quotients of sections that send classes of sections to those of their
images along a morphism follow the maps of sides into the square with the pulled back ideal.

## Main results

* `LanglandsTheory.isReadingMap_pushed`
-/

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.SchemeTorsor AlgebraicGeometry.DetCohomology
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra LanglandsStatement LanglandsStatement.RankedDet LanglandsSpectral
open LanglandsStatement.FactorisationOperation LanglandsStatement.ChainPoint

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {A : GlobalChain.{u, w} X (hopfGroup k H)}
  {B B' : ColourChain.{u, w} X (hopfGroup k H)} (f : CrossChain A B) (h : B ⟶ B')
  {L : Set (Label B.chain.operation)} {L' : Set (Label B'.chain.operation)}
  (hsub : labelMap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) '' L' ⊆ L)
  (hcov : ∀ p ∈ (runDisc B.chain L).points,
    testHom (pushDiscHom (ColourChain.Hom.chain h) hsub).map ≫ p ∈
      (runDisc B'.chain L').points)
  {n n₁ n₀ : ChainNode B.chain.operation} {n' n₁' n₀' : ChainNode B'.chain.operation}
  (hL : L.Nonempty) (hL' : L'.Nonempty)

/-- The square of the run below with the pulled back ideal. -/
abbrev postcompPushedHom :
    DiscSquare.Hom (testHom (ChainPoint.Hom.map (ColourChain.Hom.chain h)))
      (runDiscSquare f L n₀) (pushedSquare (pushDiscHom (ColourChain.Hom.chain h) hsub) hcov
        (f.postcomp h) n₀') :=
  liftWithIdeal _ _ (postcompSquareHom f h hsub n₀ n₀') le_rfl

/-- The map of sides into it. -/
abbrev postcompPushedSide (hn : ChainNode.AgreesOff n n₀ L)
    (hn' : ChainNode.AgreesOff n' n₀' L')
    (hle : n.around L ≤ (n'.around L').lift (ChainPoint.Hom.operation (ColourChain.Hom.chain h))) :
    DiscSquare.Side.Hom (postcompPushedHom f h hsub hcov (n₀ := n₀) (n₀' := n₀'))
      (runSide f hL hn) (pushedSide (pushDiscHom (ColourChain.Hom.chain h) hsub) hcov
        (f.postcomp h) hL' hn') :=
  sideLiftWithIdeal _ _ (postcompSquareHom f h hsub n₀ n₀') le_rfl
    (postcompSideHom f h hsub (hL := hL) (hL' := hL') hn hn' hle)

variable {hL hL'} {hn : ChainNode.AgreesOff n n₀ L} {hn₁ : ChainNode.AgreesOff n₁ n₀ L}
  {hn' : ChainNode.AgreesOff n' n₀' L'} {hn₁' : ChainNode.AgreesOff n₁' n₀' L'} {e : ℕ}
  (hle₁ : n₁.around L ≤
    (n₁'.around L').lift (ChainPoint.Hom.operation (ColourChain.Hom.chain h)))

/-- A map sending sections to their images follows the map of sides into the square with the
pulled back ideal, for modules read by the classes of sections. -/
theorem isReadingMap_pushed {T : Type u} [AddCommGroup T] [Module B.chain.algebra T] {T' : Type u}
    [AddCommGroup T'] [Module B'.chain.algebra T']
    {q : ∀ W : (testScheme B.chain.algebra).left.affineOpens, T →ₛₗ[openParam B.chain.algebra W]
      ClassModule (runDiscSquare f L n₀) (runSide f hL hn) (runSide f hL hn₁)
        (adjointComodule k H) e W}
    {q' : ∀ W : (testScheme B'.chain.algebra).left.affineOpens,
      T' →ₛₗ[openParam B'.chain.algebra W]
        ClassModule (pushedSquare (pushDiscHom (ColourChain.Hom.chain h) hsub) hcov
            (f.postcomp h) n₀')
          (pushedSide _ hcov (f.postcomp h) hL' hn') (pushedSide _ hcov (f.postcomp h) hL' hn₁')
          (adjointComodule k H) e W}
    {mk : B.chain.SectionsOn L n₁ → T} {mk' : B'.chain.SectionsOn L' n₁' → T'}
    (hq : Function.Injective (q (runBase B)))
    (hmk : ∀ z, q (runBase B) (mk z) = runClass f hL hn hn₁ e z)
    (hmk' : ∀ z, q' (runBase B') (mk' z) = pushedClass _ hcov (f.postcomp h) hL' hn' hn₁' e z)
    (π : T →ₛₗ[(ChainPoint.Hom.map (ColourChain.Hom.chain h)).hom.toRingHom] T')
    (hπ : ∀ z, π (mk z) = mk' (pushSections (ColourChain.Hom.chain h) hle₁ z)) :
    IsReadingMap (postcompPushedSide f h hsub hcov hL hL' hn₁ hn₁' hle₁) q q' π := fun t x ht => by
  obtain ⟨z, rfl⟩ := surjective_runGlobal f (hL := hL) hn₁ x
  obtain rfl : t = mk z := hq (ht.trans (hmk z).symm)
  rw [hπ]
  exact (hmk' _).trans (congrArg (classMk _ _ _ _ e (runBase B'))
    (discSections_postcompSideHom f h hsub (hL := hL) (hL' := hL') hn₁ hn₁' hle₁ z).symm)

end LanglandsTheory

end
