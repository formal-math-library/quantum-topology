import Canon.Lemmas.LanglandsTheory.DetRatio.IdealChange
import Canon.Lemmas.LanglandsTheory.DetRatio.SquareRatioBaseChange

/-!
# Ratios along lifted maps of squares

A map of disc squares respecting the lattices of three sides lifts to the square with another
ideal.  The ratio above is carried to the ratio in that square.

## Main results

* `LanglandsTheory.IsSquareRatio.semilinearMap_eq_lift`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.DetCohomology AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra Module LanglandsStatement LanglandsStatement.RankedDet LanglandsSpectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {R₀ R : CommAlgCat.{u} k} {ν : R₀ ⟶ R} {c₀ : DiscSquare H (X ⊗ testScheme R₀)}
  {c : DiscSquare H (X ⊗ testScheme R)} {I : (X ⊗ testScheme R).left.IdealSheafData}
  {hI : IsDiscAlong c.j I} {hs : I.support.compl = c.I.support.compl}
  {φ : DiscSquare.Hom (testHom ν) c₀ c} {hle₀ : c₀.I.comap (X ◁ testHom ν).left ≤ I}
  {E₀ F₀ G₀ : c₀.Side} {E F G : c.Side}
  {gE : DiscSquare.Side.Hom φ E₀ E} {gF : DiscSquare.Side.Hom φ F₀ F}
  {gG : DiscSquare.Side.Hom φ G₀ G} {M M₁ M₂ N₁ N₂ K₁ K₂ : ℕ}
  {hF₀ : E₀.IsLattice F₀ (adjointComodule k H) M M₁}
  {hG₀ : E₀.IsLattice G₀ (adjointComodule k H) M M₂}
  {hF : E.IsLattice F (adjointComodule k H) M K₁} {hG : E.IsLattice G (adjointComodule k H) M K₂}
  {hF' : (sideWithIdeal c hI hs E).IsLattice (sideWithIdeal c hI hs F) (adjointComodule k H) M N₁}
  {hG' : (sideWithIdeal c hI hs E).IsLattice (sideWithIdeal c hI hs G) (adjointComodule k H) M N₂}
  {U₀ U₁ : X.left.affineOpens}
  {T T₁ T' T₁' : Type u} [AddCommGroup T] [Module R₀ T] [AddCommGroup T₁] [Module R₀ T₁]
  [AddCommGroup T'] [Module R T'] [AddCommGroup T₁'] [Module R T₁']
  [Module.Finite R₀ T] [Module.Projective R₀ T] [Module.Finite R₀ T₁] [Module.Projective R₀ T₁]
  [Module.Finite R T'] [Module.Projective R T'] [Module.Finite R T₁'] [Module.Projective R T₁']
  {q : ∀ W : (testScheme R₀).left.affineOpens,
    T →ₛₗ[openParam R₀ W] ClassModule c₀ E₀ F₀ (adjointComodule k H) M W}
  {q₁ : ∀ W : (testScheme R₀).left.affineOpens,
    T₁ →ₛₗ[openParam R₀ W] ClassModule c₀ E₀ G₀ (adjointComodule k H) M W}
  {q' : ∀ W : (testScheme R).left.affineOpens,
    T' →ₛₗ[openParam R W] ClassModule (withIdeal c hI hs) (sideWithIdeal c hI hs E)
      (sideWithIdeal c hI hs F) (adjointComodule k H) M W}
  {q₁' : ∀ W : (testScheme R).left.affineOpens,
    T₁' →ₛₗ[openParam R W] ClassModule (withIdeal c hI hs) (sideWithIdeal c hI hs E)
      (sideWithIdeal c hI hs G) (adjointComodule k H) M W}
  {π : T →ₛₗ[ν.hom.toRingHom] T'} {π₁ : T₁ →ₛₗ[ν.hom.toRingHom] T₁'}
  {L : StackLine (bunStack X (hopfGroup k H))} {hcov : U₀.1 ⊔ U₁.1 = ⊤} {ev : DetEval L U₀ U₁}
  {a : L.module (sideObj F₀) →ₗ[R₀] L.module (sideObj G₀)}
  {a' : L.module (sideObj F) →ₗ[R] L.module (sideObj G)} {n : ℕ}
  {ψ : ⋀[R₀]^n T →ₗ[R₀] ⋀[R₀]^n T₁} {ψ' : ⋀[R]^n T' →ₗ[R] ⋀[R]^n T₁'}

/-- **The ratio above is carried to that in the square with the other ideal.** -/
theorem IsSquareRatio.semilinearMap_eq_lift
    (hgF : IsLatticeHom gE gF (adjointComodule k H) hF₀ hF)
    (hgG : IsLatticeHom gE gG (adjointComodule k H) hG₀ hG)
    (hT : ∀ p, rankAtStalk (R := R₀) T p = n) (hT₁ : ∀ p, rankAtStalk (R := R₀) T₁ p = n)
    (hT' : ∀ p, rankAtStalk (R := R) T' p = n) (hT₁' : ∀ p, rankAtStalk (R := R) T₁' p = n)
    (hq : IsClassReading q) (hq₁ : IsClassReading q₁) (hq' : IsClassReading q')
    (hq₁' : IsClassReading q₁') (hπ : IsReadingMap (sideLiftWithIdeal hI hs φ hle₀ gF) q q' π)
    (hπ₁ : IsReadingMap (sideLiftWithIdeal hI hs φ hle₀ gG) q₁ q₁' π₁)
    (hsp : Submodule.span R (Set.range π) = ⊤) (hsp₁ : Submodule.span R (Set.range π₁) = ⊤)
    (ha : L.Carries (sideMap gF) (sideMap gG) a a')
    (hψ : IsSquareRatio hcov ev hF₀ hG₀ q q₁ n a ψ)
    (hψ' : IsSquareRatio hcov ev hF' hG' q' q₁' n a' ψ') (z : ⋀[R₀]^n T) :
    ψ' (semilinearMap ν.hom.toRingHom n π z) = semilinearMap ν.hom.toRingHom n π₁ (ψ z) :=
  hψ.semilinearMap_eq hcov ev (isLatticeHom_sideLiftWithIdeal hI hs φ hle₀ hgF hF')
    (isLatticeHom_sideLiftWithIdeal hI hs φ hle₀ hgG hG') hT hT₁ hT' hT₁' hq hq₁ hq' hq₁' hπ hπ₁
    hsp hsp₁ ha hψ' z

end LanglandsTheory

end
