/-
The space completed by the ideal points of a system of balls, for horoballs.
-/
import Canon.Lemmas.ExtendedBloch.CuspChains
import Canon.Lemmas.Hyperbolic.CuspCompactificationSpace

/-!
# Hyperbolic space completed by parabolic fixed points

A system of balls at the parabolic fixed points of a group of isometries adds these points to
hyperbolic space. When the deep neighbourhoods of a point are the sets containing a horoball at it,
the completed space is hyperbolic space with the parabolic fixed points in the horoball topology.

## Main definitions and results

* `Published3.Links.BallSystemHat.homeomorph`
* `Published3.Links.BallSystemHat.homeomorph_incl`
* `Published3.Links.BallSystemHat.homeomorph_ideal`
-/

noncomputable section

open CuspChains Hyperbolic
open scoped MatrixGroups OnePoint

namespace Published3.Links.BallSystemHat

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {G : Type*} [Group G]
  [MulAction G UpperHalfSpace] [MulAction G {p : OnePoint ℂ // IsParabolicFixedPoint Γ p}]
  {S : BallSystem G UpperHalfSpace {p : OnePoint ℂ // IsParabolicFixedPoint Γ p}}

/-- **The completed space is hyperbolic space with the parabolic fixed points**, when the deep
neighbourhoods of a point are the sets containing a horoball at it. -/
def homeomorph (h : ∀ p U, U ∈ S.nhd p ↔
    ∃ A : SL(2, ℂ), moebiusAtInfinity A ∞ = p.1 ∧ horoball A ⊆ U) :
    S.Hat ≃ₜ CuspidalHalfSpace Γ where
  toEquiv := Equiv.refl (UpperHalfSpace ⊕ {p : OnePoint ℂ // IsParabolicFixedPoint Γ p})
  continuous_toFun := continuous_def.2 fun _ hU =>
    ⟨(CuspidalHalfSpace.isOpen_iff.1 hU).1,
      fun p hp => (h p _).2 ((CuspidalHalfSpace.isOpen_iff.1 hU).2 p hp)⟩
  continuous_invFun := continuous_def.2 fun _ hU =>
    CuspidalHalfSpace.isOpen_iff.2 ⟨hU.1, fun p hp => (h p _).1 (hU.2 p hp)⟩

variable (h : ∀ p U, U ∈ S.nhd p ↔
  ∃ A : SL(2, ℂ), moebiusAtInfinity A ∞ = p.1 ∧ horoball A ⊆ U)

/-- The homeomorphism is the identity on hyperbolic space. -/
@[simp]
theorem homeomorph_incl (x : UpperHalfSpace) :
    homeomorph h (S.incl x) = CuspidalHalfSpace.ofPoint x :=
  rfl

/-- The homeomorphism is the identity on the parabolic fixed points. -/
@[simp]
theorem homeomorph_ideal (p : {p : OnePoint ℂ // IsParabolicFixedPoint Γ p}) :
    homeomorph h (S.ideal p) = CuspidalHalfSpace.ofCusp p :=
  rfl

end Published3.Links.BallSystemHat

end
