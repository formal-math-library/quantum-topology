/-
The identification of the relative commutants respects adjoints.
-/
import Canon.Lemmas.GJS.Identify
import Canon.Lemmas.PlanarAlgebra.LoopParameterOne

/-!
# The identifications of relative commutants respect adjoints

The isomorphisms of the relative commutants of the tower of levels of boxes onto the levels of
the planar algebra commute with the adjoint: the adjoint of the operator of a combination of
tangles is the operator of the adjoint combination, and the presenting map respects adjoints.
For loop parameter one the levels are the scalars, so that every isomorphism of algebras
commutes with the adjoint.

## Main results

* `PlanarAlgebraB.GJS.IsRep.IsIdent.map_star`: loop parameter greater than one.
* `PlanarAlgebraB.Presentation.IsCStar.algEquiv_map_star_of_loopParameter_eq_one`: loop
  parameter one.
-/

universe u v

namespace PlanarAlgebraB

variable {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, InvolutiveStar (L k)] [∀ k, Ring (P k)]
  [∀ k, StarRing (P k)] [∀ k, Algebra ℂ (P k)] [∀ k, StarModule ℂ (P k)]
  {incl : ∀ k, P k →ₐ[ℂ] P (k + 1)} {Φ : Presentation ℂ L P incl}

namespace GJS.IsRep

variable {δ : ℝ} {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {vec : V L →ₗ[ℂ] K} {π : List (Slice L) → K →L[ℂ] K} {R : IsRep Φ vec π} {h : Std Φ δ}
  {Ω : ∀ i, Subfactor.relativeCommutant (R.tow h 0) (R.tow h i) ≃ₐ[ℂ] P i}

/-- The identification commutes with the adjoint. -/
theorem IsIdent.map_star (hΩ : R.IsIdent h Ω) (hδ : 1 < δ) (i : ℕ)
    (x : Subfactor.relativeCommutant (R.tow h 0) (R.tow h i)) :
    Ω i (star x) = star (Ω i x) := by
  obtain ⟨a, ha, hx⟩ := R.exists_eq_rep h hδ x
  rw [hΩ i a ha x hx, hΩ i (starL a) (starL_mem_hom ha) (star x) ?_, evL_starL Φ h]
  rw [← R.star_elt h ha, StarMemClass.coe_star, hx]
  exact ((R.data h).rep_star _).symm

end GJS.IsRep

/-- In a spherical C*-planar algebra of loop parameter one every isomorphism of algebras onto a
level commutes with the adjoint, all elements being scalars. -/
theorem Presentation.IsCStar.algEquiv_map_star_of_loopParameter_eq_one (hc : Φ.IsCStar)
    (hs : Φ.IsSpherical) (hloop : Φ.loopParameter false = 1) {k : ℕ} {A : Type*} [Ring A]
    [StarRing A] [Algebra ℂ A] [StarModule ℂ A] (Ω : A ≃ₐ[ℂ] P k) (x : A) :
    Ω (star x) = star (Ω x) := by
  obtain ⟨c, hc⟩ := IsCStar.exists_algebraMap_eq_of_loopParameter_eq_one hc hs hloop k (Ω x)
  have hx : x = algebraMap ℂ A c := Ω.injective (by rw [AlgEquiv.commutes, hc])
  rw [hx, Ω.commutes, ← algebraMap_star_comm, Ω.commutes, ← algebraMap_star_comm]

end PlanarAlgebraB
