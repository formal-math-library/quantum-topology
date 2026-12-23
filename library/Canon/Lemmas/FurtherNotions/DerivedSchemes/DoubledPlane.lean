import Canon.Lemmas.FurtherNotions.DerivedSchemes.DoubledPrestack
import Mathlib.Algebra.MvPolynomial.Division

/-!
# The plane with doubled origin

Two copies of the affine plane over `ℚ` glued along the complement of the origin are not affine and
have no affine diagonal, and affine opens that cover them do not meet in affines.

## Main results

* `FurtherNotions.not_exists_isStronglyInitial_doubledPlane`,
  `FurtherNotions.exists_forall_notMem_doubledPlane`
* `FurtherNotions.not_hasAffineDiagonal_doubledPlane`
* `FurtherNotions.exists_not_isAffineSubprestack_inter_doubledPlane`
-/

open CategoryTheory AlgebraicGeometry DerivedGeometry Simplicial InfinityCat SSet MvPolynomial

noncomputable section

namespace FurtherNotions

/-- The complement of the origin in the affine plane over `ℚ`. -/
abbrev awayFromOrigin : (Spec (CommRingCat.of (MvPolynomial (Fin 2) ℚ))).Opens :=
  PrimeSpectrum.basicOpen (X 0) ⊔ PrimeSpectrum.basicOpen (X 1)

/-- It does not contain the origin. -/
theorem awayFromOrigin_ne_top : awayFromOrigin ≠ ⊤ := fun h ↦ by
  have hp := RingHom.ker_isPrime (constantCoeff : MvPolynomial (Fin 2) ℚ →+* ℚ)
  rcases (h ▸ trivial : (⟨_, hp⟩ : PrimeSpectrum (MvPolynomial (Fin 2) ℚ)) ∈ awayFromOrigin) with
    h | h <;> exact h (constantCoeff_X ℚ _)

/-- The first coordinate does not divide the second. -/
theorem not_X_dvd_X : ¬ (X 0 : MvPolynomial (Fin 2) ℚ) ∣ X 1 := fun ⟨p, hp⟩ ↦
  one_ne_zero (α := ℚ) (by simpa using congrArg (eval ![(0 : ℚ), 1]) hp)

/-- **The plane with doubled origin is not affine.** -/
theorem not_exists_isStronglyInitial_doubledPlane :
    ¬ ∃ v : (doubledPrestack awayFromOrigin).points _⦋0⦌, IsStronglyInitial v :=
  not_exists_isStronglyInitial_doubledPrestack (X_ne_zero 0) le_sup_left awayFromOrigin_ne_top

/-- **No affine parts contain all points of the plane with doubled origin.** -/
theorem exists_forall_notMem_doubledPlane {ι : Type*}
    {P : ι → Set ((doubledPrestack awayFromOrigin).points _⦋0⦌)}
    (hP : ∀ i {x y}, Edge x y → x ∈ P i → y ∈ P i) (haff : ∀ i, IsAffineSubprestack (P i)) :
    ∃ x, ∀ i, x ∉ P i :=
  exists_forall_notMem_doubledPrestack (X_ne_zero 0) le_sup_left awayFromOrigin_ne_top hP haff

/-- **The plane with doubled origin has no affine diagonal.** -/
theorem not_hasAffineDiagonal_doubledPlane :
    ¬ HasAffineDiagonal (doubledPrestack awayFromOrigin).proj :=
  not_hasAffineDiagonal_doubledPrestack X_prime not_X_dvd_X le_sup_left le_sup_right
    awayFromOrigin_ne_top

/-- **Affine opens that cover the plane with doubled origin do not meet in affines.** -/
theorem exists_not_isAffineSubprestack_inter_doubledPlane {ι : Type*}
    {P : ι → Set ((doubledPrestack awayFromOrigin).points _⦋0⦌)}
    (hP : ∀ i, IsZariskiOpen (animatedAlgebras.piZero _) (doubledPrestack awayFromOrigin).proj
      (P i) ∧ IsAffineSubprestack (P i))
    (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero _)
      (doubledPrestack awayFromOrigin).proj x) → ∃ i, x ∈ P i) :
    ∃ i j, ¬ IsAffineSubprestack (P i ∩ P j) :=
  exists_not_isAffineSubprestack_inter_doubledPrestack X_prime not_X_dvd_X le_sup_left le_sup_right
    awayFromOrigin_ne_top hP hcov

end FurtherNotions

end
