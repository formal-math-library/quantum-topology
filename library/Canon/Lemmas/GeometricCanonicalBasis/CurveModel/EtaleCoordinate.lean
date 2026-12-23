import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.Unramified.LocalStructure

/-!
# Étale coordinates on smooth curves

A smooth algebra over a ring `R` is locally étale over an affine space over `R`. The dimension of
this space is one if the generic points of the algebra are étale over a line.

## Main results

* `exists_etale_aeval`: étale coordinates.
-/

universe u

open TensorProduct Polynomial Module

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- An affine space is a line if some nonempty scheme is étale over both. -/
theorem eq_one_of_formallyEtale {R D : Type*} [CommRing R] [CommRing D] [Nontrivial D] [Algebra R D]
    [Algebra R[X] D] [IsScalarTower R R[X] D] [Algebra.FormallyEtale R[X] D] {n : ℕ}
    [Algebra (MvPolynomial (Fin n) R) D] [IsScalarTower R (MvPolynomial (Fin n) R) D]
    [Algebra.FormallyEtale (MvPolynomial (Fin n) R) D] : n = 1 := by
  let b := ((KaehlerDifferential.mvPolynomialBasis R (Fin n)).baseChange D).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R (MvPolynomial (Fin n) R) D)
  let b' := (((Basis.singleton Unit R[X]).map
    (KaehlerDifferential.polynomialEquiv R).symm).baseChange D).map
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R R[X] D)
  simpa using Fintype.card_congr (b.indexEquiv b')

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Let `C` be a smooth algebra over `R` and `F` an algebra over `C` that is formally étale over `C`
and over a line over `R`. Then `C` is locally étale over a line over `R`. -/
theorem exists_etale_aeval {R C : Type u} (F : Type*) [CommRing R] [CommRing C] [CommRing F]
    [Algebra R C] [Algebra.Smooth R C] [Algebra C F] [Algebra R F] [IsScalarTower R C F]
    [FaithfulSMul C F] [Algebra.FormallyEtale C F] [Algebra R[X] F] [IsScalarTower R R[X] F]
    [Algebra.FormallyEtale R[X] F] (P : Ideal C) [P.IsPrime] :
    ∃ g ∉ P, ∃ u : Localization.Away g,
      (aeval u : R[X] →ₐ[R] Localization.Away g).toRingHom.Etale := by
  obtain ⟨g, hg, n, _, _, _⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := R) (p := P)
  let Cg := Localization.Away g
  let D := Cg ⊗[C] F
  let M := Algebra.algebraMapSubmonoid F (Submonoid.powers g)
  have : IsLocalization M D := inferInstance
  have : Algebra.FormallyEtale F D := .of_isLocalization M
  let : Algebra R[X] D := Algebra.compHom _ (algebraMap R[X] F)
  have : IsScalarTower R[X] F D := .of_algebraMap_eq' rfl
  have : Algebra.FormallyEtale R[X] D := .comp R[X] F D
  have : IsScalarTower R R[X] D := .of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R[X] F D, ← IsScalarTower.algebraMap_apply R R[X] F,
      IsScalarTower.algebraMap_apply R C F, IsScalarTower.algebraMap_apply R C D]
    exact IsScalarTower.algebraMap_apply C F D _
  have : Algebra.FormallyEtale (MvPolynomial (Fin n) R) D := .comp _ Cg D
  have : Nontrivial D := by
    rw [← not_subsingleton_iff_nontrivial, IsLocalization.subsingleton_iff (M := M)]
    rintro ⟨_, ⟨m, rfl⟩, h⟩
    have h0 : g ^ m = 0 := FaithfulSMul.algebraMap_injective C F (h.trans (map_zero _).symm)
    exact hg (Ideal.IsPrime.mem_of_pow_mem inferInstance m (h0 ▸ P.zero_mem))
  obtain rfl : n = 1 := eq_one_of_formallyEtale (R := R) (D := D)
  let e := (MvPolynomial.uniqueAlgEquiv R (Fin 1)).symm
  refine ⟨g, hg, algebraMap (MvPolynomial (Fin 1) R) Cg (.X 0), ?_⟩
  have h : (aeval (algebraMap (MvPolynomial (Fin 1) R) Cg (.X 0)) : R[X] →ₐ[R] Cg) =
      (IsScalarTower.toAlgHom R (MvPolynomial (Fin 1) R) Cg).comp e.toAlgHom :=
    Polynomial.algHom_ext (by simp [e])
  rw [h]
  exact RingHom.Etale.stableUnderComposition (e : R[X] →+* MvPolynomial (Fin 1) R) _
    (.of_bijective e.bijective) (RingHom.etale_algebraMap.2 inferInstance)

end ComparisonTheorems.GeometricCanonicalBasis
