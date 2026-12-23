/-
Smooth base change for the cohomology of roots of unity.
-/
import Canon.Lemmas.GeometricCanonicalBasis.SmoothBaseChange.AffineSpace

/-!
# Smooth base change

Let `A → C` be a local homomorphism of rings that is locally the composition of a smooth and a
weakly étale one. Suppose that all étale covers of `A` and `C` split and that the idempotents of `C`
come from `A`. Then `D` and `D ⊗ C` have the same cohomology of roots of unity, for every algebra
`D` over `A`. If `A` and `C` are functions on objects of the pro-étale sites of two schemes `X` and
`X'` with a smooth morphism from `X'` to `X`, this compares direct images along a morphism to `X`
with those along its base change to `X'`.

## Main results

* `isTorsionEquiv_includeLeft_of_smooth`: smooth base change.
-/

universe u v

open TensorProduct StatementNotions StatementNotions.EtaleCohomology
open Algebra.TensorProduct (includeLeft)

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- Algebras isomorphic to a weakly étale algebra are weakly étale. -/
theorem weaklyEtale_of_algEquiv {R S S' : Type u} [CommRing R] [CommRing S] [CommRing S']
    [Algebra R S] [Algebra R S'] [Algebra.WeaklyEtale R S] (e : S ≃ₐ[R] S') :
    Algebra.WeaklyEtale R S' := by
  let : Algebra S S' := e.toRingHom.toAlgebra
  have : IsScalarTower R S S' := .of_algebraMap_eq fun r => (e.commutes r).symm
  have : Algebra.Etale S S' := .of_equiv (A := S) { e with commutes' := fun _ => rfl }
  exact .trans R S S'

variable {k : Type u} [Field k] [IsAlgClosed k] (J : UnitsResolution.{u, v} k) {N : ℕ}
  (hN : (N : k) ≠ 0)

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
include hN in
/-- **Smooth base change** for the cohomology of roots of unity. -/
theorem isTorsionEquiv_includeLeft_of_smooth (A C : Type u) [CommRing A] [CommRing C]
    [HasEtaleSections A] [HasEtaleSections C] [Algebra k A] [Algebra A C]
    [IsLocalHom (algebraMap A C)]
    (hC : ∀ c : C, IsIdempotentElem c → ∃ a : A, IsIdempotentElem a ∧ algebraMap A C a = c)
    (h : ∀ q : Ideal C, q.IsMaximal → ∃ c ∉ q, ∃ (C' R : Type u) (_ : CommRing C') (_ : CommRing R)
      (_ : Algebra C C') (_ : Algebra A C') (_ : Algebra A R) (_ : Algebra R C'),
      IsScalarTower A C C' ∧ IsScalarTower A R C' ∧ IsLocalization.Away c C' ∧
        Algebra.Smooth A R ∧ Algebra.WeaklyEtale R C')
    (D : Type u) [CommRing D] [Algebra k D] [Algebra A D] [IsScalarTower k A D] :
    J.IsTorsionEquiv N (includeLeft : D →ₐ[k] D ⊗[A] C) := by
  refine FlasqueComplex.isTorsionEquiv_of_isStrictLocalization (A := D) (A' := D ⊗[A] C)
    fun E S _ _ _ _ _ _ _ _ _ hS _ _ _ => ?_
  have := hS.isLocalRing
  let : Algebra A S := ((algebraMap D S).comp (algebraMap A D)).toAlgebra
  have : IsScalarTower A D S := .of_algebraMap_eq' rfl
  obtain ⟨m, hm, hmS⟩ := Ideal.exists_le_maximal
    ((IsLocalRing.maximalIdeal S).comap (algebraMap A S)) Ideal.IsPrime.ne_top'
  let L := Localization.AtPrime m
  have hL := surjective_algebraMap_atPrime A m
  have hu (a : m.primeCompl) : IsUnit (algebraMap A S a) := by
    obtain ⟨e, he, hem, h⟩ := exists_isIdempotentElem_notMem A hm a.2
    refine isUnit_of_dvd_unit (map_dvd _ h) ?_
    by_contra h'
    exact hem (hmS h')
  let : Algebra L S := (IsLocalization.lift hu).toAlgebra
  have : IsScalarTower A L S := .of_algebraMap_eq fun a => (IsLocalization.lift_eq hu a).symm
  have : HasEtaleSections L := hasEtaleSections_of_surjective L hL
  let B := L ⊗[A] C
  obtain ⟨_, _⟩ := isLocalRing_atPrime_tensorProduct A C hC m
  have hCB : Function.Surjective (algebraMap C B) :=
    Algebra.TensorProduct.includeRight_surjective C hL
  have : HasEtaleSections B := hasEtaleSections_of_surjective B hCB
  -- the smooth algebra near the closed point of `B`
  obtain ⟨c, hc, C', R, _, _, _, _, _, _, _, _, _, _, _⟩ := h
    ((IsLocalRing.maximalIdeal B).comap (algebraMap C B))
    (Ideal.comap_isMaximal_of_surjective _ hCB)
  have hc : IsUnit (algebraMap C B c) := by simpa using hc
  let : Algebra C' B := (IsLocalization.Away.lift (S := C') c hc).toAlgebra
  have : IsScalarTower C C' B :=
    .of_algebraMap_eq fun b => (IsLocalization.Away.lift_eq c hc b).symm
  have : Algebra.WeaklyEtale A L := WeaklyEtale.of_isLocalization m.primeCompl
  have hB : Algebra.WeaklyEtale C B :=
    weaklyEtale_of_algEquiv (Algebra.TensorProduct.commRight A C L)
  have : Algebra.WeaklyEtale C C' := WeaklyEtale.of_isLocalization (.powers c)
  have : Algebra.WeaklyEtale C' B := weaklyEtale_of_isScalarTower C C' B
  let : Algebra R B := ((algebraMap C' B).comp (algebraMap R C')).toAlgebra
  have : IsScalarTower R C' B := .of_algebraMap_eq' rfl
  have : Algebra.WeaklyEtale R B := .trans R C' B
  have : IsScalarTower A C B := Algebra.TensorProduct.right_isScalarTower
  have : IsScalarTower A C' B := .to₁₃₄ A C C' B
  have : IsScalarTower A R B := .to₁₂₄ A R C' B
  let R' := L ⊗[A] R
  have hR' : Algebra.WeaklyEtale R R' :=
    weaklyEtale_of_algEquiv (Algebra.TensorProduct.commRight A R L)
  let f : R' →ₐ[L] B :=
    Algebra.TensorProduct.lift (Algebra.ofId L B) (IsScalarTower.toAlgHom A R B) fun _ _ => .all _ _
  let : Algebra R' B := f.toRingHom.toAlgebra
  have : IsScalarTower L R' B := .of_algebraMap_eq fun l => (f.commutes l).symm
  have : IsScalarTower R R' B := .of_algebraMap_eq fun r =>
    ((Algebra.TensorProduct.lift_tmul ..).trans (by simp)).symm
  have : Algebra.WeaklyEtale R' B := weaklyEtale_of_isScalarTower R R' B
  have : IsScalarTower k A S := .to₁₂₄ k A D S
  have : IsScalarTower k L S := .to₁₃₄ k A L S
  let e := (Algebra.TensorProduct.cancelBaseChange A L S S C).trans
    (Algebra.TensorProduct.cancelBaseChange A D S S C).symm
  convert (FlasqueComplex.isTorsionEquiv_algEquiv (e.restrictScalars k)).comp
    (isTorsionEquiv_includeLeft_of_isLocalHom J hN S R' B) using 1
  exact AlgHom.ext fun s => (e.commutes s).symm

end ComparisonTheorems.GeometricCanonicalBasis
