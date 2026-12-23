/-
Smooth base change for strictly local algebras over a strictly local ring.
-/
import Canon.Lemmas.GeometricCanonicalBasis.SmoothBaseChange.StrictlyLocal

/-!
# Smooth base change for strictly local rings

Let `A → B` be a local homomorphism of strictly local rings, such that `B` is weakly étale over a
smooth algebra over `A`. Then `C` and `C ⊗ B` have the same cohomology of roots of unity, for every
algebra `C` over `A`. Near the closed point of `B` the smooth algebra is étale over an affine space,
so that the case of one variable can be applied several times.

## Main results

* `isStrictLocalization_of_weaklyEtale`: strictly local algebras that are weakly étale are strict
  localisations.
* `isTorsionEquiv_includeLeft_of_isLocalHom`: smooth base change.
-/

universe u v

open Polynomial TensorProduct CategoryTheory StatementNotions StatementNotions.EtaleCohomology
open Algebra.TensorProduct (includeLeft)

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- Every strictly local algebra over `R` is a local algebra over a strict localisation of `R`. -/
theorem exists_isStrictLocalization_isLocalHom (R B : Type u) [CommRing R] [CommRing B]
    [Algebra R B] [IsLocalRing B] [HasEtaleSections B] :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra R C) (_ : Algebra C B), IsScalarTower R C B ∧
      IsStrictLocalization R C ∧ IsLocalHom (algebraMap C B) := by
  let Y := CommAlgCat.of R B
  have : IsLocalRing Y := inferInstanceAs (IsLocalRing B)
  have : HasEtaleSections Y := inferInstanceAs (HasEtaleSections B)
  have h (Y : CommAlgCat.{u} R) : IsLocalHom (germs.eval Y) := inferInstance
  let : Algebra (germs Y) B := (germs.eval Y).toRingHom.toAlgebra
  exact ⟨germs Y, inferInstance, inferInstance, inferInstance,
    .of_algebraMap_eq fun r => ((germs.eval Y).commutes r).symm, germs.isStrictLocalization Y,
    ⟨(h Y).map_nonunit⟩⟩

/-- Weakly étale algebras that are strictly local are strict localisations. -/
theorem isStrictLocalization_of_weaklyEtale (R B : Type u) [CommRing R] [CommRing B] [Algebra R B]
    [IsLocalRing B] [HasEtaleSections B] [Algebra.WeaklyEtale R B] : IsStrictLocalization R B := by
  obtain ⟨C, _, _, _, _, hC, _⟩ := exists_isStrictLocalization_isLocalHom R B
  have := hC.isLocalRing
  have := hC.hasEtaleSections
  have := weaklyEtale_of_ind_etaleAlgebras hC.ind_etaleAlgebras
  have : Algebra.WeaklyEtale C B := weaklyEtale_of_isScalarTower R C B
  exact ⟨inferInstance, inferInstance, ObjectProperty.prop_of_iso _ (CommAlgCat.isoMk <|
    AlgEquiv.ofBijective (IsScalarTower.toAlgHom R C B) (WeaklyEtale.bijective_algebraMap C B))
      hC.ind_etaleAlgebras⟩

section

attribute [local instance] Polynomial.algebra

/-- A strictly local ring on the line over `P` is a strict localisation of the line over a strict
localisation of `P`. -/
theorem exists_isStrictLocalization_polynomial (P B : Type u) [CommRing P] [CommRing B]
    [Algebra P B] [Algebra P[X] B] [IsScalarTower P P[X] B] [IsLocalRing B] [HasEtaleSections B]
    [Algebra.WeaklyEtale P[X] B] :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra P C) (_ : Algebra C B) (_ : Algebra C[X] B),
      IsScalarTower P C B ∧ IsScalarTower C C[X] B ∧ IsStrictLocalization P C ∧
        IsLocalHom (algebraMap C B) ∧ IsStrictLocalization C[X] B := by
  obtain ⟨C, _, _, _, _, hC, _⟩ := exists_isStrictLocalization_isLocalHom P B
  let : Algebra C[X] B := (aeval (algebraMap P[X] B X)).toRingHom.toAlgebra
  have : IsScalarTower C C[X] B :=
    .of_algebraMap_eq fun b => ((aeval (algebraMap P[X] B X)).commutes b).symm
  have : IsScalarTower P[X] C[X] B := .of_algebraMap_eq' <| by
    ext p
    · have h₁ := IsScalarTower.algebraMap_apply P P[X] B p
      have h₂ := IsScalarTower.algebraMap_apply C C[X] B (algebraMap P C p)
      rw [← IsScalarTower.algebraMap_apply, h₁] at h₂
      simpa using h₂
    · simp [RingHom.algebraMap_toAlgebra]
  have : Algebra.WeaklyEtale P[X] C[X] := weaklyEtale_of_ind_etaleAlgebras <|
    ObjectProperty.prop_of_iso _ (CommAlgCat.isoMk (Algebra.IsPushout.equiv P P[X] C C[X]))
      (ind_etaleAlgebras_tensorProduct P[X] hC.ind_etaleAlgebras)
  have : Algebra.WeaklyEtale C[X] B := weaklyEtale_of_isScalarTower P[X] C[X] B
  exact ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hC, inferInstance, isStrictLocalization_of_weaklyEtale C[X] B⟩

end

variable {k : Type u} [Field k] [IsAlgClosed k] (J : UnitsResolution.{u, v} k) {N : ℕ}
  (hN : (N : k) ≠ 0) {A : Type u} [CommRing A] [IsLocalRing A] [HasEtaleSections A] [Algebra k A]
  (C : Type u) [CommRing C] [Algebra k C] [Algebra A C] [IsScalarTower k A C]

include hN

/-- **Smooth base change** for strictly local algebras over an affine space. -/
theorem isTorsionEquiv_includeLeft_of_mvPolynomial (n : ℕ) : ∀ (B : Type u) [CommRing B]
    [IsLocalRing B] [HasEtaleSections B] [Algebra A B] [IsLocalHom (algebraMap A B)]
    [Algebra (MvPolynomial (Fin n) A) B] [IsScalarTower A (MvPolynomial (Fin n) A) B]
    [Algebra.WeaklyEtale (MvPolynomial (Fin n) A) B],
    J.IsTorsionEquiv N (includeLeft : C →ₐ[k] C ⊗[A] B) := by
  induction n with
  | zero =>
    intro B _ _ _ _ _ _ _ _
    have : Algebra.Etale A (MvPolynomial (Fin 0) A) :=
      .of_equiv (MvPolynomial.isEmptyAlgEquiv A (Fin 0)).symm
    have : Algebra.WeaklyEtale A B := .trans A (MvPolynomial (Fin 0) A) B
    let e := AlgEquiv.ofBijective (Algebra.ofId A B) (WeaklyEtale.bijective_algebraMap A B)
    convert FlasqueComplex.isTorsionEquiv_algEquiv
      (((Algebra.TensorProduct.rid A C C).symm.trans
        (Algebra.TensorProduct.congr AlgEquiv.refl e)).restrictScalars k) using 1
    exact AlgHom.ext fun c => by simp
  | succ n ih =>
    intro B _ _ _ _ _ _ _ _
    let P := MvPolynomial (Fin n) A
    let Q := MvPolynomial (Fin (n + 1)) A
    let e := MvPolynomial.finSuccEquiv A n
    let : Algebra P[X] Q := e.symm.toRingHom.toAlgebra
    let : Algebra P[X] B := ((algebraMap Q B).comp e.symm.toRingHom).toAlgebra
    have : IsScalarTower P[X] Q B := .of_algebraMap_eq' rfl
    have : Algebra.Etale P[X] Q := .of_equiv (A := P[X]) { e.symm with commutes' := fun _ => rfl }
    have : Algebra.WeaklyEtale P[X] B := .trans P[X] Q B
    let : Algebra P B := ((algebraMap P[X] B).comp Polynomial.C).toAlgebra
    have : IsScalarTower P P[X] B := .of_algebraMap_eq' rfl
    have : IsScalarTower A P B := .of_algebraMap_eq fun a => by
      rw [IsScalarTower.algebraMap_apply A Q B]
      exact congr_arg (algebraMap Q B) (e.symm.commutes a).symm
    obtain ⟨B₁, _, _, _, _, _, _, hB₁, _, hB⟩ := exists_isStrictLocalization_polynomial P B
    have := hB₁.isLocalRing
    have := hB₁.hasEtaleSections
    have := weaklyEtale_of_ind_etaleAlgebras hB₁.ind_etaleAlgebras
    let : Algebra A B₁ := ((algebraMap P B₁).comp (algebraMap A P)).toAlgebra
    have : IsScalarTower A P B₁ := .of_algebraMap_eq' rfl
    have : IsScalarTower A B₁ B := .to₁₃₄ A P B₁ B
    have : IsLocalHom (algebraMap A B₁) := ⟨fun a ha => (isUnit_map_iff (algebraMap A B) a).1 <| by
      rw [IsScalarTower.algebraMap_apply A B₁ B]
      exact ha.map (algebraMap B₁ B)⟩
    let : Algebra k B₁ := ((algebraMap A B₁).comp (algebraMap k A)).toAlgebra
    have : IsScalarTower k A B₁ := .of_algebraMap_eq' rfl
    let : Algebra k B := ((algebraMap A B).comp (algebraMap k A)).toAlgebra
    have : IsScalarTower k A B := .of_algebraMap_eq' rfl
    have : IsScalarTower k B₁ B := .to₁₃₄ k A B₁ B
    let c : (B₁ ⊗[A] C) ⊗[B₁] B ≃ₐ[k] C ⊗[A] B :=
      ((Algebra.TensorProduct.comm B₁ (B₁ ⊗[A] C) B).restrictScalars k).trans
        (((Algebra.TensorProduct.cancelBaseChange A B₁ B₁ B C).restrictScalars k).trans
          ((Algebra.TensorProduct.comm A B C).restrictScalars k))
    convert (FlasqueComplex.isTorsionEquiv_algEquiv c).comp
      ((isTorsionEquiv_includeLeft J hN hB (B₁ ⊗[A] C)).comp
        ((FlasqueComplex.isTorsionEquiv_algEquiv
          ((Algebra.TensorProduct.comm A C B₁).restrictScalars k)).comp (ih B₁))) using 1
    exact AlgHom.ext fun x => by simp [c]

/-- **Smooth base change** for strictly local algebras over a smooth algebra. -/
theorem isTorsionEquiv_includeLeft_of_isLocalHom (R B : Type u) [CommRing R] [Algebra A R]
    [Algebra.Smooth A R] [CommRing B] [IsLocalRing B] [HasEtaleSections B] [Algebra A B]
    [IsLocalHom (algebraMap A B)] [Algebra R B] [IsScalarTower A R B] [Algebra.WeaklyEtale R B] :
    J.IsTorsionEquiv N (includeLeft : C →ₐ[k] C ⊗[A] B) := by
  obtain ⟨f, hf, n, _, _, _⟩ := Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := A)
    (p := (IsLocalRing.maximalIdeal B).comap (algebraMap R B))
  have hf : IsUnit (algebraMap R B f) := by simpa using hf
  let R' := Localization.Away f
  let : Algebra R' B := (IsLocalization.Away.lift (S := R') f hf).toAlgebra
  have : IsScalarTower R R' B :=
    .of_algebraMap_eq fun r => (IsLocalization.Away.lift_eq f hf r).symm
  have : IsScalarTower A R' B := .to₁₃₄ A R R' B
  have : Algebra.Etale R R' := .of_isLocalizationAway f
  have : Algebra.WeaklyEtale R' B := weaklyEtale_of_isScalarTower R R' B
  let P := MvPolynomial (Fin n) A
  let : Algebra P B := ((algebraMap R' B).comp (algebraMap P R')).toAlgebra
  have : IsScalarTower P R' B := .of_algebraMap_eq' rfl
  have : IsScalarTower A P B := .to₁₂₄ A P R' B
  have : Algebra.WeaklyEtale P B := .trans P R' B
  exact isTorsionEquiv_includeLeft_of_mvPolynomial J hN C n B

end ComparisonTheorems.GeometricCanonicalBasis
