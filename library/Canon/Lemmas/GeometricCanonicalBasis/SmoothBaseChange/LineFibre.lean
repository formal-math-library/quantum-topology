/-
Generic fibres of filtered colimits of étale algebras over an affine line.
-/
import Canon.Lemmas.GeometricCanonicalBasis.SmoothBaseChange.IndEquiv
import Canon.Lemmas.StatementNotions.EtaleCohomology.GenericFibre
import Canon.Lemmas.StatementNotions.EtaleCohomology.LineInvariance

/-!
# Generic fibres over the line

Let `V` be an integrally closed domain whose field of fractions `K` is algebraically closed. A
filtered colimit of étale algebras over the affine line over `V` and its generic fibre have the same
cohomology of roots of unity. This is applied to `V ⊗ B`, where `B` is a filtered colimit of étale
algebras over the line over a ring `A` over which `V` is an algebra.

## Main results

* `isTorsionEquiv_fractionRing`: `V` and `K` have the same cohomology.
* `isTorsionEquiv_map_fractionRing`: so have `V ⊗ B` and `K ⊗ B`.
-/

universe u v

open Polynomial TensorProduct nonZeroDivisors CategoryTheory StatementNotions.EtaleCohomology

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- Base changes of filtered colimits of étale algebras are filtered colimits of étale algebras. -/
theorem ind_etaleAlgebras_tensorProduct {R B : Type u} (R' : Type u) [CommRing R] [CommRing B]
    [CommRing R'] [Algebra R B] [Algebra R R']
    (hB : ObjectProperty.ind.{u} (etaleAlgebras R) (.of R B)) :
    ObjectProperty.ind.{u} (etaleAlgebras R') (.of R' (R' ⊗[R] B)) := by
  obtain ⟨I, _, _, D, hD⟩ := hB
  refine ⟨I, inferInstance, inferInstance, D.map (baseChange R' R R'), fun i => ?_⟩
  have : Algebra.Etale R (D.diag.obj i) := hD i
  exact inferInstanceAs (Algebra.Etale R' (R' ⊗[R] D.diag.obj i))

attribute [local instance] Polynomial.algebra

/-- The extension of the constants of an algebra over the line is an algebra over the extended
line. -/
theorem exists_algebra_polynomial {A B : Type u} (V : Type u) [CommRing A] [CommRing V]
    [Algebra A V] [CommRing B] [Algebra A B] [Algebra A[X] B] [IsScalarTower A A[X] B]
    (hB : ObjectProperty.ind.{u} (etaleAlgebras A[X]) (.of A[X] B)) :
    ∃ _ : Algebra V[X] (V ⊗[A] B), IsScalarTower V V[X] (V ⊗[A] B) ∧
      ObjectProperty.ind.{u} (etaleAlgebras V[X]) (.of V[X] (V ⊗[A] B)) := by
  let e := Algebra.IsPushout.cancelBaseChangeAlg A V A[X] V[X] B
  let : Algebra V[X] (V ⊗[A] B) :=
    (e.toRingHom.comp (algebraMap V[X] (V[X] ⊗[A[X]] B))).toAlgebra
  let e' : V[X] ⊗[A[X]] B ≃ₐ[V[X]] V ⊗[A] B := { e with commutes' := fun _ => rfl }
  exact ⟨inferInstance, .of_algebraMap_eq fun v => (e.commutes v).symm,
    ObjectProperty.prop_of_iso _ (CommAlgCat.isoMk e') (ind_etaleAlgebras_tensorProduct V[X] hB)⟩

variable {k : Type u} [Field k] [IsAlgClosed k] (J : UnitsResolution.{u, v} k) {N : ℕ}
  (hN : (N : k) ≠ 0) (V K : Type u) [CommRing V] [IsDomain V] [IsIntegrallyClosed V] [Field K]
  [Algebra V K] [IsFractionRing V K] [IsAlgClosed K] [Algebra k V]

include hN

/-- A filtered colimit of étale algebras over the line over `V` and its generic fibre have the same
cohomology. -/
theorem isTorsionEquiv_includeLeft_fractionRing {C : Type u} [CommRing C] [Algebra V[X] C]
    [Algebra k C] [IsScalarTower k V[X] C]
    (hC : ObjectProperty.ind.{u} (etaleAlgebras V[X]) (.of V[X] C)) :
    J.IsTorsionEquiv N (Algebra.TensorProduct.includeLeft : C →ₐ[k] C ⊗[V[X]] K[X]) := by
  refine FlasqueComplex.isTorsionEquiv_of_ind (fun E _ _ _ _ hE => ?_) hC
  have : Algebra.Etale V[X] E := hE
  let : Algebra V E := ((algebraMap V[X] E).comp Polynomial.C).toAlgebra
  have : IsScalarTower V V[X] E := .of_algebraMap_eq' rfl
  have := Polynomial.isLocalization V⁰ K
  have : IsAlgClosed (FractionRing V) :=
    .of_ringEquiv K _ (FractionRing.algEquiv V K).symm.toRingEquiv
  have hV : Algebra.algebraMapSubmonoid E V⁰ =
      Algebra.algebraMapSubmonoid E (V⁰.map (Polynomial.C : V →+* V[X])) :=
    (Submonoid.map_map V⁰ _ _).symm
  have : IsLocalization (Algebra.algebraMapSubmonoid E V⁰) (E ⊗[V[X]] K[X]) := hV ▸ inferInstance
  exact J.isTorsionEquiv_of_etale_polynomial E (E ⊗[V[X]] K[X]) k
    (fun h => hN (by rw [h, Nat.cast_zero])) (by simpa using (IsUnit.mk0 _ hN).map (algebraMap k V))

variable [Algebra k K] [IsScalarTower k V K]

/-- Absolutely integrally closed domains have the cohomology of their fraction field. -/
theorem isTorsionEquiv_fractionRing : J.IsTorsionEquiv N (IsScalarTower.toAlgHom k V K) := by
  have : IsLocalization (Algebra.algebraMapSubmonoid V[X] V⁰) K[X] :=
    Polynomial.isLocalization V⁰ K
  have : IsAlgClosed (FractionRing V) :=
    .of_ringEquiv K _ (FractionRing.algEquiv V K).symm.toRingEquiv
  have h := (J.isTorsionEquiv_of_etale_polynomial V[X] K[X] k
    (fun h => hN (by rw [h, Nat.cast_zero]))
    (by simpa using (IsUnit.mk0 _ hN).map (algebraMap k V))).comp (J.isTorsionEquiv_CAlgHom hN V)
  refine (J.isTorsionEquiv_CAlgHom hN K).of_comp_left ?_
  convert h using 1
  ext v
  simp

/-- Extensions of scalars from the line over `A` to `V` and to the field of fractions of `V` have
the same cohomology. -/
theorem isTorsionEquiv_map_fractionRing {A B : Type u} [CommRing A] [Algebra k A] [Algebra A V]
    [IsScalarTower k A V] [Algebra A K] [IsScalarTower A V K] [CommRing B] [Algebra A B]
    [Algebra A[X] B] [IsScalarTower A A[X] B]
    (hB : ObjectProperty.ind.{u} (etaleAlgebras A[X]) (.of A[X] B)) :
    J.IsTorsionEquiv N ((Algebra.TensorProduct.map (IsScalarTower.toAlgHom V V K)
      (AlgHom.id A B)).restrictScalars k) := by
  obtain ⟨_, _, hC⟩ := exists_algebra_polynomial V hB
  have : IsScalarTower k V[X] (V ⊗[A] B) := .to₁₃₄ k V V[X] _
  let e := ((Algebra.TensorProduct.comm V[X] (V ⊗[A] B) K[X]).restrictScalars k).trans
    (((Algebra.IsPushout.cancelBaseChangeAlg V K V[X] K[X] (V ⊗[A] B)).restrictScalars k).trans
      ((Algebra.TensorProduct.cancelBaseChange A V K K B).restrictScalars k))
  convert (FlasqueComplex.isTorsionEquiv_algEquiv e).comp
    (isTorsionEquiv_includeLeft_fractionRing J hN V K hC) using 1
  refine AlgHom.ext fun x => ?_
  induction x with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul v b => simp [e, Algebra.algebraMap_eq_smul_one]

end ComparisonTheorems.GeometricCanonicalBasis
