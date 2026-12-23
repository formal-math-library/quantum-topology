/-
Affine quotients by coactions with a normalised integral.
-/
import Canon.Lemmas.InvariantTheory.Comodule.Algebra
import Canon.Lemmas.FurtherProofs.BundleQuotient.Averaging
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Affine quotients

Let `B` be a comodule algebra over a commutative bialgebra `H` with a normalised integral, as for an
action of a linearly reductive group on an affine scheme.  The integral is an averaging operator for
the projection and the action, so the map from `Spec B` to the spectrum of the invariants is onto,
takes closed invariant sets to closed sets and separates disjoint ones.

## Main results

* `RightComodule.IsAlgebraCoaction.isAveraging`: the averaging operator.
* `RightComodule.IsAlgebraCoaction.surjective_comap_invariants`: the quotient map is onto.
* `RightComodule.IsAlgebraCoaction.exists_point`: on points in algebraically closed fields.
* `RightComodule.IsAlgebraCoaction.exists_separating`: an invariant separates disjoint closed
  invariant sets.
* `RightComodule.IsAlgebraCoaction.exists_pow_mul_mem_invariants`: invariants of a localisation.
-/

noncomputable section

open BundleQuotient TensorProduct

namespace RightComodule.IsAlgebraCoaction

section Ring

variable {k H B : Type*} [CommRing k] [CommRing H] [Bialgebra k H] [CommRing B] [Algebra k B]
  {P : RightComodule k H B} (hP : P.IsAlgebraCoaction) {μ : H →ₗ[k] k}

/-- The coaction as a map of algebras over the invariants. -/
def invariantCoaction : B →ₐ[hP.invariantSubalgebra] B ⊗[k] H where
  __ := hP.algHom.toRingHom
  commutes' x := x.2

/-- The Reynolds operator as a linear map over the invariants. -/
def invariantReynolds (hμ : IsNormalizedIntegral μ) : B →ₗ[hP.invariantSubalgebra]
    hP.invariantSubalgebra where
  toFun b := ⟨P.reynolds μ b, P.reynolds_mem_invariants hμ b⟩
  map_add' a b := Subtype.ext (map_add _ a b)
  map_smul' a b := Subtype.ext (hP.reynolds_mul μ a.2 b)

/-- The integral over the group of a function on the product is linear over the functions on the
space. -/
theorem rid_lTensor_mul (μ : H →ₗ[k] k) (a : B) (x : B ⊗[k] H) :
    TensorProduct.rid k B (μ.lTensor B ((a ⊗ₜ 1) * x)) =
      a * TensorProduct.rid k B (μ.lTensor B x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b h => simp
  | add x y hx hy => simp only [mul_add, map_add, hx, hy]

/-- Integration over the group as a linear map over the invariants. -/
def invariantIntegral (μ : H →ₗ[k] k) : B ⊗[k] H →ₗ[hP.invariantSubalgebra] B where
  toFun x := TensorProduct.rid k B (μ.lTensor B x)
  map_add' x y := by simp only [map_add]
  map_smul' a x := by
    rw [Algebra.smul_def]
    exact rid_lTensor_mul μ (a : B) x

/-- A normalised integral is an averaging operator for the projection and the action. -/
theorem isAveraging (hμ : IsNormalizedIntegral μ) :
    IsAveraging Algebra.TensorProduct.includeLeft hP.invariantCoaction (hP.invariantIntegral μ)
      (hP.invariantReynolds hμ) where
  apply_one := Subtype.ext (P.reynolds_of_mem hμ hP.coact_one)
  apply_mul := rid_lTensor_mul μ
  apply_snd _ := rfl

/-- Ideals of the invariants are contracted from ideals of the algebra. -/
theorem comap_map_invariants (hμ : IsNormalizedIntegral μ) (I : Ideal hP.invariantSubalgebra) :
    (I.map (algebraMap _ B)).comap (algebraMap _ B) = I :=
  (hP.isAveraging hμ).comap_map I

/-- The quotient map is onto. -/
theorem surjective_comap_invariants (hμ : IsNormalizedIntegral μ) :
    Function.Surjective (PrimeSpectrum.comap (algebraMap hP.invariantSubalgebra B)) :=
  (hP.isAveraging hμ).comap_surjective

/-- A stable ideal defines an invariant closed set. -/
theorem map_le_of_isStable {I : Ideal B} (hI : P.IsStable (I.restrictScalars k)) :
    I.map hP.invariantCoaction ≤
      I.map (Algebra.TensorProduct.includeLeft : B →ₐ[hP.invariantSubalgebra] B ⊗[k] H) := by
  refine Ideal.map_le_iff_le_comap.mpr fun b hb ↦ ?_
  have h₁ := hI b hb
  rw [← Ideal.map_includeLeft_eq] at h₁
  exact h₁

/-- The invariants of a sum of stable ideals are sums of invariants of the ideals. -/
theorem comap_iSup (hμ : IsNormalizedIntegral μ) {ι : Type*} {I : ι → Ideal B}
    (hI : ∀ i, P.IsStable ((I i).restrictScalars k)) :
    (⨆ i, I i).comap (algebraMap hP.invariantSubalgebra B) =
      ⨆ i, (I i).comap (algebraMap hP.invariantSubalgebra B) :=
  (hP.isAveraging hμ).comap_iSup fun i ↦ hP.map_le_of_isStable (hI i)

include hP in
/-- Disjoint closed invariant sets are separated by an invariant. -/
theorem exists_separating (hμ : IsNormalizedIntegral μ) {I J : Ideal B}
    (hI : P.IsStable (I.restrictScalars k)) (hJ : P.IsStable (J.restrictScalars k))
    (h : I ⊔ J = ⊤) : ∃ s ∈ P.invariants, s ∈ I ∧ 1 - s ∈ J := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp (h ▸ Submodule.mem_top : (1 : B) ∈ I ⊔ J)
  have h₁ := (hP.isAveraging hμ).apply_mem_comap
    (hP.map_le_of_isStable hI (Ideal.mem_map_of_mem _ hx))
  have h₂ := (hP.isAveraging hμ).apply_mem_comap
    (hP.map_le_of_isStable hJ (Ideal.mem_map_of_mem _ hy))
  refine ⟨P.reynolds μ x, P.reynolds_mem_invariants hμ x, h₁, ?_⟩
  have h₃ : 1 - P.reynolds μ x = P.reynolds μ y := by
    rw [sub_eq_iff_eq_add', ← map_add, hxy, P.reynolds_of_mem hμ hP.coact_one]
  rw [h₃]
  exact h₂

/-- The image of a closed invariant set is closed. -/
theorem image_zeroLocus (hμ : IsNormalizedIntegral μ) {I : Ideal B}
    (hI : P.IsStable (I.restrictScalars k)) :
    PrimeSpectrum.comap (algebraMap hP.invariantSubalgebra B) '' PrimeSpectrum.zeroLocus I =
      PrimeSpectrum.zeroLocus (I.comap (algebraMap hP.invariantSubalgebra B)) :=
  (hP.isAveraging hμ).image_zeroLocus ((hP.map_le_of_isStable hI).trans Ideal.le_radical)

/-- Invariants of a localisation at an invariant. -/
theorem exists_pow_mul_mem_invariants (hμ : IsNormalizedIntegral μ) {s : B}
    (hs : s ∈ P.invariants) {B' : Type*} [CommRing B'] [Algebra k B'] [Algebra B B']
    [IsScalarTower k B B'] [IsLocalization.Away s B'] {P' : RightComodule k H B'}
    (hP' : P'.IsAlgebraCoaction)
    (hf : P.IsEquivariant P' (IsScalarTower.toAlgHom k B B').toLinearMap) {b' : B'}
    (hb' : b' ∈ P'.invariants) :
    ∃ (n : ℕ) (b : B), b ∈ P.invariants ∧ algebraMap B B' s ^ n * b' = algebraMap B B' b := by
  obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj s b'
  have h₁ : algebraMap B B' s ^ n * b' ∈ P'.invariants :=
    hP'.invariantSubalgebra.mul_mem
      (hP'.invariantSubalgebra.pow_mem (hf.map_mem_invariants hs) n) hb'
  refine ⟨n, P.reynolds μ b, P.reynolds_mem_invariants hμ b, ?_⟩
  rw [← P'.reynolds_of_mem hμ h₁, mul_comm, hb]
  exact (hf.reynolds_apply μ b).symm

end Ring

/-- Every point of the quotient in an algebraically closed field comes from a point. -/
theorem exists_point {k H B : Type*} [Field k] [CommRing H] [Bialgebra k H] [CommRing B]
    [Algebra k B] {P : RightComodule k H B} (hP : P.IsAlgebraCoaction) {μ : H →ₗ[k] k}
    [Algebra.FiniteType k B] (hμ : IsNormalizedIntegral μ) {K : Type*} [Field K]
    [IsAlgClosed K] [Algebra k K] (φ : hP.invariantSubalgebra →ₐ[k] K) :
    ∃ x : B →ₐ[k] K, x.comp hP.invariantSubalgebra.val = φ := by
  let _ : Algebra hP.invariantSubalgebra K := φ.toRingHom.toAlgebra
  have : IsScalarTower k hP.invariantSubalgebra K := .of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  have : Algebra.FiniteType hP.invariantSubalgebra B :=
    .of_restrictScalars_finiteType k _ _
  have : Nontrivial (K ⊗[hP.invariantSubalgebra] B) :=
    ((hP.isAveraging hμ).baseChange K).algebraMap_injective.nontrivial
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (K ⊗[hP.invariantSubalgebra] B)
  let _ := Ideal.Quotient.field m
  have : Algebra.FiniteType K ((K ⊗[hP.invariantSubalgebra] B) ⧸ m) :=
    .of_surjective (Ideal.Quotient.mkₐ K m) Ideal.Quotient.mk_surjective
  have : Module.Finite K ((K ⊗[hP.invariantSubalgebra] B) ⧸ m) :=
    finite_of_finite_type_of_isJacobsonRing K _
  let y : K ⊗[hP.invariantSubalgebra] B →ₐ[K] K := (IsAlgClosed.lift).comp (Ideal.Quotient.mkₐ K m)
  refine ⟨((y.restrictScalars hP.invariantSubalgebra).comp
    Algebra.TensorProduct.includeRight).restrictScalars k, ?_⟩
  ext x
  exact ((y.restrictScalars hP.invariantSubalgebra).comp
    Algebra.TensorProduct.includeRight).commutes x

end RightComodule.IsAlgebraCoaction
