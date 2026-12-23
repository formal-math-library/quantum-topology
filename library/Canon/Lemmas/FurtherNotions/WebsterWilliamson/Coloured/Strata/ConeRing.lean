import Canon.Lemmas.GeometricCanonicalBasis.SmoothBaseChange.AffineSpace

/-!
# Families of linear equations

Let `P` be an algebra over a field. Linear equations with coefficients in `P` define a closed
subscheme of the product of `Spec P` with every scheme on which values of the unknowns are given.

## Main definitions

* `coneIdeal a y`: the ideal of the equations with the coefficients `a` and the unknowns `y`.
* `coneMap a φ y`: the map of quotients that a homomorphism induces.

## Main results

* `isTorsionEquiv_coneMap`: smooth base change.
-/

universe u v w

open TensorProduct ComparisonTheorems.GeometricCanonicalBasis StatementNotions
open StatementNotions.EtaleCohomology
open Algebra.TensorProduct (includeLeft includeRight)

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section

variable {k : Type u} [CommRing k] {P : Type u} [CommRing P] [Algebra k P] {ι : Type v} {τ : Type w}
  [Fintype τ] (a : ι → τ → P) {B C : Type u} [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]

/-- The ideal of the linear equations with the coefficients `a` and the unknowns `y`. -/
def coneIdeal (y : τ → B) : Ideal (B ⊗[k] P) :=
  .span (Set.range fun i ↦ ∑ j, y j ⊗ₜ a i j)

/-- The ring of functions on the subscheme of the linear equations with the coefficients `a` and the
unknowns `y`. -/
abbrev ConeRing (y : τ → B) : Type u :=
  B ⊗[k] P ⧸ coneIdeal (k := k) a y

theorem coneIdeal_le_comap (φ : B →ₐ[k] C) (y : τ → B) : coneIdeal a y ≤
    (coneIdeal (k := k) a (φ ∘ y)).comap (Algebra.TensorProduct.map φ (.id k P)) := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨i, rfl⟩
  refine Ideal.subset_span ⟨i, ?_⟩
  simp

/-- The map of quotients by linear equations that a homomorphism induces. -/
def coneMap (φ : B →ₐ[k] C) (y : τ → B) : ConeRing (k := k) a y →ₐ[k] ConeRing (k := k) a (φ ∘ y) :=
  Ideal.quotientMapₐ _ (Algebra.TensorProduct.map φ (.id k P)) (coneIdeal_le_comap a φ y)

/-- The coefficients are functions on the subscheme. -/
def coneUnit (y : τ → B) : P →ₐ[k] ConeRing (k := k) a y :=
  (Ideal.Quotient.mkₐ k _).comp includeRight

theorem coneMap_comp_coneUnit (φ : B →ₐ[k] C) (y : τ → B) :
    (coneMap a φ y).comp (coneUnit a y) = coneUnit a (φ ∘ y) :=
  AlgHom.ext fun p ↦ congr_arg (Ideal.Quotient.mk _)
    ((Algebra.TensorProduct.map_tmul ..).trans (by rw [map_one]; rfl))

theorem coneMap_comp_coneMap {D : Type u} [CommRing D] [Algebra k D] (ψ : C →ₐ[k] D) (φ : B →ₐ[k] C)
    (y : τ → B) : (coneMap a ψ (φ ∘ y)).comp (coneMap a φ y) = coneMap a (ψ.comp φ) y :=
  Ideal.Quotient.algHom_ext _ (Algebra.TensorProduct.ext (AlgHom.ext fun _ ↦ rfl)
    (AlgHom.ext fun p ↦ congr_arg (Ideal.Quotient.mk _) (by simp)))

/-- Quotients by linear equations commute with base change. -/
theorem exists_coneMap_eq [Algebra B C] [IsScalarTower k B C] (y : τ → B) :
    ∃ e : ConeRing (k := k) a y ⊗[B] C ≃ₐ[k]
        ConeRing (k := k) a (IsScalarTower.toAlgHom k B C ∘ y),
      ∀ d, e (d ⊗ₜ 1) = coneMap a (IsScalarTower.toAlgHom k B C) y d := by
  let f : C →ₐ[k] ConeRing (k := k) a y ⊗[B] C :=
    (includeRight : C →ₐ[B] ConeRing (k := k) a y ⊗[B] C).restrictScalars k
  let g : P →ₐ[k] ConeRing (k := k) a y ⊗[B] C :=
    includeLeft.comp ((Ideal.Quotient.mkₐ k _).comp includeRight)
  let φ : C ⊗[k] P →ₐ[k] ConeRing (k := k) a y ⊗[B] C :=
    Algebra.TensorProduct.lift f g fun c p ↦ .all (f c) (g p)
  have hφ (b : B) (p : P) : φ (algebraMap B C b ⊗ₜ p) = Ideal.Quotient.mk _ (b ⊗ₜ p) ⊗ₜ 1 := by
    have h₁ : φ (algebraMap B C b ⊗ₜ p) =
        Ideal.Quotient.mk _ ((1 : B) ⊗ₜ p) ⊗ₜ algebraMap B C b := by
      refine (Algebra.TensorProduct.lift_tmul ..).trans ?_
      change ((1 : ConeRing (k := k) a y) ⊗ₜ[B] algebraMap B C b) *
        (Ideal.Quotient.mk _ ((1 : B) ⊗ₜ p) ⊗ₜ 1) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    rw [h₁, Algebra.algebraMap_eq_smul_one, ← smul_tmul]
    congr 1
    exact (congr_arg (Ideal.Quotient.mk _) (by simp [smul_tmul'])).trans rfl
  let ψ : ConeRing (k := k) a (IsScalarTower.toAlgHom k B C ∘ y) →ₐ[k]
      ConeRing (k := k) a y ⊗[B] C :=
    Ideal.Quotient.liftₐ _ φ fun c hc ↦ by
      refine (Ideal.span_le (I := RingHom.ker φ)).2 ?_ hc
      rintro _ ⟨i, rfl⟩
      refine (map_sum φ _ _).trans ((Finset.sum_congr rfl fun j _ ↦ hφ _ _).trans ?_)
      have h : Ideal.Quotient.mk (coneIdeal (k := k) a y) (∑ j, y j ⊗ₜ a i j) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩)
      rw [← sum_tmul, ← map_sum, h, zero_tmul]
  let θ : ConeRing (k := k) a y →ₐ[B] ConeRing (k := k) a (IsScalarTower.toAlgHom k B C ∘ y) :=
    { coneMap a (IsScalarTower.toAlgHom k B C) y with
      commutes' := fun b ↦ congr_arg (Ideal.Quotient.mk _) (Algebra.TensorProduct.map_tmul ..) }
  let χ : ConeRing (k := k) a y ⊗[B] C →ₐ[B]
      ConeRing (k := k) a (IsScalarTower.toAlgHom k B C ∘ y) :=
    Algebra.TensorProduct.lift θ (IsScalarTower.toAlgHom B C _) fun d c ↦ .all (θ d) _
  have hχ (d : ConeRing (k := k) a y) (c : C) :
      χ (d ⊗ₜ c) = θ d * Ideal.Quotient.mk _ (c ⊗ₜ (1 : P)) :=
    Algebra.TensorProduct.lift_tmul ..
  have hψ (d : ConeRing (k := k) a y) : ψ (θ d) = d ⊗ₜ 1 := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective d
    induction z with
    | zero => rw [map_zero, map_zero, map_zero, zero_tmul]
    | add z z' h h' => simp only [map_add, add_tmul, h, h']
    | tmul b p => exact (congr_arg φ (Algebra.TensorProduct.map_tmul ..)).trans (hφ b p)
  have hψ' (c : C) : ψ (Ideal.Quotient.mk _ (c ⊗ₜ (1 : P))) = 1 ⊗ₜ c :=
    DFunLike.congr_fun
      (Algebra.TensorProduct.lift_comp_includeLeft f g fun c p ↦ .all (f c) (g p)) c
  refine ⟨.ofAlgHom (χ.restrictScalars k) ψ ?_ ?_, fun d ↦ ?_⟩
  · refine Ideal.Quotient.algHom_ext _ (Algebra.TensorProduct.ext ?_ ?_)
    · refine AlgHom.ext fun c ↦ (congr_arg χ (hψ' c)).trans ((hχ 1 c).trans ?_)
      rw [map_one, one_mul]
      rfl
    · refine AlgHom.ext fun p ↦ ?_
      have h : φ ((1 : C) ⊗ₜ p) = g p := DFunLike.congr_fun
        (Algebra.TensorProduct.lift_comp_includeRight f g fun c p ↦ .all (f c) (g p)) p
      refine (congr_arg χ h).trans ((hχ _ 1).trans ?_)
      rw [← Algebra.TensorProduct.one_def, map_one, mul_one]
      exact congr_arg (Ideal.Quotient.mk _) ((Algebra.TensorProduct.map_tmul ..).trans (by simp))
  · refine AlgHom.ext fun x ↦ ?_
    induction x with
    | zero => simp
    | add x x' h h' => simp only [map_add, h, h']
    | tmul d c =>
      refine (congr_arg ψ (hχ d c)).trans ?_
      rw [map_mul, hψ, hψ', Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      rfl
  · refine (hχ d 1).trans ?_
    rw [← Algebra.TensorProduct.one_def, map_one, mul_one]
    rfl

end

variable {k : Type u} [Field k] [IsAlgClosed k] (J : UnitsResolution.{u, v} k) {N : ℕ}
  (hN : (N : k) ≠ 0) {P : Type u} [CommRing P] [Algebra k P] {ι : Type*} {τ : Type*} [Fintype τ]
  (a : ι → τ → P) {B C : Type u} [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]

include hN

/-- **Smooth base change** for quotients by linear equations. -/
theorem isTorsionEquiv_coneMap [IsLocalRing B] [HasEtaleSections B] [IsLocalRing C]
    [HasEtaleSections C] [Algebra B C] [IsScalarTower k B C] [IsLocalHom (algebraMap B C)]
    (R : Type u) [CommRing R] [Algebra B R] [Algebra.Smooth B R] [Algebra R C] [IsScalarTower B R C]
    [Algebra.WeaklyEtale R C] (y : τ → B) :
    J.IsTorsionEquiv N (coneMap a (IsScalarTower.toAlgHom k B C) y) := by
  obtain ⟨e, he⟩ := exists_coneMap_eq (k := k) a (B := B) (C := C) y
  exact .of_algEquiv (isTorsionEquiv_includeLeft_of_isLocalHom J hN (ConeRing (k := k) a y) R C)
    .refl e (AlgHom.ext fun d ↦ (he d).symm)

end FurtherNotions.WebsterWilliamson
