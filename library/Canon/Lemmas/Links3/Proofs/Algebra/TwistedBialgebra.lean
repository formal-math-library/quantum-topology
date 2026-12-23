import Canon.Lemmas.Algebra.TwistedBialgebra
import Canon.Lemmas.Homfly.VDegree.Swap
import Canon.Other.Proofs.QuantumGroup.TwistedBialgebra

/-!
# Twisted bialgebras over the Laurent polynomials

The proofs have a notion of a twisted bialgebra over `ℤ[q, q⁻¹]`, twisted by the form of a Cartan
datum, in which the product and the unit are data.  These are the official twisted bialgebras for
the unit `q` and the form of the Cartan datum on `ℕ[I]`.

## Main results

* `Published3.Links.TwistedBialgebras.isTwistedBialgebra_iff`: the two notions agree on a graded
  algebra.
* `Published3.Links.TwistedBialgebras.exists_isTwistedBialgebra`: every twisted bialgebra of the
  proofs is one on a graded algebra.
-/

open LaurentPolynomial TensorProduct

namespace Published3.Links.TwistedBialgebras

universe u

variable {I : Type*} (D : Canon.CartanDatum I)

/-- The form of a Cartan datum on `ℕ[I]`, as a biadditive pairing. -/
noncomputable def pairing : (I →₀ ℕ) →+ (I →₀ ℕ) →+ ℤ :=
  Finsupp.liftAddHom fun i => multiplesHom ((I →₀ ℕ) →+ ℤ)
    (Finsupp.liftAddHom fun j => multiplesHom ℤ (D.dot i j))

/-- The pairing is the restriction of the form on `ℤ[I]`. -/
theorem pairing_apply (μ ν : I →₀ ℕ) :
    pairing D μ ν =
      D.form (μ.mapRange Nat.cast Nat.cast_zero) (ν.mapRange Nat.cast Nat.cast_zero) := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add μ μ' h h' =>
    rw [map_add, AddMonoidHom.add_apply, h, h', Finsupp.mapRange_add Nat.cast_add, map_add,
      LinearMap.add_apply]
  | single i m =>
    induction ν using Finsupp.induction_linear with
    | zero => simp
    | add ν ν' h h' => rw [map_add, h, h', Finsupp.mapRange_add Nat.cast_add, map_add]
    | single j n => simp [pairing]

variable [DecidableEq I]

section Algebra

variable {B : Type*} [Ring B] [Algebra ℤ[T;T⁻¹] B] (ℬ : (I →₀ ℕ) → Submodule ℤ[T;T⁻¹] B)
  [GradedAlgebra ℬ] (Δ : B →ₗ[ℤ[T;T⁻¹]] B ⊗[ℤ[T;T⁻¹]] B)

/-- The official twisted product of the tensor square, in terms of the form on `ℤ[I]`. -/
theorem mul_tmul {μ₁ μ₂ ν₁ ν₂ : I →₀ ℕ} {x₁ x₂ y₁ y₂ : B} (_ : x₁ ∈ ℬ μ₁) (hx : x₂ ∈ ℬ μ₂)
    (hy : y₁ ∈ ℬ ν₁) (_ : y₂ ∈ ℬ ν₂) :
    TwistedBialgebra.mul (isUnit_T 1).unit (pairing D) ℬ (x₁ ⊗ₜ x₂) (y₁ ⊗ₜ y₂) =
      (T (-D.form (μ₂.mapRange Nat.cast Nat.cast_zero) (ν₁.mapRange Nat.cast Nat.cast_zero)) :
        ℤ[T;T⁻¹]) • ((x₁ * y₁) ⊗ₜ (x₂ * y₂)) := by
  rw [TwistedBialgebra.mul_tmul_of_mem _ _ ℬ x₁ y₂ hx hy, unit_T_zpow, pairing_apply]

/-- **Twisted bialgebras**: on a graded algebra, `Canon.IsTwistedBialgebra` is the official notion
for the unit `q` and the form of the Cartan datum. -/
theorem isTwistedBialgebra_iff :
    Canon.IsTwistedBialgebra D ℬ (LinearMap.mul ℤ[T;T⁻¹] B) 1 Δ ↔
      IsTwistedBialgebra (isUnit_T 1).unit (pairing D) ℬ Δ := by
  constructor
  · intro h
    refine ⟨LinearMap.ext h.comul_assoc, fun ν x hx => ?_, h.comul_one, fun x y => ?_, ?_⟩
    · refine Submodule.span_le.2 ?_ (h.comul_mem hx)
      rintro _ ⟨μ, μ', hμ, a, ha, b, hb, rfl⟩
      exact TwistedBialgebra.tmul_mem_iSup_range ℬ hμ ha hb
    · obtain ⟨M, hM, hΔ⟩ := h.comul_mul
      refine (hΔ x y).trans ?_
      generalize Δ x = s
      generalize Δ y = t
      induction s using TwistedBialgebra.induction_of_mem ℬ with
      | h0 => simp
      | hadd s s' h h' => rw [map_add, LinearMap.add_apply, h, h', map_add, LinearMap.add_apply]
      | hmem μ₁ μ₂ x₁ x₂ h₁ h₂ =>
        induction t using TwistedBialgebra.induction_of_mem ℬ with
        | h0 => simp
        | hadd t t' h h' => rw [map_add, h, h', map_add]
        | hmem ν₁ ν₂ y₁ y₂ h₁' h₂' =>
          exact (hM h₁ h₂ h₁' h₂').trans (mul_tmul D ℬ h₁ h₂ h₁' h₂').symm
    · obtain ⟨ε, h0, h1, hmul, hl, hr⟩ := h.exists_counit
      exact ⟨AlgHom.ofLinearMap ε h1 hmul, fun ν x hν hx => h0 hν hx,
        LinearMap.ext fun x => (LinearEquiv.eq_symm_apply _).2 (hl x),
        LinearMap.ext fun x => (LinearEquiv.eq_symm_apply _).2 (hr x)⟩
  · intro h
    have hB := DirectSum.Decomposition.isInternal ℬ
    obtain ⟨ε, h0, hl, hr⟩ := h.exists_counit
    refine ⟨hB.submodule_iSupIndep, hB.submodule_iSup_eq_top,
      fun μ ν x y hx hy => SetLike.mul_mem_graded hx hy, SetLike.one_mem_graded ℬ, mul_assoc,
      one_mul, mul_one, fun ν x hx => ?_, LinearMap.congr_fun h.coassoc,
      ⟨ε.toLinearMap, fun ν x hν hx => h0 ν x hν hx, map_one ε, map_mul ε,
        fun x => (LinearEquiv.eq_symm_apply (TensorProduct.lid _ B)).1 (LinearMap.congr_fun hl x),
        fun x => (LinearEquiv.eq_symm_apply (TensorProduct.rid _ B)).1 (LinearMap.congr_fun hr x)⟩,
      h.comul_one, _, fun _ _ _ _ _ _ _ _ => mul_tmul D ℬ, h.comul_mul⟩
    refine SetLike.le_def.1 (iSup_le fun p => ?_) (h.comul_mem ν x hx)
    rintro _ ⟨t, rfl⟩
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => rw [map_add]; exact add_mem hs ht
    | tmul a b => exact Submodule.subset_span ⟨_, _, p.2, a, a.2, b, b.2, rfl⟩

end Algebra

/-- **Twisted bialgebras as data**: the module of a twisted bialgebra in the sense of the proofs is
a graded algebra with its product, unit and grading, and its comultiplication makes this algebra an
official twisted bialgebra. -/
theorem exists_isTwistedBialgebra {A : Type u} [AddCommGroup A] [Module ℤ[T;T⁻¹] A]
    {grade : (I →₀ ℕ) → Submodule ℤ[T;T⁻¹] A} {mul : A →ₗ[ℤ[T;T⁻¹]] A →ₗ[ℤ[T;T⁻¹]] A} {one : A}
    {comul : A →ₗ[ℤ[T;T⁻¹]] A ⊗[ℤ[T;T⁻¹]] A}
    (h : Canon.IsTwistedBialgebra D grade mul one comul) :
    ∃ (B : Type u) (_ : Ring B) (_ : Algebra ℤ[T;T⁻¹] B) (ℬ : (I →₀ ℕ) → Submodule ℤ[T;T⁻¹] B)
      (_ : GradedAlgebra ℬ) (Δ : B →ₗ[ℤ[T;T⁻¹]] B ⊗[ℤ[T;T⁻¹]] B) (e : A ≃ₗ[ℤ[T;T⁻¹]] B),
      IsTwistedBialgebra (isUnit_T 1).unit (pairing D) ℬ Δ ∧ (∀ ν x, e x ∈ ℬ ν ↔ x ∈ grade ν) ∧
        (∀ x y, e (mul x y) = e x * e y) ∧ e one = 1 ∧
          ∀ x, Δ (e x) = TensorProduct.map e.toLinearMap e.toLinearMap (comul x) := by
  let : Ring A :=
    { ‹AddCommGroup A› with
      mul := fun x y => mul x y
      one := one
      mul_assoc := h.mul_assoc
      one_mul := h.one_mul
      mul_one := h.mul_one
      left_distrib := fun x => map_add (mul x)
      right_distrib := fun x y z => LinearMap.congr_fun (map_add mul x y) z
      zero_mul := fun x => LinearMap.congr_fun (map_zero mul) x
      mul_zero := fun x => map_zero (mul x) }
  let : Algebra ℤ[T;T⁻¹] A :=
    Algebra.ofModule (fun r x y => LinearMap.congr_fun (map_smul mul r x) y)
      fun r x y => map_smul (mul x) r y
  let : DirectSum.Decomposition grade := DirectSum.IsInternal.chooseDecomposition grade
    ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
      ⟨h.grade_independent, h.grade_top⟩)
  let : GradedAlgebra grade :=
    { one_mem := h.one_mem
      mul_mem := fun _ _ _ _ hx hy => h.mul_mem hx hy }
  exact ⟨A, inferInstance, inferInstance, grade, inferInstance, comul, LinearEquiv.refl _ _,
    (isTwistedBialgebra_iff D grade comul).1 h, fun _ _ => Iff.rfl, fun _ _ => rfl, rfl,
    fun x => (LinearMap.congr_fun TensorProduct.map_id (comul x)).symm⟩

end Published3.Links.TwistedBialgebras
