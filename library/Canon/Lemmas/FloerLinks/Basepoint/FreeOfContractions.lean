/-
Freeness over the algebra of two marked points from two contracting operators.
-/
import Canon.Khovanov.BasepointAction
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Modules over the algebra of two points with contracting operators

A module over `K[X₀, X₁] / (X₀², X₁²)` that has two commuting linear operators of square zero,
each of which inverts its variable by contraction and commutes with the other variable, is free:
it is the base change of the common kernel of the operators.

## Main results

* `FloerLinks.Basepoint.free_of_contractions`: the freeness.
-/

namespace FloerLinks.Basepoint

open KhovanovB MvPolynomial
open scoped TensorProduct

variable (K : Type*) [Field K]

/-- The variable of one of two points in their algebra. -/
noncomputable def var (i : Fin 2) : BasepointAlgebra K (Fin 2) :=
  Ideal.Quotient.mk _ (X i)

/-- The square of a variable is zero in the algebra of the points. -/
theorem var_mul_self (i : Fin 2) : var K i * var K i = 0 := by
  rw [var, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, ← pow_two]
  exact Ideal.subset_span ⟨i, rfl⟩

/-- Every element of the algebra of two points is a combination of the four square-free
monomials. -/
theorem exists_eq_combination (c : BasepointAlgebra K (Fin 2)) :
    ∃ a b b' d : K, c = algebraMap K _ a + algebraMap K _ b * var K 0 +
      algebraMap K _ b' * var K 1 + algebraMap K _ d * (var K 0 * var K 1) := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective c
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨a, 0, 0, 0, by simp; rfl⟩
  | add f g hf hg =>
    obtain ⟨a, b, b', d, h⟩ := hf
    obtain ⟨a₁, b₁, b₁', d₁, h₁⟩ := hg
    exact ⟨a + a₁, b + b₁, b' + b₁', d + d₁, by rw [map_add, h, h₁]; simp only [map_add]; ring⟩
  | mul_X f i hf =>
    obtain ⟨a, b, b', d, h⟩ := hf
    have h₀ := var_mul_self K 0
    have h₁ := var_mul_self K 1
    rw [map_mul, h, show Ideal.Quotient.mk _ (X i : MvPolynomial (Fin 2) K) = var K i from rfl]
    fin_cases i
    · refine ⟨0, a, 0, b', ?_⟩
      simp only [map_zero, Fin.zero_eta]
      linear_combination (algebraMap K (BasepointAlgebra K (Fin 2)) b +
        algebraMap K (BasepointAlgebra K (Fin 2)) d * var K 1) * h₀
    · refine ⟨0, 0, a, b, ?_⟩
      simp only [map_zero, Fin.mk_one]
      linear_combination (algebraMap K (BasepointAlgebra K (Fin 2)) b' +
        algebraMap K (BasepointAlgebra K (Fin 2)) d * var K 0) * h₁

/-- **Freeness from contractions.**  Two commuting operators of square zero, linear over the
field, each a contraction for its variable and commuting with the other one, make a module over
the algebra of two points free. -/
theorem free_of_contractions {M : Type*} [AddCommGroup M]
    [Module (BasepointAlgebra K (Fin 2)) M] (ν : Fin 2 → M →+ M)
    (hlin : ∀ i (c : K) m, ν i (algebraMap K (BasepointAlgebra K (Fin 2)) c • m) =
      algebraMap K (BasepointAlgebra K (Fin 2)) c • ν i m)
    (hone : ∀ i m, ν i (var K i • m) + var K i • ν i m = m)
    (hfar : ∀ i j, i ≠ j → ∀ m, ν i (var K j • m) = var K j • ν i m)
    (hsq : ∀ i m, ν i (ν i m) = 0) (hcomm : ∀ m, ν 0 (ν 1 m) = ν 1 (ν 0 m)) :
    Module.Free (BasepointAlgebra K (Fin 2)) M := by
  let : Module K M := Module.compHom M (algebraMap K (BasepointAlgebra K (Fin 2)))
  have : IsScalarTower K (BasepointAlgebra K (Fin 2)) M := ⟨fun a b m =>
    (congrArg (· • m) (Algebra.smul_def a b)).trans (mul_smul _ _ _)⟩
  let ν' : Fin 2 → M →ₗ[K] M := fun i => { (ν i) with map_smul' := hlin i }
  let core : Submodule K M := LinearMap.ker (ν' 0) ⊓ LinearMap.ker (ν' 1)
  have hcore : ∀ k : core, ν 0 (k : M) = 0 ∧ ν 1 (k : M) = 0 := fun k => k.2
  let Φ : (BasepointAlgebra K (Fin 2)) ⊗[K] core →ₗ[BasepointAlgebra K (Fin 2)] M :=
    core.subtype.liftBaseChange _
  -- the four coordinates
  let X' : Fin 2 → M →ₗ[K] M := fun i => DistribSMul.toLinearMap K M (var K i)
  let cut : Fin 2 → M →ₗ[K] M := fun i => ν' i ∘ₗ X' i
  have memcore : ∀ m, ν 0 m = 0 → ν 1 m = 0 → m ∈ core := fun m h h' => ⟨h, h'⟩
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have cut0 : ∀ m, ν 1 (ν 0 (var K 0 • m)) = ν 0 (var K 0 • ν 1 m) := fun m => by
    rw [← hcomm, hfar 1 0 h01.symm]
  let c₀ : M →ₗ[K] core := LinearMap.codRestrict core (cut 0 ∘ₗ cut 1) fun m =>
    memcore _ (hsq _ _) (by
      show ν 1 (ν 0 (var K 0 • ν 1 (var K 1 • m))) = 0
      rw [cut0, hsq, smul_zero, map_zero])
  let c₁ : M →ₗ[K] core := LinearMap.codRestrict core (ν' 0 ∘ₗ cut 1) fun m =>
    memcore _ (hsq _ _) (by
      show ν 1 (ν 0 (ν 1 (var K 1 • m))) = 0
      rw [hcomm, hsq])
  let c₂ : M →ₗ[K] core := LinearMap.codRestrict core (cut 0 ∘ₗ ν' 1) fun m =>
    memcore _ (hsq _ _) (by
      show ν 1 (ν 0 (var K 0 • ν 1 m)) = 0
      rw [cut0, hsq, smul_zero, map_zero])
  let c₃ : M →ₗ[K] core := LinearMap.codRestrict core (ν' 0 ∘ₗ ν' 1) fun m =>
    memcore _ (hsq _ _) (by
      show ν 1 (ν 0 (ν 1 m)) = 0
      rw [hcomm, hsq])
  let Ψ : M →ₗ[K] (BasepointAlgebra K (Fin 2)) ⊗[K] core :=
    TensorProduct.mk K _ core 1 ∘ₗ c₀ + TensorProduct.mk K _ core (var K 0) ∘ₗ c₁ +
      TensorProduct.mk K _ core (var K 1) ∘ₗ c₂ +
      TensorProduct.mk K _ core (var K 0 * var K 1) ∘ₗ c₃
  have hΨ : ∀ m, Ψ m = 1 ⊗ₜ c₀ m + var K 0 ⊗ₜ c₁ m + var K 1 ⊗ₜ c₂ m +
      (var K 0 * var K 1) ⊗ₜ c₃ m := fun _ => rfl
  have right : ∀ m, Φ (Ψ m) = m := fun m => by
    rw [hΨ]
    simp only [Φ, map_add, LinearMap.liftBaseChange_tmul, one_smul, mul_smul]
    show ν 0 (var K 0 • ν 1 (var K 1 • m)) + var K 0 • ν 0 (ν 1 (var K 1 • m)) +
      var K 1 • ν 0 (var K 0 • ν 1 m) + var K 0 • var K 1 • ν 0 (ν 1 m) = m
    rw [hone 0, ← hfar 0 1 h01 (var K 0 • ν 1 m), ← hfar 0 1 h01 (ν 1 m), smul_comm (var K 1),
      add_assoc, hone 0, hone 1]
  have core0 : ∀ k : core, ν 0 (var K 0 • (k : M)) = k := fun k => by
    simpa [(hcore k).1] using hone 0 (k : M)
  have core1 : ∀ k : core, ν 1 (var K 1 • (k : M)) = k := fun k => by
    simpa [(hcore k).2] using hone 1 (k : M)
  have core01 : ∀ k : core, ν 0 (var K 1 • (k : M)) = 0 := fun k => by
    rw [hfar 0 1 h01, (hcore k).1, smul_zero]
  have core10 : ∀ k : core, ν 1 (var K 0 • (k : M)) = 0 := fun k => by
    rw [hfar 1 0 h01.symm, (hcore k).2, smul_zero]
  have sq : ∀ i (m : M), var K i • var K i • m = 0 := fun i m => by
    rw [← mul_smul, var_mul_self]
    exact zero_smul (BasepointAlgebra K (Fin 2)) m
  -- the coordinates of the four kinds of multiples of an element of the core
  have left : ∀ (c : BasepointAlgebra K (Fin 2)) (k : core), Ψ (c • (k : M)) = c ⊗ₜ k := by
    intro c k
    have e₀ : Ψ (k : M) = 1 ⊗ₜ k := by
      have a₀ : c₀ (k : M) = k := Subtype.ext (by
        show ν 0 (var K 0 • ν 1 (var K 1 • (k : M))) = k
        rw [core1, core0])
      have a₁ : c₁ (k : M) = 0 := Subtype.ext (by
        show ν 0 (ν 1 (var K 1 • (k : M))) = 0
        rw [core1, (hcore k).1])
      have a₂ : c₂ (k : M) = 0 := Subtype.ext (by
        show ν 0 (var K 0 • ν 1 (k : M)) = 0
        rw [(hcore k).2, smul_zero, map_zero])
      have a₃ : c₃ (k : M) = 0 := Subtype.ext (by
        show ν 0 (ν 1 (k : M)) = 0
        rw [(hcore k).2, map_zero])
      rw [hΨ, a₀, a₁, a₂, a₃]
      simp
    have e₁ : Ψ (var K 0 • (k : M)) = var K 0 ⊗ₜ k := by
      have a₀ : c₀ (var K 0 • (k : M)) = 0 := Subtype.ext (by
        show ν 0 (var K 0 • ν 1 (var K 1 • var K 0 • (k : M))) = 0
        rw [smul_comm (var K 1), hfar 1 0 h01.symm, core1, sq, map_zero])
      have a₁ : c₁ (var K 0 • (k : M)) = k := Subtype.ext (by
        show ν 0 (ν 1 (var K 1 • var K 0 • (k : M))) = k
        rw [smul_comm (var K 1), hfar 1 0 h01.symm, core1, core0])
      have a₂ : c₂ (var K 0 • (k : M)) = 0 := Subtype.ext (by
        show ν 0 (var K 0 • ν 1 (var K 0 • (k : M))) = 0
        rw [core10, smul_zero, map_zero])
      have a₃ : c₃ (var K 0 • (k : M)) = 0 := Subtype.ext (by
        show ν 0 (ν 1 (var K 0 • (k : M))) = 0
        rw [core10, map_zero])
      rw [hΨ, a₀, a₁, a₂, a₃]
      simp
    have e₂ : Ψ (var K 1 • (k : M)) = var K 1 ⊗ₜ k := by
      have a₀ : c₀ (var K 1 • (k : M)) = 0 := Subtype.ext (by
        show ν 0 (var K 0 • ν 1 (var K 1 • var K 1 • (k : M))) = 0
        rw [sq, map_zero, smul_zero, map_zero])
      have a₁ : c₁ (var K 1 • (k : M)) = 0 := Subtype.ext (by
        show ν 0 (ν 1 (var K 1 • var K 1 • (k : M))) = 0
        rw [sq, map_zero, map_zero])
      have a₂ : c₂ (var K 1 • (k : M)) = k := Subtype.ext (by
        show ν 0 (var K 0 • ν 1 (var K 1 • (k : M))) = k
        rw [core1, core0])
      have a₃ : c₃ (var K 1 • (k : M)) = 0 := Subtype.ext (by
        show ν 0 (ν 1 (var K 1 • (k : M))) = 0
        rw [core1, (hcore k).1])
      rw [hΨ, a₀, a₁, a₂, a₃]
      simp
    have e₃ : Ψ ((var K 0 * var K 1) • (k : M)) = (var K 0 * var K 1) ⊗ₜ k := by
      have a₀ : c₀ ((var K 0 * var K 1) • (k : M)) = 0 := Subtype.ext (by
        show ν 0 (var K 0 • ν 1 (var K 1 • (var K 0 * var K 1) • (k : M))) = 0
        rw [mul_smul, smul_comm (var K 1), sq, smul_zero, map_zero, smul_zero, map_zero])
      have a₁ : c₁ ((var K 0 * var K 1) • (k : M)) = 0 := Subtype.ext (by
        show ν 0 (ν 1 (var K 1 • (var K 0 * var K 1) • (k : M))) = 0
        rw [mul_smul, smul_comm (var K 1), sq, smul_zero, map_zero, map_zero])
      have a₂ : c₂ ((var K 0 * var K 1) • (k : M)) = 0 := Subtype.ext (by
        show ν 0 (var K 0 • ν 1 ((var K 0 * var K 1) • (k : M))) = 0
        rw [mul_smul, hfar 1 0 h01.symm, core1, sq, map_zero])
      have a₃ : c₃ ((var K 0 * var K 1) • (k : M)) = k := Subtype.ext (by
        show ν 0 (ν 1 ((var K 0 * var K 1) • (k : M))) = k
        rw [mul_smul, hfar 1 0 h01.symm, core1, core0])
      rw [hΨ, a₀, a₁, a₂, a₃]
      simp
    obtain ⟨a, b, b', d, rfl⟩ := exists_eq_combination K c
    simp only [add_smul, mul_smul, algebraMap_smul, map_add, map_smul,
      TensorProduct.add_tmul]
    rw [← mul_smul (var K 0), e₀, e₁, e₂, e₃]
    simp only [TensorProduct.smul_tmul', Algebra.algebraMap_eq_smul_one, smul_one_mul]
  have hinj : Function.Injective Φ := by
    refine Function.LeftInverse.injective (g := Ψ) fun x => ?_
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul c k => simpa [Φ] using left c k
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  exact Module.Free.of_equiv (LinearEquiv.ofBijective Φ ⟨hinj, fun m => ⟨Ψ m, right m⟩⟩)

end FloerLinks.Basepoint
