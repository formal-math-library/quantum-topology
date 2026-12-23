/-
The cube bound on the exponent of a semisimple cosemisimple Hopf algebra over any field.
-/
import Canon.Lemmas.Hopf.ExponentCube
import Canon.Lemmas.StandardForms.FrobeniusSchur.EtingofGelaki
import Canon.Lemmas.StandardForms.HopfExponent.BaseChange

/-!
# The cube bound of Etingof and Gelaki over any field

Let `H` be a semisimple Hopf algebra of dimension `n` over a field `k` with a normalised left
integral `φ : H → k`, so `H` is also cosemisimple. Over an algebraically closed field of positive
characteristic `H` lifts to characteristic zero, where the `n ^ 3`-th Sweedler power is trivial,
and Sweedler powers commute with reduction. Any other field is reached from its algebraic closure.

* `FurtherTheorems.HopfExponent.map_convPow_id`: Sweedler powers commute with maps of Hopf algebras
  over a change of the ring of scalars.
* `FurtherTheorems.HopfExponent.isInvolutory`: the antipode is an involution.
* `FurtherTheorems.HopfExponent.convPow_id_finrank_cube`: the `n ^ 3`-th Sweedler power is trivial.
-/

open Coalgebra HopfAlgebra TensorProduct WithConv
open StandardForms.FrobeniusSchur StandardForms.HopfExponent

universe u v

namespace FurtherTheorems.HopfExponent

section ChangeOfScalars

variable {W k A H : Type*} [CommRing W] [Field k] [Algebra W k] [Ring A] [HopfAlgebra W A]
  [Ring H] [HopfAlgebra k H] [Algebra W H] [IsScalarTower W k H] {r : A →ₐ[W] H}
  (hΔ : ∀ x, reduceTwo r (comul (R := W) x) = comul (R := k) (r x))
  (hε : ∀ x, algebraMap W k (counit x) = counit (R := k) (r x))

include hΔ hε

/-- An algebra map `r` that carries comultiplication and counit over to those of a Hopf algebra
over another ring of scalars carries Sweedler powers to Sweedler powers. -/
theorem map_convPow_id (n : ℕ) (x : A) :
    r ((toConv (LinearMap.id (R := W) (M := A)) ^ n).ofConv x) =
      (toConv (LinearMap.id (R := k) (M := H)) ^ n).ofConv (r x) := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero, pow_zero, LinearMap.convOne_apply, LinearMap.convOne_apply, AlgHom.commutes,
      ← hε, ← IsScalarTower.algebraMap_apply]
  | succ n ih =>
    rw [pow_succ, pow_succ, LinearMap.convMul_apply, LinearMap.convMul_apply, ← hΔ]
    induction comul (R := W) x using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul p q => simp [ih]

/-- A trivial Sweedler power of the target is trivial on the source of an injective map. -/
theorem convPow_id_eq_one_of_injective (hr : Function.Injective r) {n : ℕ}
    (h : toConv (LinearMap.id (R := k) (M := H)) ^ n = 1) :
    toConv (LinearMap.id (R := W) (M := A)) ^ n = 1 :=
  WithConv.ext <| LinearMap.ext fun x => hr <| by
    rw [map_convPow_id hΔ hε, h, ← pow_zero (toConv LinearMap.id), ← map_convPow_id hΔ hε,
      pow_zero]

/-- A trivial Sweedler power of the source is trivial on the target of a surjective map. -/
theorem convPow_id_eq_one_of_surjective (hr : Function.Surjective r) {n : ℕ}
    (h : toConv (LinearMap.id (R := W) (M := A)) ^ n = 1) :
    toConv (LinearMap.id (R := k) (M := H)) ^ n = 1 :=
  WithConv.ext <| LinearMap.ext fun y => by
    obtain ⟨x, rfl⟩ := hr y
    rw [← map_convPow_id hΔ hε, h, ← pow_zero (toConv LinearMap.id), map_convPow_id hΔ hε,
      pow_zero]

end ChangeOfScalars

/-- A trivial Sweedler power of `K ⊗ A` is trivial on `A`. -/
theorem convPow_id_eq_one_of_baseChange {W A : Type*} (K : Type*) [CommRing W] [Ring A]
    [HopfAlgebra W A] [Module.Flat W A] [Field K] [Algebra W K]
    (hK : Function.Injective (algebraMap W K)) {n : ℕ}
    (h : toConv (LinearMap.id (R := K) (M := K ⊗[W] A)) ^ n = 1) :
    toConv (LinearMap.id (R := W) (M := A)) ^ n = 1 := by
  refine convPow_id_eq_one_of_injective (k := K) (r := Algebra.TensorProduct.includeRight)
    (fun x => ?_) (fun x => ?_) (Algebra.TensorProduct.includeRight_injective hK) h
  · rw [Algebra.TensorProduct.includeRight_apply, TensorProduct.comul_tmul,
      CommSemiring.comul_apply]
    induction comul (R := W) x using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq, TensorProduct.tmul_add]
    | tmul p q => simp
  · simp [Algebra.algebraMap_eq_smul_one]

section AlgClosed

variable {k : Type u} {H : Type v} [Field k] [IsAlgClosed k] [Ring H] [HopfAlgebra k H]
  [FiniteDimensional k H] [IsSemisimpleRing H] {φ : H →ₗ[k] k}

/-- The antipode of a semisimple cosemisimple Hopf algebra over an algebraically closed field is an
involution. -/
theorem isInvolutory_of_isAlgClosed (hφ : Hopf.IsLeftIntegralOn k φ) (hφ1 : φ 1 = 1) :
    Hopf.IsInvolutory k H := by
  obtain ⟨p, hp⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with hpp | rfl
  · have := Fact.mk hpp
    exact isInvolutory_of_cosemisimple hφ hφ1 p
  · have := CharP.charP_to_charZero k
    exact Hopf.isInvolutory_of_isSemisimpleRing k H

/-- The Sweedler power with index the cube of the dimension is trivial on a semisimple cosemisimple
Hopf algebra over an algebraically closed field. -/
theorem convPow_id_finrank_cube_of_isAlgClosed (hφ : Hopf.IsLeftIntegralOn k φ) (hφ1 : φ 1 = 1) :
    toConv (LinearMap.id : H →ₗ[k] H) ^ (Module.finrank k H ^ 3) = 1 := by
  obtain ⟨p, hp⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with hpp | rfl
  · have := Fact.mk hpp
    obtain ⟨W, _, _, _, _, _, _, A, _, _, ι, _, b, c, r, hbc, hsur, hΔ, hε, hTr⟩ :=
      exists_charZero_lift hφ hφ1 p
    let K := AlgebraicClosure (FractionRing W)
    have hWK : Function.Injective (algebraMap W K) := algebraMap_algebraicClosure_injective W
    have : CharZero K := charZero_of_injective_algebraMap hWK
    have := Module.Free.of_basis b
    have := Module.Finite.of_basis b
    have : IsSemisimpleRing (K ⊗[W] A) := isSemisimpleRing_of_lift hφ hφ1 b c r hbc hTr
    have hK := Hopf.convPow_id_finrank_cube
      (Hopf.isInvolutory_of_isSemisimpleRing K (K ⊗[W] A))
    rw [Module.finrank_baseChange, Module.finrank_eq_card_basis b,
      ← Module.finrank_eq_card_basis c] at hK
    exact convPow_id_eq_one_of_surjective hΔ hε hsur (convPow_id_eq_one_of_baseChange K hWK hK)
  · have := CharP.charP_to_charZero k
    exact Hopf.convPow_id_finrank_cube (Hopf.isInvolutory_of_isSemisimpleRing k H)

end AlgClosed

variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H] {φ : H →ₗ[k] k}

/-- A normalised left integral on `H` extends to one on `K ⊗ H`. -/
theorem exists_integralOn_baseChange (K : Type*) [Field K] [Algebra k K]
    (hφ : Hopf.IsLeftIntegralOn k φ) (hφ1 : φ 1 = 1) :
    ∃ ψ : K ⊗[k] H →ₗ[K] K, Hopf.IsLeftIntegralOn K ψ ∧ ψ 1 = 1 := by
  let ψ : K ⊗[k] H →ₗ[K] K := (TensorProduct.AlgebraTensorModule.rid k K K).toLinearMap ∘ₗ
    φ.baseChange K
  have hψ : ∀ a x, ψ (a ⊗ₜ x) = φ x • a := fun a x => by simp [ψ]
  refine ⟨ψ, fun x => ?_, by rw [Algebra.TensorProduct.one_def, hψ, hφ1, one_smul]⟩
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_smul]
  | tmul a x =>
    have key : ∀ z : H ⊗[k] H, TensorProduct.rid K (K ⊗[k] H) (ψ.lTensor (K ⊗[k] H)
        (TensorProduct.AlgebraTensorModule.tensorTensorTensorComm k K k K K K H H
          (((1 : K) ⊗ₜ[K] a) ⊗ₜ[k] z))) = a ⊗ₜ[k] TensorProduct.rid k H (φ.lTensor H z) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, TensorProduct.tmul_add, hp, hq]
      | tmul p q => simp [hψ, TensorProduct.smul_tmul']
    rw [TensorProduct.comul_tmul, CommSemiring.comul_apply, key, hφ x, hψ,
      Algebra.TensorProduct.one_def, TensorProduct.tmul_smul]
    simp [TensorProduct.smul_tmul']

variable [FiniteDimensional k H] [IsSemisimpleRing H]

/-- The antipode of a semisimple cosemisimple Hopf algebra over any field is an involution. -/
theorem isInvolutory (hφ : Hopf.IsLeftIntegralOn k φ) (hφ1 : φ 1 = 1) :
    Hopf.IsInvolutory k H := by
  let K := AlgebraicClosure k
  have := isSemisimpleRing_baseChange (k := k) (H := H) K
  obtain ⟨ψ, hψ, hψ1⟩ := exists_integralOn_baseChange K hφ hφ1
  intro x
  refine Algebra.TensorProduct.includeRight_injective (algebraMap k K).injective ?_
  simpa [antipode_baseChange] using isInvolutory_of_isAlgClosed hψ hψ1 ((1 : K) ⊗ₜ[k] x)

/-- The Sweedler power with index the cube of the dimension is trivial on a semisimple cosemisimple
Hopf algebra over any field. -/
theorem convPow_id_finrank_cube (hφ : Hopf.IsLeftIntegralOn k φ) (hφ1 : φ 1 = 1) :
    toConv (LinearMap.id : H →ₗ[k] H) ^ (Module.finrank k H ^ 3) = 1 := by
  let K := AlgebraicClosure k
  have := isSemisimpleRing_baseChange (k := k) (H := H) K
  obtain ⟨ψ, hψ, hψ1⟩ := exists_integralOn_baseChange K hφ hφ1
  have hK := convPow_id_finrank_cube_of_isAlgClosed hψ hψ1
  rw [Module.finrank_baseChange] at hK
  exact convPow_id_eq_one_of_baseChange K (algebraMap k K).injective hK

end FurtherTheorems.HopfExponent
