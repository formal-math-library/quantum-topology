/-
The exponential expansion of a planar surface.
-/
import Canon.GoldmanTuraev.PlanarSurface
import Canon.Lemmas.KashiwaraVergne.Friedrichs
import Canon.Lemmas.KashiwaraVergne.TanExp

/-!
# The exponential expansion

A standard system of loops `γ₁, …, γₙ` generates `π` freely, so there is a homomorphism `θ` with
`θ(γᵢ) = e^{xᵢ}`.  All its values are exponentials of Lie series.

## Main results

* `FurtherTheory.exists_exponentialExpansion`
-/

noncomputable section

open GoldmanTuraev GradedCompletion KV

namespace FurtherTheory

variable {n : ℕ} {P : PlanarSurface n} {γ : Fin n → P.Pi}

/-- **The exponential expansion**: it takes the loop `γᵢ` to `e^{xᵢ}`. -/
theorem exists_exponentialExpansion (K : Type*) [Field K] [CharZero K] (hγ : P.IsStandardSystem γ) :
    ∃ θ : P.Pi →* Ass K (Fin n),
      (∀ α, ∃ u ∈ lie K (Fin n), θ α = exp u) ∧ ∀ i, θ (γ i) = exp (Ass.gen i) := by
  have h0 : ∀ i : Fin n, component (FreeAlgebra.gradedPart K (Fin n)) 0 (Ass.gen i) = 0 :=
    fun i => Ass.component_zero_eq_zero_iff.2 (by simp [Ass.coeff_gen])
  let g : Fin n → (Ass K (Fin n))ˣ := fun i =>
    ⟨exp (Ass.gen i), exp (-Ass.gen i), exp_mul_exp_neg (h0 i), by
      simpa using exp_mul_exp_neg (x := -Ass.gen i) (by rw [map_neg, h0, neg_zero])⟩
  let e := MulEquiv.ofBijective (FreeGroup.lift γ) hγ.1
  refine ⟨(Units.coeHom _).comp ((FreeGroup.lift g).comp e.symm.toMonoidHom), fun α => ?_,
    fun i => ?_⟩
  · show ∃ v ∈ lie K (Fin n), ((FreeGroup.lift g (e.symm α) : (Ass K (Fin n))ˣ) :
      Ass K (Fin n)) = exp v
    induction e.symm α using FreeGroup.induction_on with
    | C1 => exact ⟨0, zero_mem _, by rw [map_one, Units.val_one, exp_zero]⟩
    | of i => exact ⟨Ass.gen i, gen_mem_lie i, by simp [g]⟩
    | inv_of i hi => exact ⟨-Ass.gen i, neg_mem (gen_mem_lie i), by simp [g]⟩
    | mul x y hx hy =>
      obtain ⟨v, hv, hxv⟩ := hx
      obtain ⟨w, hw, hyw⟩ := hy
      refine ⟨ch v w, ch_mem_lie hv hw, ?_⟩
      rw [map_mul, Units.val_mul, hxv, hyw, ch, exp_log (by
        rw [component_zero_mul, component_zero_exp, component_zero_exp, one_mul])]
  · have : e.symm (γ i) = FreeGroup.of i :=
      e.symm_apply_eq.2 (FreeGroup.lift_apply_of (f := γ)).symm
    simp [this, g]

/-- The terms of `e^{xᵢ}` of length at most one. -/
theorem coeff_exp_gen {K : Type*} [Field K] [CharZero K] (i : Fin n) :
    Ass.coeff [] (exp (Ass.gen i : Ass K (Fin n))) = 1 ∧
      ∀ j, Ass.coeff [j] (exp (Ass.gen i : Ass K (Fin n))) = if i = j then 1 else 0 := by
  refine ⟨?_, fun j => ?_⟩ <;>
    simp [Ass.coeff_exp, Ass.coeff_one, Ass.coeff_gen, Finset.sum_range_succ, eq_comm]

end FurtherTheory

end
