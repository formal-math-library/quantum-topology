/-
Conformal weights in the coordinates of the fundamental weights.
-/
import Canon.Lemmas.QuantumInvariant.WeightFormRing
import Canon.Lemmas.FurtherProofs.AffineModules.HighestCasimir
import Canon.Lemmas.FurtherProofs.AffineModules.Energy
import Canon.Lemmas.FurtherProofs.AffineModules.Mark
import Canon.Lemmas.RootSystem.Walls.AlcoveWeights

/-!
# Conformal weights in coordinates

Let the Chevalley generators and the comarks of the data of an affine algebra be those of a Cartan
datum.  The conformal weight of a highest weight vector of weight `x` and level `ℓ` is
`(x, x + 2 ρ) / (2 (ℓ + h))`, `h` the dual Coxeter number, in the form for which the long roots have
square length `2`.

## Main results

* `LieAlgebra.AffineDatum.form_eq_scaledWeightForm`: the form.
* `LieAlgebra.AffineDatum.IsHighest.energy_eq`: the conformal weight.
-/

noncomputable section

open QuantumGroup LieAlgebra.AffineLaurent

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.AffineDatum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {g : Type*} [LieRing g] [LieAlgebra ℂ g]
  {D : AffineDatum ι g} {C : CartanDatum ι} (hC : C.IsSimple)
  (hA : ∀ i j, D.gen.A i j = C.cartan j i) (hcm : D.comark = C.comark)

include hC hA hcm

/-- The form of two elements of the Cartan subalgebra in the coordinates of the fundamental
weights. -/
theorem form_eq_scaledWeightForm {ω ω' : g} (hω : ω ∈ D.cartan) {x y : ι → ℤ}
    (hx : ∀ i, D.form ω (D.gen.h i) = x i) (hy : ∀ i, D.form ω' (D.gen.h i) = y i) :
    D.form ω ω' = C.scaledWeightForm x y / (C.lacingNumber * C.index) := by
  have hl : (C.lacingNumber : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hC.2.1.lacingNumber_pos.ne'
  have hi : (C.index : ℂ) ≠ 0 := Int.cast_ne_zero.2 (C.index_ne_zero hC.1)
  have hr (i : ι) : (D.ratio i : ℂ) * C.d i = C.lacingNumber := by
    have h := two_mul_ratio_mul_d hC.1 hC.2.1 hA hcm i
    rw [hC.rootNorm_highestRoot] at h
    exact_mod_cast mul_left_cancel₀ two_ne_zero h
  set c : ι → ℂ := fun i => C.d i * (∑ j, C.cartan.adjugate i j * y j : ℤ) /
    (C.lacingNumber * C.index) with hc
  have h1 (k : ι) : D.form (∑ i, c i • D.gen.h i) (D.gen.h k) = D.form ω' (D.gen.h k) := by
    have h2 : ∑ i, C.cartan k i * ∑ j, C.cartan.adjugate i j * y j = C.index * y k :=
      congrFun (show C.cartan.mulVec (C.cartan.adjugate.mulVec y) = C.index • y by
        rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
        rfl) k
    rw [hy, map_sum, LinearMap.sum_apply, eq_comm, ← mul_right_inj' hi]
    have h3 : (C.index : ℂ) * y k = (∑ i, C.cartan k i * ∑ j, C.cartan.adjugate i j * y j : ℤ) := by
      rw [h2]
      push_cast
      rfl
    rw [h3, Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, LinearMap.smul_apply, D.form_symm.eq, form_h_h, hA, smul_eq_mul, hc]
    field_simp
    rw [← hr i]
    push_cast
    ring
  rw [← D.form_symm.eq, ← D.gen.eq_of_mem_cartan h1 hω, map_sum, LinearMap.sum_apply,
    CartanDatum.scaledWeightForm_eq_sum, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, LinearMap.smul_apply, D.form_symm.eq, hx, smul_eq_mul, hc]
  push_cast
  rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

variable [LieAlgebra.IsSimple ℂ g] [FiniteDimensional ℂ g] {M : Type*} [AddCommGroup M]
  [Module ℂ M]

/-- **The conformal weight** of a highest weight vector. -/
theorem IsHighest.energy_eq {ℓ : ℂ} {ρ : D.LevelModule ℓ M} {hρ : IsSmoothModule ρ} {x : ι → ℤ}
    {v : M} (h : D.IsHighest ρ (fun i => (x i : ℂ)) v) :
    energy ρ hρ v = (C.scaledWeightForm x (x + 2 • C.rho) /
      (2 * (C.lacingNumber * (ℓ + C.dualCoxeterNumber) * C.index)) : ℂ) • v := by
  obtain ⟨τ, -, hτ⟩ := D.gen.exists_form_eq D.form_inv D.form_symm D.form_nondegenerate 2
  obtain ⟨ω, hω, hωh⟩ := D.gen.exists_form_eq D.form_inv D.form_symm D.form_nondegenerate
    fun i => (x i : ℂ)
  have hc := D.gen.sum_apply_eq D.form_inv D.form_symm D.form_nondegenerate (Module.finBasis ℂ g)
    (constantRep ρ) hω hτ h.raise fun i => by rw [hωh]; exact h.weight i
  have hcox : D.coxeter = C.dualCoxeterNumber := by
    rw [coxeter, hcm, C.dualCoxeterNumber_eq_sum_comark]
  rw [h.energy_apply, hc, smul_smul, hcox, form_eq_scaledWeightForm hC hA hcm (x := x)
    (y := x + 2 • C.rho) hω hωh fun i => ?_]
  · congr 1
    field_simp
  · rw [map_add, LinearMap.add_apply, hωh, hτ]
    simp [CartanDatum.rho]

end LieAlgebra.AffineDatum
