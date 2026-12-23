/-
The first terms of the constraints of the Drinfeld category of Drinfeld–Yetter modules.
-/
import Canon.Published.LieBialgebra.Constraints

/-!
# The first terms of the constraints of the Drinfeld category

The terms of index `0` and `1` of the associativity constraint and of the braiding on Drinfeld–Yetter
modules. The associativity constraint has no term of index `1`, as an associator has no term of
degree one.
-/

open FormalHom TensorProduct

namespace Published.LieBialgebra.DrinfeldYetterModule

section Comp

variable {R V W X : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [AddCommGroup X] [Module R X] (g : ℕ → (W →ₗ[R] X)) (f : ℕ → (V →ₗ[R] W))

/-- The term of index `0` of a composite of series. -/
theorem comp_term_zero : comp g f 0 = g 0 ∘ₗ f 0 := by
  simp [comp_apply]

/-- The term of index `1` of a composite of series. -/
theorem comp_term_one : comp g f 1 = g 0 ∘ₗ f 1 + g 1 ∘ₗ f 0 := by
  simp [comp_apply, Finset.Nat.antidiagonal_succ]

end Comp

section Eval

variable {R : Type*} [CommRing R] {Φ : GradedCompletion (FreeAlgebra.gradedPart R (Fin 2))}
  {S : Type*} [Ring S] [Algebra R S]

/-- The term of index `1` of the values of a series in two variables. -/
theorem coeff_one_eval_eq {c : Fin 2 → R} (hc : ∑ i, c i • FreeAlgebra.ι R i =
    GradedCompletion.component (FreeAlgebra.gradedPart R (Fin 2)) 1 Φ) (a b : S) :
    PowerSeries.coeff 1 (Associator.eval Φ a b) = c 0 • a + c 1 • b := by
  rw [Associator.coeff_eval, ← hc]
  simp

/-- The values of a Drinfeld associator have no term of index `1`. -/
theorem coeff_one_eval [Algebra ℚ R] {μ : R} (hΦ : Associator.IsDrinfeldAssociator μ Φ) (a b : S) :
    PowerSeries.coeff 1 (Associator.eval Φ a b) = 0 := by
  have h := GradedCompletion.component_mem 1 Φ
  rw [FreeAlgebra.gradedPart, pow_one, Submodule.mem_span_range_iff_exists_fun] at h
  obtain ⟨c, hc⟩ := h
  have h₀ := coeff_one_eval_eq hc (1 : R) 0
  have h₁ := coeff_one_eval_eq hc (0 : R) 1
  rw [hΦ.eval_left] at h₀
  rw [hΦ.eval_right] at h₁
  simp only [PowerSeries.coeff_one, one_ne_zero, if_false, smul_eq_mul, mul_one, mul_zero,
    add_zero, zero_add] at h₀ h₁
  rw [coeff_one_eval_eq hc, ← h₀, ← h₁, zero_smul, zero_smul, add_zero]

end Eval

section Terms

variable {R L U V W : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup U] [Module R U]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] [LieRingModule L U] [LieModule R L U]
  [LieRingModule L V] [LieModule R L V] [LieRingModule L W] [LieModule R L W] {B : LieBialgebra R L}
  [Algebra ℚ R] {Φ : GradedCompletion (FreeAlgebra.gradedPart R (Fin 2))} {μ : R}
  (hΦ : Associator.IsDrinfeldAssociator μ Φ) (K : DrinfeldYetterModule B U)
  (M : DrinfeldYetterModule B V) (N : DrinfeldYetterModule B W)

section

include hΦ

/-- The first term of the associativity constraint is the usual constraint. -/
theorem assocHom_zero : assocHom Φ K M N 0 = (TensorProduct.assoc R U V W).toLinearMap := by
  simp only [assocHom, comp_const, ofSeries_apply, associatorSeries, hΦ.coeff_zero_eval]
  rfl

/-- The associativity constraint has no term of index `1`. -/
theorem assocHom_one : assocHom Φ K M N 1 = 0 := by
  simp only [assocHom, comp_const, ofSeries_apply, associatorSeries, coeff_one_eval hΦ]
  rfl

/-- The first term of the inverse associativity constraint is the usual inverse constraint. -/
theorem assocInv_zero : assocInv Φ K M N 0 = (TensorProduct.assoc R U V W).symm.toLinearMap := by
  simp only [assocInv, const_comp, ofSeries_apply, hΦ.coeff_zero_eval]
  rfl

/-- The inverse associativity constraint has no term of index `1`. -/
theorem assocInv_one : assocInv Φ K M N 1 = 0 := by
  simp only [assocInv, const_comp, ofSeries_apply, coeff_one_eval hΦ, LinearMap.comp_zero]

end

/-- The first term of the braiding is the flip. -/
theorem braidHom_zero : braidHom M N 0 = (TensorProduct.comm R V W).toLinearMap := by
  simp [braidHom, const_comp, ofSeries_apply, PowerSeries.coeff_halfExp, Module.End.one_eq_id]

/-- The term of index `1` of the braiding. -/
theorem braidHom_one : braidHom M N 1 =
    algebraMap ℚ R 2⁻¹ • (TensorProduct.comm R V W).toLinearMap ∘ₗ M.casimir N := by
  simp [braidHom, const_comp, ofSeries_apply, PowerSeries.coeff_halfExp, LinearMap.comp_smul]

/-- The first term of the inverse braiding is the flip. -/
theorem braidInv_zero : braidInv M N 0 = (TensorProduct.comm R W V).toLinearMap := by
  simp [braidInv, comp_const, ofSeries_apply, PowerSeries.coeff_halfExp, Module.End.one_eq_id]

/-- The term of index `1` of the inverse braiding. -/
theorem braidInv_one : braidInv M N 1 =
    -(algebraMap ℚ R 2⁻¹ • M.casimir N ∘ₗ (TensorProduct.comm R W V).toLinearMap) := by
  simp [braidInv, comp_const, ofSeries_apply, PowerSeries.coeff_halfExp, LinearMap.neg_comp,
    LinearMap.smul_comp]

end Terms

end Published.LieBialgebra.DrinfeldYetterModule
