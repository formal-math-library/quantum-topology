/-
Operators with conditions which are intertwined by injective operators.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Border
import Mathlib.Algebra.Module.LinearMap.Index
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Intertwined operators

Multiplication with a weight which decays is injective, has a dense range and intertwines a
differential operator `D` with its conjugate `T`.  If both are Fredholm of the same index and `T` is
onto, then so is `D`, and the weight carries the kernel of `T` onto that of `D`.  A nonlinear map
whose derivatives are intertwined has a conjugate too.

## Main results

* `FurtherProofs.PropertyP.surjective_of_intertwined`: the operator `D` is onto.
* `FurtherProofs.PropertyP.isInvertible_border_of_intertwined`: operators with conditions.
* `FurtherProofs.PropertyP.exists_conjugate`: nonlinear maps with intertwined derivatives.
-/

open Function
open ContinuousLinearMap (IsFredholm)

namespace FurtherProofs.PropertyP

variable {E F V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {D T : E →L[ℝ] F} {v : E →L[ℝ] E} {u : F →L[ℝ] F} {l : E →L[ℝ] V}
  {m : W →L[ℝ] V}

/-- **Intertwined operators.**  If `T` is onto, then `D` is onto, and its kernel is the image of
that of `T`. -/
theorem surjective_of_intertwined (h : ∀ x, D (v x) = u (T x)) (hv : Injective v)
    (hu : DenseRange u) (hD : IsFredholm D) (hT : Surjective T)
    (hi : D.toLinearMap.index = T.toLinearMap.index) :
    Surjective D ∧ ∀ x, D x = 0 → ∃ y, T y = 0 ∧ v y = x := by
  have := hD.finite_ker
  have h1 : Surjective D := by
    refine LinearMap.range_eq_top.1 (SetLike.coe_injective ?_)
    rw [Submodule.top_coe, ← hD.isClosed_range.closure_eq]
    refine (hu.mono ?_).closure_eq
    rintro _ ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := hT y
    exact ⟨v x, h x⟩
  refine ⟨h1, fun x hx => ?_⟩
  let f : T.ker →ₗ[ℝ] D.ker := v.toLinearMap.restrict fun y hy => by
    have h2 : T y = 0 := hy
    show D (v y) = 0
    rw [h, h2, map_zero]
  have hf : Injective f := fun y z hyz => Subtype.ext (hv (congrArg Subtype.val hyz))
  have := Module.Finite.of_injective f hf
  rw [LinearMap.index_of_surjective h1, LinearMap.index_of_surjective hT, Nat.cast_inj] at hi
  obtain ⟨y, hy⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hi.symm).1 hf ⟨x, hx⟩
  exact ⟨y.1, y.2, congrArg Subtype.val hy⟩

/-- **Operators with conditions which are intertwined**: if `T` with the conditions is invertible,
then so is `D`. -/
theorem isInvertible_border_of_intertwined [CompleteSpace E] [CompleteSpace F] [CompleteSpace V]
    [CompleteSpace W] (h : ∀ x, D (v x) = u (T x)) (hv : Injective v)
    (hu : DenseRange u) (hD : IsFredholm D) (hi : D.toLinearMap.index = T.toLinearMap.index)
    (hT : (border T (l ∘L v) m).IsInvertible) : (border D l m).IsInvertible := by
  obtain ⟨h1, h2, h3⟩ := isInvertible_border_iff.1 hT
  obtain ⟨h4, h5⟩ := surjective_of_intertwined h hv hu hD h1 hi
  refine isInvertible_border_iff.2 ⟨h4, fun x w hx hw => ?_, fun y => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := h5 x hx
    obtain ⟨rfl, rfl⟩ := h2 z w hz hw
    exact ⟨map_zero v, rfl⟩
  · obtain ⟨z, w, hz, hw⟩ := h3 y
    exact ⟨v z, w, by rw [h, hz, map_zero], hw⟩

section Nonlinear

variable [CompleteSpace F] {S : E → F} {S' : E → E →L[ℝ] F} {R : E →L[ℝ] F}

/-- The difference of the values as a mean of the derivatives. -/
theorem integral_deriv_segment_eq (hS : ∀ x, HasFDerivAt S (S' x) x) (hc : Continuous S')
    (x h : E) : (∫ t in (0 : ℝ)..1, S' (x + t • h)) h = S (x + h) - S x := by
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x + t • h) h t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const h).const_add x
  have hc' : Continuous fun t : ℝ => S' (x + t • h) := hc.comp (by fun_prop)
  rw [ContinuousLinearMap.intervalIntegral_apply (hc'.intervalIntegrable 0 1)]
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun t : ℝ => S (x + t • h)) (fun t _ => (hS _).comp_hasDerivAt t (hline t))
    ((hc'.clm_apply continuous_const).intervalIntegrable 0 1)
  simpa using h1

/-- **Conjugation with a weight.**  If `v` and `u` intertwine the derivatives of `S` up to a further
term, then there is a map `N` with `u (N y) = S (v y) - S 0`. -/
theorem exists_conjugate (hS : ∀ x, HasFDerivAt S (S' x) x) {b : ℝ} (hb : 0 ≤ b)
    (hS' : ∀ x y, ‖S' x - S' y‖ ≤ b * ‖x - y‖) (hu : Injective u)
    (h : ∀ x y, S' x (v y) = u (S' x y + R y)) :
    ∃ N : E → F, (∀ y, u (N y) = S (v y) - S 0) ∧ ∀ y, HasFDerivAt N (S' (v y) + R) y := by
  have hc : Continuous S' := by
    refine (LipschitzWith.of_dist_le_mul (K := b.toNNReal) fun x y => ?_).continuous
    rw [dist_eq_norm, dist_eq_norm]
    exact (hS' x y).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal b) (norm_nonneg _))
  have key : ∀ x y, u ((∫ t in (0 : ℝ)..1, S' (x + t • v y)) y + R y) = S (x + v y) - S x :=
    fun x y => by
      have hc' : Continuous fun t : ℝ => S' (x + t • v y) := hc.comp (by fun_prop)
      rw [← integral_deriv_segment_eq hS hc,
        ContinuousLinearMap.intervalIntegral_apply (hc'.intervalIntegrable 0 1),
        ContinuousLinearMap.intervalIntegral_apply (hc'.intervalIntegrable 0 1)]
      simp only [h, map_add]
      rw [intervalIntegral.integral_add, u.intervalIntegral_comp_comm]
      · simp
      · exact (hc'.clm_apply continuous_const).intervalIntegrable 0 1
      · exact (u.continuous.comp (hc'.clm_apply continuous_const)).intervalIntegrable 0 1
      · exact continuous_const.intervalIntegrable 0 1
  refine ⟨fun y => (∫ t in (0 : ℝ)..1, S' (0 + t • v y)) y + R y, fun y => ?_, fun y => ?_⟩
  · rw [key, zero_add]
  have hsub : ∀ k, (∫ t in (0 : ℝ)..1, S' (0 + t • v (y + k))) (y + k) + R (y + k) -
      ((∫ t in (0 : ℝ)..1, S' (0 + t • v y)) y + R y) =
        (∫ t in (0 : ℝ)..1, S' (v y + t • v k)) k + R k := fun k => hu (by
    rw [map_sub, key, key, key, map_add]
    simp)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine (Asymptotics.IsBigO.of_bound (b * ‖v‖) (.of_forall fun k => ?_)).trans_isLittleO
    (Asymptotics.isLittleO_norm_pow_id one_lt_two)
  have hc' : Continuous fun t : ℝ => S' (v y + t • v k) := hc.comp (by fun_prop)
  have h1 : (∫ t in (0 : ℝ)..1, S' (v y + t • v k)) - S' (v y) =
      ∫ t in (0 : ℝ)..1, (S' (v y + t • v k) - S' (v y)) := by
    rw [intervalIntegral.integral_sub (hc'.intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1)]
    simp
  have h2 : ‖(∫ t in (0 : ℝ)..1, S' (v y + t • v k)) - S' (v y)‖ ≤ b * ‖v k‖ := by
    rw [h1]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := b * ‖v k‖)
      fun t ht => ?_).trans_eq (by simp)
    rw [Set.uIoc_of_le zero_le_one] at ht
    refine (hS' _ _).trans ?_
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) ht.2) hb
  have h3 : (∫ t in (0 : ℝ)..1, S' (v y + t • v k)) k + R k - (S' (v y) + R) k =
      ((∫ t in (0 : ℝ)..1, S' (v y + t • v k)) - S' (v y)) k := by
    rw [sub_apply, add_apply]
    abel
  rw [hsub, h3, Real.norm_of_nonneg (by positivity), sq, ← mul_assoc]
  refine (ContinuousLinearMap.le_of_opNorm_le _ h2 k).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (v.le_opNorm k) hb

end Nonlinear

end FurtherProofs.PropertyP
