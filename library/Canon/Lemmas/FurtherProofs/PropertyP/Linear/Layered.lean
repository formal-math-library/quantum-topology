/-
Operators on twisted functions which commute with functions of the time.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.TwistedOperator

/-!
# Operators which commute with functions of the time

On a manifold with an exhaustion `τ` a bounded operator on the twisted functions may commute with
the functions of `τ` which vanish up to some level, as the operators on the slices of an end do.

## Main definitions

* `FurtherProofs.PropertyP.IsLayeredAbove R τ b`: such operators.

## Main results

* `FurtherProofs.PropertyP.IsLayeredAbove.norm_adjoint_le`: operators which are small on slabs
  have small adjoints there.
-/

open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace
open Set Manifold MeasureTheory ContinuousLinearMap

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {G : Type*} [Group G] [MulAction G M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {s : G → W →L[ℝ] W} {W₀ : Submodule ℝ W} {τ : M → ℝ} {R R' : ℝ}
  {b b' : TwistedLp r V₀ 2 (frameVolume e) →L[ℝ] TwistedLp s W₀ 2 (frameVolume e)}

/-- The operator `b` commutes with the functions of `τ` which vanish up to `R`. -/
def IsLayeredAbove (R : ℝ) (τ : M → ℝ)
    (b : TwistedLp r V₀ 2 (frameVolume e) →L[ℝ] TwistedLp s W₀ 2 (frameVolume e)) : Prop :=
  ∀ (ψ : ℝ → ℝ) (hψ : IsBoundedCutoff e fun x => ψ (τ x)), (∀ t ≤ R, ψ t = 0) →
    ∀ f f' : TwistedLp r V₀ 2 (frameVolume e), f'.1 = lpSmul V hψ f.1 →
      (b f').1 = lpSmul W hψ (b f).1

/-- Multiplication by a field commutes with functions. -/
theorem isLayeredAbove_twistedField {A : M → V →L[ℝ] W} (hA : MemLp A ∞ (frameVolume e))
    (h : IsTwistedField A r V₀ s W₀) (R : ℝ) (τ : M → ℝ) :
    IsLayeredAbove R τ (twistedField (frameVolume e) A hA h) := fun ψ hψ _ f f' hf => by
  refine Lp.ext ?_
  have h1 : (twistedField (frameVolume e) A hA h f').1 =ᵐ[frameVolume e] fun x => A x (f'.1 x) :=
    coeFn_fieldMulL hA f'.1
  have h2 : (twistedField (frameVolume e) A hA h f).1 =ᵐ[frameVolume e] fun x => A x (f.1 x) :=
    coeFn_fieldMulL hA f.1
  rw [hf] at h1
  filter_upwards [h1, h2, coeFn_lpSmul hψ f.1,
    coeFn_lpSmul hψ (twistedField (frameVolume e) A hA h f).1] with x h1 h2 h3 h4
  rw [h1, h4, h2, h3, map_smul]

namespace IsLayeredAbove

theorem mono (hb : IsLayeredAbove R τ b) (hR : R ≤ R') : IsLayeredAbove R' τ b :=
  fun ψ hψ h0 => hb ψ hψ fun t ht => h0 t (ht.trans hR)

protected theorem add (hb : IsLayeredAbove R τ b) (hb' : IsLayeredAbove R τ b') :
    IsLayeredAbove R τ (b + b') := fun ψ hψ h0 f f' hf => by
  show (b f').1 + (b' f').1 = lpSmul W hψ ((b f).1 + (b' f).1)
  rw [hb ψ hψ h0 f f' hf, hb' ψ hψ h0 f f' hf, map_add]

protected theorem sub (hb : IsLayeredAbove R τ b) (hb' : IsLayeredAbove R τ b') :
    IsLayeredAbove R τ (b - b') := fun ψ hψ h0 f f' hf => by
  show (b f').1 - (b' f').1 = lpSmul W hψ ((b f).1 - (b' f).1)
  rw [hb ψ hψ h0 f f' hf, hb' ψ hψ h0 f f' hf, map_sub]

variable (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x)
include hτG

theorem isLayered (hb : IsLayeredAbove R τ b) : IsLayered τ (extendTwisted b) :=
  isLayered_extendTwisted hτG hb

protected theorem adjoint (hb : IsLayeredAbove R τ b) : IsLayeredAbove R τ (adjoint b) :=
  fun ψ hψ h0 g g' hg => by
    have hG : ∀ (a : G) (x : M), ψ (τ (a • x)) = ψ (τ x) := fun a x => by rw [hτG]
    have h1 : g' = twistedSmul hψ hG g := Subtype.ext hg
    refine congrArg Subtype.val (?_ : adjoint b g' = twistedSmul hψ hG (adjoint b g))
    refine ext_inner_right ℝ fun f => ?_
    have h2 : b (twistedSmul hψ hG f) = twistedSmul hψ hG (b f) :=
      Subtype.ext (hb ψ hψ h0 f _ rfl)
    rw [adjoint_inner_left, h1]
    refine (inner_lpSmul hψ g.1 (b f).1).trans ?_
    refine Eq.trans ?_ (inner_lpSmul hψ (adjoint b g).1 f.1).symm
    refine (congrArg (fun u => ⟪g, u⟫) h2.symm).trans ?_
    exact (adjoint_inner_left b _ _).symm

/-- **An operator which is small on the functions with support in a slab** has an adjoint which is
small on a smaller slab. -/
theorem norm_adjoint_le (hb : IsLayeredAbove R τ b) (hτ : IsExhaustion e τ) {m l t : ℝ}
    (hm0 : 0 ≤ m) (hl : 1 ≤ l) (hR : R + l ≤ t)
    (hm : ∀ f, (∀ᵐ x ∂frameVolume e, l < |τ x - t| → f.1 x = 0) → ‖b f‖ ≤ m * ‖f‖)
    {g : TwistedLp s W₀ 2 (frameVolume e)}
    (hg : ∀ᵐ x ∂frameVolume e, l - 1 < |τ x - t| → g.1 x = 0) : ‖adjoint b g‖ ≤ m * ‖g‖ := by
  -- a function of the time which is one on the smaller slab
  set ψ : ℝ → ℝ := fun a => stepCutoff (t + l - 1) a - stepCutoff (t - l) a
  obtain ⟨D, hD0, hD⟩ := exists_bound_deriv_stepCutoff
  have hψ1 : ∀ a, |ψ a| ≤ 1 := fun a => abs_le.2 ⟨by
    linarith [stepCutoff_nonneg (t + l - 1) a, stepCutoff_le_one (t - l) a], by
    linarith [stepCutoff_nonneg (t - l) a, stepCutoff_le_one (t + l - 1) a]⟩
  have hψ : IsBoundedCutoff e fun x => ψ (τ x) :=
    hτ.isBoundedCutoff_comp (ψ := ψ)
      ((contDiff_stepCutoff _).sub (contDiff_stepCutoff _)) (C := max 1 (D + D)) fun a =>
      ⟨(hψ1 a).trans (le_max_left _ _), by
        rw [deriv_fun_sub (((contDiff_stepCutoff _).differentiable (by simp)) a)
          (((contDiff_stepCutoff _).differentiable (by simp)) a)]
        exact ((abs_sub _ _).trans (add_le_add (hD _ _) (hD _ _))).trans (le_max_right _ _)⟩
  have hG : ∀ (a : G) (x : M), ψ (τ (a • x)) = ψ (τ x) := fun a x => by rw [hτG]
  have hin : ∀ a, |a - t| ≤ l - 1 → ψ a = 1 := fun a ha => by
    obtain ⟨h1, h2⟩ := abs_le.1 ha
    simp only [ψ]
    rw [stepCutoff_eq_one (by linarith), stepCutoff_eq_zero (by linarith), sub_zero]
  have hout : ∀ a, l < |a - t| → ψ a = 0 := fun a ha => by
    simp only [ψ]
    rcases lt_abs.1 ha with h1 | h1
    · rw [stepCutoff_eq_zero (by linarith), stepCutoff_eq_zero (by linarith), sub_zero]
    · rw [stepCutoff_eq_one (by linarith), stepCutoff_eq_one (by linarith), sub_self]
  have h0 : ∀ a ≤ R, ψ a = 0 := fun a ha => by
    simp only [ψ]
    rw [stepCutoff_eq_one (by linarith), stepCutoff_eq_one (by linarith), sub_self]
  set w := adjoint b g
  have h1 : twistedSmul hψ hG g = g := Subtype.ext (Lp.ext (by
    filter_upwards [coeFn_lpSmul hψ g.1, hg] with x h1 h2
    refine h1.trans ?_
    by_cases hx : |τ x - t| ≤ l - 1
    · rw [hin _ hx, one_smul]
    · rw [h2 (not_le.1 hx), smul_zero]))
  have h2 : b (twistedSmul hψ hG w) = twistedSmul hψ hG (b w) := Subtype.ext (hb ψ hψ h0 w _ rfl)
  have h3 : ‖b (twistedSmul hψ hG w)‖ ≤ m * ‖twistedSmul hψ hG w‖ := hm _ (by
    filter_upwards [coeFn_lpSmul hψ w.1] with x h3 hx
    exact h3.trans (by rw [hout _ hx, zero_smul]))
  have h4 : ‖twistedSmul hψ hG w‖ ≤ ‖w‖ := Lp.norm_le_norm_of_ae_le (by
    filter_upwards [coeFn_lpSmul hψ w.1] with x hx
    refine (congrArg norm hx).trans_le ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hψ1 _))
  have h5 : ‖w‖ ^ 2 = ⟪g, b (twistedSmul hψ hG w)⟫ := by
    rw [← real_inner_self_eq_norm_sq, adjoint_inner_left, h2]
    exact (congrArg (fun u => ⟪u, b w⟫) h1.symm).trans (inner_lpSmul hψ g.1 (b w).1)
  have h6 : ‖w‖ ^ 2 ≤ m * ‖g‖ * ‖w‖ := by
    rw [h5]
    refine (real_inner_le_norm _ _).trans ?_
    rw [mul_comm m, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h4 hm0)) (norm_nonneg g)
  rcases (norm_nonneg w).eq_or_lt with h7 | h7
  · rw [← h7]
    positivity
  · exact le_of_mul_le_mul_right (by linarith [sq ‖w‖]) h7

end IsLayeredAbove

end FurtherProofs.PropertyP
