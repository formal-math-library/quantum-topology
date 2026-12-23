/-
Hilbert spaces of functions on a product with the line, as spaces of paths.
-/
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Functions on a product with the line as paths

A square integrable function on the product of the line with a manifold is a square integrable path
of functions on the manifold.  This is an isometry of Hilbert spaces, which is determined by its
values on a space of smooth functions.

## Main definitions

* `FurtherProofs.PropertyP.IsPathModel e U`: the elements of a space are vectors by `e` and paths
  by `U`.
* `FurtherProofs.PropertyP.IsPathModel.isometry`: the isometry.

## Main results

* `FurtherProofs.PropertyP.IsPathModel.coeFn_isometry`: the path of a vector is determined by
  inner products.
-/

open scoped Topology RealInnerProductSpace ENNReal ContDiff
open Set MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- A linear map has dense range if no vector is orthogonal to it. -/
theorem denseRange_of_forall_inner {X 𝓗 : Type*} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] {T : X →ₗ[ℝ] 𝓗}
    (h : ∀ g, (∀ x, ⟪T x, g⟫ = 0) → g = 0) : DenseRange T :=
  Submodule.dense_iff_topologicalClosure_eq_top.2 (Submodule.topologicalClosure_eq_top_iff.2
    ((Submodule.eq_bot_iff T.rangeᗮ).2 fun g hg => h g fun x => hg _ ⟨x, rfl⟩))

/-- Inner products of square integrable functions in terms of representatives. -/
theorem inner_eq_integral_of_ae_eq {α 𝓗 : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] {f g : Lp 𝓗 2 μ} {u v : α → 𝓗} (hf : f =ᵐ[μ] u)
    (hg : g =ᵐ[μ] v) : ⟪f, g⟫ = ∫ t, ⟪u t, v t⟫ ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf, hg] with t h1 h2
  rw [h1, h2]

variable {X 𝓕 𝓗 : Type*} [AddCommGroup X] [Module ℝ X]
  [NormedAddCommGroup 𝓕] [InnerProductSpace ℝ 𝓕] [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]

/-- The elements of `X` are vectors of `𝓕` by `e` and paths in `𝓗` by `U`, with the same inner
products.  The vectors are dense, and there are enough products of functions of the time with
constant vectors among the paths. -/
structure IsPathModel (e : X →ₗ[ℝ] 𝓕) (U : X →ₗ[ℝ] ℝ → 𝓗) : Prop where
  denseRange : DenseRange e
  memLp (x : X) : MemLp (U x) 2 volume
  inner_eq (x y : X) : ⟪e x, e y⟫ = ∫ t, ⟪U x t, U y t⟫
  dense : Dense {a : 𝓗 | ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∃ x, ∀ t, U x t = φ t • a}

namespace IsPathModel

variable {e : X →ₗ[ℝ] 𝓕} {U : X →ₗ[ℝ] ℝ → 𝓗} (h : IsPathModel e U)
include h

/-- The paths as square integrable functions. -/
def toLp : X →ₗ[ℝ] Lp 𝓗 2 (volume : Measure ℝ) where
  toFun x := (h.memLp x).toLp
  map_add' x y := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (.of_forall fun t => by rw [map_add])
  map_smul' c x := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (.of_forall fun t => by rw [map_smul])

theorem coeFn_toLp (x : X) : h.toLp x =ᵐ[volume] U x := (h.memLp x).coeFn_toLp

variable [CompleteSpace 𝓗]

theorem denseRange_toLp : DenseRange h.toLp := by
  refine denseRange_of_forall_inner fun g hg => (Lp.eq_zero_iff_ae_eq_zero).2
    (ae_eq_zero_of_integral_contDiff_smul_eq_zero ((Lp.memLp g).locallyIntegrable one_le_two)
      fun φ hφ hφc => h.dense.eq_zero_of_inner_right ℝ fun a ha => ?_)
  obtain ⟨x, hx⟩ := ha φ hφ hφc
  rw [← hg x, inner_eq_integral_of_ae_eq (h.coeFn_toLp x) (ae_eq_refl g), ← integral_inner]
  · simp only [hx, real_inner_smul_left, real_inner_smul_right]
  · exact ((Lp.memLp g).locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport
      hφ.continuous hφc

variable [CompleteSpace 𝓕]

/-- **The isometry** of the vectors with the paths. -/
def isometry : 𝓕 ≃ₗᵢ[ℝ] Lp 𝓗 2 (volume : Measure ℝ) :=
  (LinearEquiv.refl ℝ X).extendOfIsometry e h.toLp h.denseRange h.denseRange_toLp fun x => by
    rw [LinearEquiv.refl_apply, @norm_eq_sqrt_real_inner _ _ _ (e x),
      @norm_eq_sqrt_real_inner _ _ _ (h.toLp x), h.inner_eq,
      inner_eq_integral_of_ae_eq (h.coeFn_toLp x) (h.coeFn_toLp x)]

theorem isometry_apply (x : X) : h.isometry (e x) = h.toLp x :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ x

/-- The path of a vector is determined by its inner products. -/
theorem coeFn_isometry {a : 𝓕} {u : ℝ → 𝓗} (hu : MemLp u 2 volume)
    (ha : ∀ x, ⟪e x, a⟫ = ∫ t, ⟪U x t, u t⟫) : h.isometry a =ᵐ[volume] u := by
  have h1 : h.isometry a = hu.toLp := by
    refine h.denseRange_toLp.eq_of_inner_right ℝ fun x => ?_
    rw [← h.isometry_apply, LinearIsometryEquiv.inner_map_map, ha, h.isometry_apply,
      inner_eq_integral_of_ae_eq (h.coeFn_toLp x) hu.coeFn_toLp]
  rw [h1]
  exact hu.coeFn_toLp

end IsPathModel

end FurtherProofs.PropertyP
