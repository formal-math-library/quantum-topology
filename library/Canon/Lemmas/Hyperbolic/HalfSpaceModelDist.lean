/-
The infinitesimal form of the hyperbolic distance of a half-space of a real inner product space.
-/
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# The hyperbolic distance of a half-space is infinitesimally the norm divided by the height

Let `E` be a real inner product space and `e` a vector of `E`. On the half-space of the points
`x` with `⟨x, e⟩ > 0`, with height function `x ↦ ⟨x, e⟩`, the hyperbolic distance is given by the
closed formula `2 arsinh (|x - y| / (2 √(⟨x, e⟩ ⟨y, e⟩)))`. This file shows that infinitesimally
this distance is the norm of `E` divided by the height.

For `E = ℂ × ℝ` the statement is in `Canon.Lemmas.Hyperbolic.HalfSpaceAux`; the proof here
follows the same route in any dimension.

## Main results

* `Hyperbolic.HalfSpaceModelAux.tendsto_rawDist_div`: the quotient of the distance from `x` to
  `y` by `|x - y|` tends to the inverse of the height of `x`, as `y` tends to `x`.
* `Hyperbolic.HalfSpaceModelAux.tendsto_rawDist_sq_div`: the square of the distance is asymptotic
  to `|y - x|² / ⟨x, e⟩²`.
-/

open Filter Topology

noncomputable section

namespace Hyperbolic.HalfSpaceModelAux

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The closed formula for the hyperbolic distance of the half-space `⟨x, e⟩ > 0`, for vectors
of `E`. -/
def rawDist (e x y : E) : ℝ :=
  2 * Real.arsinh (‖x - y‖ / (2 * √(inner ℝ x e * inner ℝ y e)))

/-- The quotient `arsinh a / a` tends to one as `a` tends to zero. -/
theorem tendsto_arsinh_div : Tendsto (fun a : ℝ => Real.arsinh a / a) (𝓝[≠] 0) (𝓝 1) := by
  have h := (Real.hasDerivAt_arsinh 0).tendsto_slope
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_one,
    inv_one] at h
  refine h.congr fun a => ?_
  simp [slope, div_eq_inv_mul]

/-- The hyperbolic distance is infinitesimally the norm divided by the height: the quotient of
the hyperbolic distance from `x` to `y` by the norm of the difference tends to the inverse of the
height of `x`, as `y` tends to `x`. -/
theorem tendsto_rawDist_div (e : E) {x : E} (hx : 0 < inner ℝ x e) :
    Tendsto (fun y : E => rawDist e x y / ‖x - y‖) (𝓝[≠] x) (𝓝 (1 / inner ℝ x e)) := by
  set N : E → ℝ := fun y => ‖x - y‖ with hN
  set S : E → ℝ := fun y => √(inner ℝ x e * inner ℝ y e) with hS
  have hNc : Continuous N := (continuous_const.sub continuous_id).norm
  have hSc : Continuous S :=
    Real.continuous_sqrt.comp (continuous_const.mul (continuous_id.inner continuous_const))
  have hNx : N x = 0 := by simp [hN]
  have hSx : S x = inner ℝ x e := by
    simp only [hS]
    rw [← sq, Real.sqrt_sq hx.le]
  have hSpos : ∀ᶠ y in 𝓝[≠] x, 0 < S y :=
    (hSc.continuousAt.eventually (lt_mem_nhds (hSx ▸ hx))).filter_mono nhdsWithin_le_nhds
  have hN0 : ∀ y, y ≠ x → N y ≠ 0 := by
    intro y hy h0
    exact hy (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm
  have ha : Tendsto (fun y => N y / (2 * S y)) (𝓝[≠] x) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun y => N y / (2 * S y)) (𝓝 x) (𝓝 (N x / (2 * S x))) :=
        ((hNc.continuousAt (x := x)).div
          ((continuousAt_const (y := (2 : ℝ))).mul (hSc.continuousAt (x := x)))
          (by change (2 : ℝ) * S x ≠ 0; rw [hSx]; positivity)).tendsto
      rw [hNx, zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, hSpos] with y hy hSy
      exact div_ne_zero (hN0 y hy) (by positivity)
  have h1 := tendsto_arsinh_div.comp ha
  have h2 : Tendsto (fun y => 1 / S y) (𝓝[≠] x) (𝓝 (1 / inner ℝ x e)) := by
    have : Tendsto (fun y => 1 / S y) (𝓝 x) (𝓝 (1 / S x)) :=
      (continuousAt_const.div hSc.continuousAt (by rw [hSx]; exact hx.ne')).tendsto
    rw [hSx] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h3 := h1.mul h2
  rw [one_mul] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hSpos] with y hy hSy
  have hNy := hN0 y hy
  simp only [Function.comp_apply, rawDist]
  change Real.arsinh (N y / (2 * S y)) / (N y / (2 * S y)) * (1 / S y) =
    2 * Real.arsinh (N y / (2 * S y)) / N y
  field_simp

/-- The square of the hyperbolic distance from `x` is asymptotic to the square of the norm of the
difference divided by the square of the height of `x`: the quotient of the two tends to one as a
point tends to `x`. -/
theorem tendsto_rawDist_sq_div (e : E) {x : E} (hx : 0 < inner ℝ x e) :
    Tendsto (fun y : E => rawDist e x y ^ 2 / (‖y - x‖ ^ 2 / inner ℝ x e ^ 2))
      (𝓝[≠] x) (𝓝 1) := by
  have h := ((tendsto_rawDist_div e hx).pow 2).mul_const (inner ℝ x e ^ 2)
  have h1 : (1 / inner ℝ x e) ^ 2 * inner ℝ x e ^ 2 = 1 := by field_simp
  rw [h1] at h
  refine h.congr fun y => ?_
  rw [norm_sub_rev y x]
  field_simp

/-- A continuous injective map sends the punctured neighbourhoods of a point into the punctured
neighbourhoods of its image. -/
theorem tendsto_punctured_of_injective {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f : α → β} (hf : Continuous f) (hi : Function.Injective f) (a : α) :
    Tendsto f (𝓝[≠] a) (𝓝[≠] (f a)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((hf.tendsto a).mono_left nhdsWithin_le_nhds)
    (by filter_upwards [self_mem_nhdsWithin] with b hb using fun h => hb (hi h))

end Hyperbolic.HalfSpaceModelAux

end
