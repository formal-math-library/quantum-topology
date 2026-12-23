/-
Smooth curves of the plane as local zero sets, and the inversion in a unit circle.
-/
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Basic

/-!
# Smooth plane curves as local zero sets

## Main definitions

* `PlaneCurve.IsCurveAt X p`: near the point `p` the subset `X` of the plane is the zero set of
  a smooth real function whose differential at `p` is not zero.
* `PlaneCurve.inversion z₀`: the inversion of the plane in the unit circle centred at `z₀`.
-/

open scoped ContDiff
open Set

namespace PlaneCurve

/-- Near `p` the set `X` is a smooth regular curve of the plane: on some open set that contains
`p` it is the zero set of a smooth real function whose differential at `p` is not zero. -/
def IsCurveAt (X : Set ℂ) (p : ℂ) : Prop :=
  ∃ (U : Set ℂ) (f : ℂ → ℝ), IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ f U ∧ fderiv ℝ f p ≠ 0 ∧
    X ∩ U = {z | f z = 0} ∩ U

/-- A set that agrees near `p` with a smooth regular curve at `p` is one. -/
theorem IsCurveAt.of_inter_eq {X Y V : Set ℂ} {p : ℂ} (h : IsCurveAt X p) (hV : IsOpen V)
    (hp : p ∈ V) (hXY : X ∩ V = Y ∩ V) : IsCurveAt Y p := by
  obtain ⟨U, f, hU, hpU, hf, hdf, hX⟩ := h
  refine ⟨U ∩ V, f, hU.inter hV, ⟨hpU, hp⟩, hf.mono inter_subset_left, hdf, ?_⟩
  ext z
  have h1 := Set.ext_iff.1 hX z
  have h2 := Set.ext_iff.1 hXY z
  simp only [mem_inter_iff, mem_ofPred_eq] at h1 h2 ⊢
  tauto

/-- The inversion of the plane in the unit circle centred at `z₀`: the point `z ≠ z₀` goes to the
point of the ray from `z₀` through `z` at the inverse distance from `z₀`. -/
noncomputable def inversion (z₀ z : ℂ) : ℂ := z₀ + 1 / (starRingEnd ℂ) (z - z₀)

/-- The inversion in a unit circle is an involution off its centre. -/
theorem inversion_inversion {z₀ z : ℂ} (hz : z ≠ z₀) : inversion z₀ (inversion z₀ z) = z := by
  have h1 : (starRingEnd ℂ) (z - z₀) ≠ 0 := by
    rw [Ne, map_eq_zero]
    exact sub_ne_zero.2 hz
  have h2 : z - z₀ ≠ 0 := sub_ne_zero.2 hz
  rw [inversion, inversion, add_sub_cancel_left, map_div₀, map_one, Complex.conj_conj,
    one_div_one_div]
  exact add_sub_cancel _ _

/-- The inversion in a unit circle does not take the value of its centre off the centre. -/
theorem inversion_ne {z₀ z : ℂ} (hz : z ≠ z₀) : inversion z₀ z ≠ z₀ := by
  have h1 : (starRingEnd ℂ) (z - z₀) ≠ 0 := by
    rw [Ne, map_eq_zero]
    exact sub_ne_zero.2 hz
  intro h
  rw [inversion, add_eq_left] at h
  exact one_div_ne_zero h1 h

end PlaneCurve
