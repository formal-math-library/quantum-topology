/-
The half turn carries a cut of a knot along a set to a cut of the turned knot.
-/
import Canon.Lemmas.Knot.SumPrinciple.SplitsAlong

/-!
# Cuts of a knot under the half turn

The half turn `ρ` about the `z`-axis exchanges the two sides of the plane `x = 0`.  If a set `S`
cuts a knot `k` at the parameters `a` and `b` into the types `X` and `Y`
(`Knot.SplitsAlong`), then the turned set `ρ '' S` cuts the turned knot with parameters shifted
by `π` (`Knot.Link.swapSides`) at the parameters `a - π` and `b - π` into the same two types:
the framed chart and the two closures are turned, and a turned knot is isotopic to the knot.

## Main statements

* `Knot.SplitsAlong.swapSides`: the cut of the turned knot along the turned set.
-/

open scoped Manifold ContDiff Topology

namespace Knot

namespace SplitsAlong

variable {S : Set (EuclideanSpace ℝ (Fin 3))}
  {k X Y : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {a b : ℝ}

/-- **Cuts under the half turn.**  If a set cuts a knot at `a` and `b` into the types `X` and
`Y`, then the image of the set under the half turn about the `z`-axis cuts the turned knot with
parameter shifted by `π` at `a - π` and `b - π` into the same types `X` and `Y`. -/
theorem swapSides (h : SplitsAlong S k a b X Y) :
    SplitsAlong (rotZ Real.pi '' S) k.swapSides (a - Real.pi) (b - Real.pi) X Y := by
  obtain ⟨φ, j', κ₁, κ₂, τ, hφ, hj', hτ, h₁, h₂, hκ₁, hκ₂⟩ := h
  obtain ⟨hτc, hτi, hτd, hτS, ⟨η, hη, hjτ⟩, hjS⟩ := hτ
  have hmem : ∀ p, rotZ Real.pi p ∈ rotZ Real.pi '' S ↔ p ∈ S := fun p =>
    (rotZ_injective Real.pi).mem_set_image
  refine ⟨fun t => φ t - Real.pi, j'.rotZ Real.pi, κ₁.rotZ Real.pi, κ₂.rotZ Real.pi,
    fun x => rotZ Real.pi (τ x),
    ⟨hφ.contDiff.sub contDiff_const, fun t => ?_, fun t => ?_, ?_, ?_⟩, fun t => ?_,
    ⟨(rotZ Real.pi).contDiff.comp hτc, fun x y hxy => hτi (rotZ_injective Real.pi hxy),
      fun x => ?_, fun x => ?_, ⟨η, hη, fun t ht => ?_⟩, fun t ht => ?_⟩, fun t => ?_, fun t => ?_,
    (κ₁.isotopic_rotZ Real.pi).symm.trans hκ₁, (κ₂.isotopic_rotZ Real.pi).symm.trans hκ₂⟩
  · have : deriv (fun t => φ t - Real.pi) t = deriv φ t := deriv_sub_const _
    rw [this]
    exact hφ.deriv_pos t
  · rw [hφ.add_two_pi]
    ring
  · rw [hφ.apply_left]
  · rw [hφ.apply_right]
  · rw [Link.rotZ_apply, Link.swapSides_apply, hj', sub_add_cancel]
  · have hcomp : fderiv ℝ (fun x => rotZ Real.pi (τ x)) x =
        (rotZ Real.pi).comp (fderiv ℝ τ x) :=
      ((rotZ Real.pi).hasFDerivAt.comp x (hτc.differentiable (by simp) x).hasFDerivAt).fderiv
    rw [hcomp]
    have hdet : ((rotZ Real.pi).comp (fderiv ℝ τ x)).det =
        (rotZ Real.pi).det * (fderiv ℝ τ x).det := LinearMap.det_comp _ _
    rw [hdet, det_rotZ_pi, one_mul]
    exact hτd x
  · rw [hmem, hτS]
  · rw [Link.rotZ_apply, hjτ t ht]
  · rw [Link.rotZ_apply, hmem] at ht
    exact hjS t ht
  · rw [Link.rotZ_apply, Link.rotZ_apply, h₁]
    split_ifs <;> rfl
  · rw [Link.rotZ_apply, Link.rotZ_apply, h₂]
    split_ifs <;> rfl

end SplitsAlong

end Knot
