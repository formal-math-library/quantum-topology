/-
The sweep of a path about a point and the official change of a logarithm.
-/
import Canon.Lemmas.Links2.Winding.Basic
import Canon.Other.Proofs.Lemmas.Topology.Plane.TriangleWinding

/-!
# The sweep of a path and its winding number

`Canon.IsSweep p w δ` says that a continuous logarithm of `p - w` changes by `δ` along the path `p`
on the interval `[0, 1]`. This is the official `Published2.Winding.logChange` of the path `p - w`,
and the official winding number of `p` about `w` is the imaginary part of `δ` divided by `2π`.

## Main statements

* `Published2.Links.Winding.isSweep_iff_logChange`: the sweep is the change of the logarithm.
* `Published2.Links.Winding.windingNumber_eq_of_isSweep`: the winding number of a path with a given
  sweep.
-/

open Set
open scoped unitInterval Real

namespace Published2.Links.Winding

open Published2.Winding

/-- **The sweep is the change of the logarithm**, for all functions `p` on the line, points `w` and
numbers `δ`: on the interval `[0, 1]` the function `p` is continuous and misses `w`, and `δ` is the
official change of the logarithm along `p - w`. -/
theorem isSweep_iff_logChange {p : ℝ → ℂ} {w δ : ℂ} :
    Canon.IsSweep p w δ ↔
      ∃ γ : C(I, {z : ℂ // z ≠ 0}), (∀ t : I, (γ t : ℂ) = p t - w) ∧ logChange γ = δ := by
  constructor
  · rintro ⟨θ, hθ, h, rfl⟩
    have hc : Continuous fun t : I => θ t := continuousOn_iff_continuous_domRestrict.1 hθ
    exact ⟨⟨fun t => ⟨Complex.exp (θ t), Complex.exp_ne_zero _⟩, hc.cexp.subtype_mk _⟩,
      fun t => h t t.2, logChange_eq_sub hc fun _ => rfl⟩
  · rintro ⟨γ, hγ, rfl⟩
    obtain ⟨l, hl⟩ := exists_log γ
    refine ⟨IccExtend zero_le_one l, l.continuous.Icc_extend'.continuousOn, fun s hs => ?_, ?_⟩
    · rw [IccExtend_of_mem _ _ hs, hl, hγ]
    · rw [logChange_eq_sub l.continuous hl, IccExtend_right, IccExtend_left]
      rfl

/-- The official winding number about `w` of a path in the plane is the imaginary part of its sweep
about `w`, divided by `2π`. -/
theorem windingNumber_eq_of_isSweep {p : ℝ → ℂ} {w δ : ℂ} (h : Canon.IsSweep p w δ)
    {γ : C(I, {z : ℂ // z ≠ w})} (hγ : ∀ t : I, (γ t : ℂ) = p t) :
    windingNumber w γ = δ.im / (2 * π) := by
  obtain ⟨θ, hθ, h, rfl⟩ := h
  exact windingNumber_eq_of_exp (l := fun t : I => θ t)
    (continuousOn_iff_continuous_domRestrict.1 hθ) fun t => (h t t.2).trans (by rw [hγ])

end Published2.Links.Winding
