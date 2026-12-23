/-
Degrees along the closed curves of a family.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Degree

/-!
# Degrees along a family of closed curves

A map to the circle has the same degree along all curves of a continuous family of closed curves.

## Main result

* `FurtherProofs.PropertyP.HasDegree.of_homotopy`
-/

open Function Complex

namespace FurtherProofs.PropertyP

/-- A map has the same degree along the closed curves of a family. -/
theorem HasDegree.of_homotopy {X : Type*} {f : X → ℂ} {C : ℝ → ℝ → X}
    (hf : Continuous fun p : ℝ × ℝ => f (C p.1 p.2)) (h1 : ∀ u t, ‖f (C u t)‖ = 1)
    (hC : ∀ u, Periodic (C u) 1) {n : ℤ} {u : ℝ} (h : HasDegree f (C u) n) (v : ℝ) :
    HasDegree f (C v) n := by
  let F : C(ℝ × ℝ, Circle) :=
    ⟨fun p => ⟨f (C p.1 p.2), mem_sphere_zero_iff_norm.2 (h1 _ _)⟩, hf.subtype_mk _⟩
  obtain ⟨a, ha⟩ := Circle.exp_surjective (F 0)
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts F 0 a ha
  have hLf : ∀ u t, f (C u t) = exp (2 * Real.pi * ((2 * Real.pi)⁻¹ * L (u, t) : ℝ) * I) :=
    fun u t => by
    have h : ((Circle.exp (L (u, t)) : Circle) : ℂ) = f (C u t) :=
      congrArg ((↑) : Circle → ℂ) (congrFun hL (u, t))
    rw [← h, Circle.coe_exp]
    push_cast
    field_simp
  have hLc : Continuous fun p => (2 * Real.pi)⁻¹ * L p := by fun_prop
  obtain ⟨k, hk⟩ := exists_int_eq_add
    (α := fun p : ℝ × ℝ => (2 * Real.pi)⁻¹ * L (p.1, p.2 + 1)) (by fun_prop) hLc
    fun p => by rw [← hLf, ← hLf, hC]
  have hd : ∀ u, HasDegree f (C u) k := fun u =>
    ⟨fun t => (2 * Real.pi)⁻¹ * L (u, t), by fun_prop, fun t => hk (u, t), fun t => hLf u t⟩
  exact h.unique (hd u) ▸ hd v

end FurtherProofs.PropertyP
