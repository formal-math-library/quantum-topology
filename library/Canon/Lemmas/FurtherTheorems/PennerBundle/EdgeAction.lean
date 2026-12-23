/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.PennerBundle.OrbitMap
import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# The action of positive functions of the vertices on positive functions of the edges

Let triangles have their corners at vertices and their sides on edges.  A positive function of the
vertices multiplies a positive function of the edges by the product of its values at the two ends
of each edge.  A corner with the sides `a`, `b` and the opposite side `c` recovers the value at its
vertex from `√(a b / c)`, so the action is free and its orbit map is a principal bundle.

## Main results

* `FurtherTheorems.PennerBundle.isPrincipalBundle_edgeAction`
-/

open Topology

namespace FurtherTheorems.PennerBundle

/-- Positive real numbers form a topological group. -/
theorem isTopologicalGroup_pos : IsTopologicalGroup {r : ℝ // 0 < r} where
  continuous_mul := Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)) _
  continuous_inv := Continuous.subtype_mk
    (continuous_subtype_val.inv₀ fun r : {r : ℝ // 0 < r} => r.2.ne') _

variable {F E V : Type*} {side : F → Fin 3 → E} {pt : F → Fin 3 → V}

/-- **The principal bundle of edge coordinates.** -/
theorem isPrincipalBundle_edgeAction [MulAction (V → {r : ℝ // 0 < r}) (E → {r : ℝ // 0 < r})]
    (hside : ∀ e, ∃ f k, side f k = e) (hpt : ∀ q, ∃ f k, pt f k = q)
    (hact : ∀ (c : V → {r : ℝ // 0 < r}) (y : E → {r : ℝ // 0 < r}) (f : F) (k : Fin 3),
      (c • y) (side f k) = c (pt f k) * c (pt f (k + 1)) * y (side f k)) :
    IsPrincipalBundle (V → {r : ℝ // 0 < r})
      (Quotient.mk (MulAction.orbitRel (V → {r : ℝ // 0 < r}) (E → {r : ℝ // 0 < r}))) := by
  have := isTopologicalGroup_pos
  choose f k hfk using hpt
  choose f' k' hfk' using hside
  have hcont : ContinuousSMul (V → {r : ℝ // 0 < r}) (E → {r : ℝ // 0 < r}) := by
    refine ⟨continuous_pi fun e => ?_⟩
    have : (fun x : (V → {r : ℝ // 0 < r}) × (E → {r : ℝ // 0 < r}) => (x.1 • x.2) e) =
        fun x => x.1 (pt (f' e) (k' e)) * x.1 (pt (f' e) (k' e + 1)) * x.2 e := by
      funext x
      conv_lhs => rw [← hfk' e, hact, hfk']
    rw [this]
    fun_prop
  let s : (E → {r : ℝ // 0 < r}) → V → {r : ℝ // 0 < r} := fun y q =>
    ⟨√(y (side (f q) (k q)) * y (side (f q) (k q + 2)) / y (side (f q) (k q + 1))),
      Real.sqrt_pos.2 (div_pos (mul_pos (y _).2 (y _).2) (y _).2)⟩
  refine isPrincipalBundle_orbitMap (s := s) (continuous_pi fun q => Continuous.subtype_mk ?_ _)
    fun c y => funext fun q => Subtype.ext ?_
  · refine Real.continuous_sqrt.comp (Continuous.div ?_ ?_ fun y => (y _).2.ne') <;> fun_prop
  · have h3 : k q + 2 + 1 = k q := by
      generalize k q = i
      fin_cases i <;> rfl
    have h2 : k q + 1 + 1 = k q + 2 := by
      generalize k q = i
      fin_cases i <;> rfl
    simp only [s, hact, h3, h2, hfk, Positive.val_mul, Pi.mul_apply]
    rw [← Real.sqrt_sq (c q).2.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (c q).2.le]
    have h0 := (c q).2.ne'
    have h1 := (c (pt (f q) (k q + 1))).2.ne'
    have h2' := (c (pt (f q) (k q + 2))).2.ne'
    have hy := (y (side (f q) (k q + 1))).2.ne'
    congr 1
    field_simp

end FurtherTheorems.PennerBundle
