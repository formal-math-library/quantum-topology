/-
The space of pairs of a section and a one-form of the adjoint bundle.
-/
import Canon.InstantonFloer.Webs.BifoldConnection

/-!
# Pairs of forms of a bifold bundle

## Main results

* `GaugeAnalysis.pairForms`: the pairs of a section and a 1-form of the adjoint bundle of `P`.
* `GaugeAnalysis.transition_eq_star`: the change of frames the other way is the adjoint.
-/

open Filter Set InstantonWeb Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S}

/-- The pairs of a section and a 1-form of the adjoint bundle of `P`. -/
def pairForms (P : BifoldBundle A) : Submodule ℝ (FrameZeroForm A × FrameOneForm A) where
  carrier := {u | P.IsZeroForm u.1 ∧ P.IsOneForm u.2}
  zero_mem' := by
    refine ⟨⟨fun i => contDiffOn_const, fun i x _ => rfl, fun i x => ?_, fun i j U ψ _ r _ _ => ?_⟩,
      fun i μ => contDiffOn_const, fun i x _ => rfl, fun i x μ => ?_, fun i j U ψ _ r _ _ μ => ?_⟩
    all_goals simp
  add_mem' := by
    rintro u v ⟨⟨a1, a2, a3, a4⟩, b1, b2, b3, b4⟩ ⟨⟨c1, c2, c3, c4⟩, d1, d2, d3, d4⟩
    refine ⟨⟨fun i => (a1 i).add (c1 i), fun i x hx => ?_, fun i x => ?_,
      fun i j U ψ hl r hr hf => ?_⟩, fun i μ => (b1 i μ).add (d1 i μ), fun i x hx => ?_,
      fun i x μ => ?_, fun i j U ψ hl r hr hf μ => ?_⟩
    · simp [a2 i x hx, c2 i x hx]
    · simp [star_add, a3 i x, c3 i x, add_comm]
    · simp [add_mul, mul_add, a4 i j U ψ hl r hr hf, c4 i j U ψ hl r hr hf]
    · simp [b2 i x hx, d2 i x hx]
    · simp [star_add, b3 i x μ, d3 i x μ, add_comm]
    · simp [smul_add, Finset.sum_add_distrib, add_mul, mul_add, b4 i j U ψ hl r hr hf μ,
        d4 i j U ψ hl r hr hf μ]
  smul_mem' := by
    rintro c u ⟨⟨a1, a2, a3, a4⟩, b1, b2, b3, b4⟩
    refine ⟨⟨fun i => (a1 i).const_smul c, fun i x hx => ?_, fun i x => ?_,
      fun i j U ψ hl r hr hf => ?_⟩, fun i μ => (b1 i μ).const_smul c, fun i x hx => ?_,
      fun i x μ => ?_, fun i j U ψ hl r hr hf μ => ?_⟩
    · simp [a2 i x hx]
    · simp [a3 i x]
    · simp [a4 i j U ψ hl r hr hf]
    · simp [b2 i x hx]
    · simp [b3 i x μ]
    · simp only [Prod.smul_snd, Pi.smul_apply, smul_comm (jacobian ψ r _ μ) c, ← Finset.smul_sum,
        smul_mul_assoc, mul_smul_comm, b4 i j U ψ hl r hr hf μ]

/-- The change of frames the other way is the adjoint. -/
theorem transition_eq_star (P : BifoldBundle A) {i j : A.Index} {x y : Coord n}
    (hx : A.IsRegularPoint i x) (hy : A.IsRegularPoint j y) (h : A.chart i x = A.chart j y) :
    P.transition j i y x = star (P.transition i j x y) := by
  have e : P.transition j i y x * P.transition i j x y = 1 := by
    rw [P.transition_comp i j i x y x hx hy hx h h.symm, P.transition_self i x hx]
  have hT := (P.isRotation i j x y hx hy h).1
  have e' : P.transition i j x y * P.transition j i y x = 1 := by
    rw [P.transition_comp j i j y x y hy hx hy h.symm h, P.transition_self j y hy]
  calc P.transition j i y x
      = star (P.transition i j x y) * P.transition i j x y * P.transition j i y x := by
        rw [hT, one_mul]
    _ = star (P.transition i j x y) := by rw [mul_assoc, e', mul_one]

end GaugeAnalysis

end
