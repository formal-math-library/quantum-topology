/-
Planar ribbon graphs have the blackboard framing.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.Prolongation
import Canon.Published2.ColouredRibbonGraph.Blackboard

/-!
# Planar ribbon graphs

A ribbon graph in the cube is planar when it lies in a plane `x = x₀` with the framing vectors
`(1, 0, 0)`.  This is the blackboard framing for the viewer in the direction `(1, 0, 0)`, given by
unit normal vectors of the plane.

## Main results

* `Published2.Links.RibbonGraph.isPlanar_iff`
-/

open Set RibbonGraphB CategoryTheory MonoidalCategory

namespace Published2.Links.RibbonGraph

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C] {A B : Boundary C}

/-- **Planar ribbon graphs.**  A ribbon graph is planar exactly when its points lie in the plane
`x = x₀`, its framing vectors are unit normal vectors of the plane, and it has the blackboard
framing for the viewer in the direction `(1, 0, 0)`. -/
theorem isPlanar_iff {D : Diagram A B} {x₀ : ℝ} : D.IsPlanar x₀ ↔ (∀ p ∈ D.support, p.1 = x₀) ∧
    (∀ r, ∀ s ∈ Icc (0 : ℝ) 1, D.framing r s = (1, 0, 0) ∨ D.framing r s = (-1, 0, 0)) ∧
      ColouredRibbonGraph.IsBlackboardFramed (1, 0, 0) D.figure := by
  constructor
  · intro h
    refine ⟨?_, fun r s hs => .inl (h.framing r s hs), ?_⟩
    · rintro p (hp | hp)
      · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hp
        exact h.strand r s hs
      · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
        exact h.plaque c q hq
    · rintro _ ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      have ho : a * outward (D.graph.dir r) ≠ 0 := mul_ne_zero ha.ne' (outward_ne_zero _)
      refine ⟨b, hb, c / (a * outward (D.graph.dir r)), ?_⟩
      show b • D.framing r s + c • deriv (D.strand r) s = _
      rw [h.framing r s hs, smul_smul, div_mul_cancel₀ _ ho]
  · rintro ⟨h₁, h₂, h₃⟩
    have hs₁ : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).1 = x₀ := fun r s hs =>
      h₁ _ (.inl (mem_iUnion.2 ⟨r, mem_image_of_mem _ hs⟩))
    refine ⟨hs₁, fun r s hs => (h₂ r s hs).resolve_right fun e => ?_, fun c q hq =>
      h₁ _ (.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq⟩))⟩
    have hd : (deriv (D.strand r) s).1 = 0 := by
      have hdiff : DifferentiableAt ℝ (D.strand r) s :=
        ((D.strand_contDiff r).differentiable (by simp)).differentiableAt
      have h4 : HasDerivAt (fun s => (D.strand r s).1) (deriv (D.strand r) s).1 s :=
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s hdiff.hasDerivAt
      rw [← h4.deriv, deriv_eq_of_eqOn_Icc (g₂ := fun _ => x₀) zero_lt_one h4.differentiableAt
        (differentiableAt_const _) (hs₁ r) hs, deriv_const]
    obtain ⟨a, ha, b, h5⟩ := h₃ (D.strand r s, (1 * outward (D.graph.dir r)) • deriv (D.strand r) s,
      (1 : ℝ) • D.framing r s + (0 : ℝ) • deriv (D.strand r) s, D.colouring.ribbon r)
      ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩
    have h6 := congrArg Prod.fst h5
    simp [e, hd] at h6
    linarith

end Published2.Links.RibbonGraph
