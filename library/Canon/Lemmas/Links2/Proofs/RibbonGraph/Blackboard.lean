import Canon.Lemmas.RibbonGraph.EvalLaws.Prolongation
import Canon.Lemmas.RibbonGraph.EvalLaws.Reframing
import Canon.Lemmas.RibbonGraph.StackIsotopy
import Canon.Published2.ColouredRibbonGraph.Blackboard

/-!
# Planar diagrams and the blackboard framing

The proofs call a ribbon diagram planar when its curves and squares lie in a plane of constant depth
and the framing vectors are the unit vector that points to the viewer.  A diagram can be brought
into this form, without a change of its figure, exactly when it lies in the plane and has the
blackboard framing.

## Main statements

* `Published2.Links.RibbonGraph.isPlanar_iff`: the planar diagrams.
* `Published2.Links.RibbonGraph.exists_isPlanar_iff`: diagrams with planar ones of the same figure.
-/

open CategoryTheory RibbonGraphB Set Published2.ColouredRibbonGraph
open scoped ContDiff Topology

universe v u

namespace Published2.Links.RibbonGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {x₀ : ℝ}

/-- A planar diagram has the blackboard framing. -/
theorem isBlackboardFramed_of_isPlanar {D : Diagram A B} (h : D.IsPlanar x₀) :
    IsBlackboardFramed (1, 0, 0) D.figure := by
  rintro _ ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
  refine ⟨b, hb, c / (a * outward (D.graph.dir r)), ?_⟩
  have h0 : a * outward (D.graph.dir r) ≠ 0 :=
    mul_ne_zero ha.ne' (by cases D.graph.dir r <;> simp [outward])
  show b • D.framing r s + c • deriv (D.strand r) s = _
  rw [h.framing r s hs, smul_smul, div_mul_cancel₀ _ h0]

/-- **A diagram is planar** at depth `x₀` exactly when all its points have this depth, its ribbons
have the blackboard framing, seen from large first coordinate, and the framing vectors, which the
official notion takes up to positive multiples and multiples of the tangent vector, are the unit
vector towards the viewer. -/
theorem isPlanar_iff (D : Diagram A B) :
    D.IsPlanar x₀ ↔ ((∀ p ∈ D.support, p.1 = x₀) ∧ IsBlackboardFramed (1, 0, 0) D.figure) ∧
      ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, D.framing r s = (1, 0, 0) := by
  refine ⟨fun h => ⟨⟨?_, isBlackboardFramed_of_isPlanar h⟩, h.framing⟩, fun h =>
    ⟨fun r s hs => h.1.1 _ (Or.inl (mem_iUnion.2 ⟨r, s, hs, rfl⟩)), h.2,
      fun c q hq => h.1.1 _ (Or.inr (mem_iUnion.2 ⟨c, q, hq, rfl⟩))⟩⟩
  rintro p (hp | hp)
  · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hp
    exact h.strand r s hs
  · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
    exact h.plaque c q hq

/-- **Planar diagrams are those with the blackboard framing in a plane, up to their figure.**  A
diagram has the figure of a planar one at depth `x₀` if and only if all its points have this depth,
its ribbons have the blackboard framing, seen from large first coordinate, and the framing vectors
of its boundary points are unit vectors towards the viewer. -/
theorem exists_isPlanar_iff (D : Diagram A B) :
    (∃ E : Diagram A B, E.figure = D.figure ∧ E.IsPlanar x₀) ↔ (∀ p ∈ D.support, p.1 = x₀) ∧
      IsBlackboardFramed (1, 0, 0) D.figure ∧ ∀ a ∈ A.pts ∪ B.pts, a.2.1 = (1, 0) := by
  constructor
  · rintro ⟨E, hE, h⟩
    refine ⟨fun p hp => ?_, hE ▸ isBlackboardFramed_of_isPlanar h, ?_⟩
    · rw [Diagram.mem_support_iff_figure, ← hE, ← Diagram.mem_support_iff_figure] at hp
      rcases hp with hp | hp
      · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hp
        exact h.strand r s hs
      · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
        exact h.plaque c q hq
    · have key : ∀ top : Bool, ∀ a ∈ (if top then B else A).pts, a.2.1 = (1, 0) := by
        intro top a ha
        obtain ⟨b, hb, hb'⟩ := E.boundary_covered top a ha
        obtain ⟨top', a', ha', -, -, h1, h2, -⟩ := E.free_end b hb
        rw [hb'] at h1
        simp only [Prod.mk.injEq] at h1
        obtain rfl : top = top' := by
          have := h1.2.2
          cases top <;> cases top' <;> simp [level] at this ⊢
        obtain rfl := (if top then B else A).position_injective a ha a' ha'
          (Prod.ext h1.1 h1.2.1)
        rw [h.framing b.1 _ (Diagram.level_mem b.2)] at h2
        simp only [Prod.mk.injEq] at h2
        exact Prod.ext h2.1.symm h2.2.1.symm
      rintro a (ha | ha)
      exacts [key false a ha, key true a ha]
  · rintro ⟨h1, h2, h3⟩
    have hframe : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∃ b > (0 : ℝ), ∃ c : ℝ,
        ((1, 0, 0) : ℝ × ℝ × ℝ) = b • D.framing r s + c • deriv (D.strand r) s := by
      intro r s hs
      obtain ⟨a, ha, b, hab⟩ := h2 _ ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩
      simp only [one_smul, zero_smul, add_zero, one_mul] at hab
      refine ⟨a⁻¹, inv_pos.2 ha, -(a⁻¹ * (b * outward (D.graph.dir r))), ?_⟩
      rw [hab, smul_add, smul_smul, inv_mul_cancel₀ ha.ne', one_smul, smul_smul, smul_smul,
        neg_smul, mul_assoc, add_neg_cancel_right]
    let Q : D.Reframing :=
      { framing := fun _ _ => (1, 0, 0)
        framing_contDiff := fun _ => contDiff_const
        framing_eq := hframe
        periodic := fun _ _ _ => rfl
        vertical := fun b hb top p v hv => by
          obtain ⟨top', a, ha, -, -, -, h4, -⟩ := D.free_end b hb
          have ha' : a.2.1 = (1, 0) := h3 a (by cases top'; exacts [Or.inl ha, Or.inr ha])
          have hv' := h4.symm.trans hv.2.1
          rw [ha'] at hv'
          refine ⟨hv.1, hv', ?_⟩
          filter_upwards [hv.2.2] with s hs using ⟨hs.1, hs.2.1, rfl⟩ }
    refine ⟨Q.diagram, Q.figure_diagram, fun r s hs => ?_, fun _ _ _ => rfl, fun c q hq => ?_⟩
    · exact h1 _ (Or.inl (mem_iUnion.2 ⟨r, s, hs, rfl⟩))
    · exact h1 _ (Or.inr (mem_iUnion.2 ⟨c, q, hq, rfl⟩))

end Published2.Links.RibbonGraph
