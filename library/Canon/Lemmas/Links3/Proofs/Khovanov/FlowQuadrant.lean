import Canon.Lemmas.StatementNotions.KhovanovFlow.Gluing.Tubes
import Canon.Published3.Khovanov.FlowQuadrant
import Mathlib.Analysis.Convex.Topology

/-!
# The quadrants between two levels

The official notion is the closed quadrant `Published3.flowQuadrant d m n`, in which the morphisms
of a flow category are embedded.  The proofs use the vector space `betweenSpace d m n` that it spans
and the quadrant `quadrant d m n` of the points with positive coordinates, its interior.
-/

namespace Published3.Links.FlowQuadrant

open Set StatementNotions StatementNotions.KhovanovFlow

variable {N : ℕ} {d : Fin N → ℕ} (m n : ℕ)

/-- The official quadrant is the part of the vector space between two levels in which the
coordinates `rᵢ` are not negative. -/
theorem mem_flowQuadrant_iff {v : FlowSpace d} :
    v ∈ flowQuadrant d m n ↔ v ∈ betweenSpace d m n ∧ ∀ i : Fin N, 0 ≤ v (.inl i) :=
  Iff.rfl

/-- **The vector space between two levels** is the linear span of the official quadrant. -/
theorem span_flowQuadrant : Submodule.span ℝ (flowQuadrant d m n) = betweenSpace d m n := by
  refine le_antisymm (Submodule.span_le.2 fun v hv => hv.1) fun v hv => ?_
  let w : FlowSpace d := WithLp.toLp 2 (Sum.elim (fun i => |v (.inl i)|) fun _ => 0)
  have hw : w ∈ flowQuadrant d m n :=
    ⟨⟨fun i hi => abs_eq_zero.2 (hv.1 i hi), fun _ _ => rfl⟩, fun i => abs_nonneg _⟩
  have hvw : v + w ∈ flowQuadrant d m n :=
    ⟨hv.add hw.1, fun i => neg_le_iff_add_nonneg'.1 (neg_le_abs _)⟩
  rw [← add_sub_cancel_right v w]
  exact Submodule.sub_mem _ (Submodule.subset_span hvw) (Submodule.subset_span hw)

/-- The closure of the quadrant of the points with positive coordinates is the official one. -/
theorem closure_quadrant :
    closure (quadrant d m n) = {v : betweenSpace d m n | v.1 ∈ flowQuadrant d m n} := by
  refine subset_antisymm (closure_minimal (fun v hv => ⟨v.2, fun i => ?_⟩) ?_)
    fun v hv => mem_closure_quadrant hv.2
  · by_cases hi : m < i ∧ i < n
    · exact (hv i hi.1 hi.2).le
    · exact (v.2.1 i hi).ge
  · have h : {v : betweenSpace d m n | v.1 ∈ flowQuadrant d m n} =
        ⋂ i : Fin N, {v | 0 ≤ v.1 (.inl i)} := by
      ext v
      simp only [mem_iInter]
      exact and_iff_right v.2
    rw [h]
    exact isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)

/-- **The quadrant of the points with positive coordinates** is the interior of the official one in
the vector space between the two levels. -/
theorem quadrant_eq_interior :
    quadrant d m n = interior {v : betweenSpace d m n | v.1 ∈ flowQuadrant d m n} := by
  have h0 : (0 : betweenSpace d m n) ∈ closure (quadrant d m n) :=
    mem_closure_quadrant fun i => le_rfl
  have h1 : (interior (quadrant d m n)).Nonempty := by
    rw [(isOpen_quadrant m n).interior_eq]
    exact closure_nonempty_iff.1 ⟨0, h0⟩
  rw [← closure_quadrant,
    (convex_quadrant m n).interior_closure_eq_interior_of_nonempty_interior h1,
    (isOpen_quadrant m n).interior_eq]

end Published3.Links.FlowQuadrant
