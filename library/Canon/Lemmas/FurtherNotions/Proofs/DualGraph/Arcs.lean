/-
The ribbons of a graph in a bordism as disjoint arcs, divided at one point each.
-/
import Canon.DefectTQFT.Proofs.RT.Recolour.LiftPresentation
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.ClosedChart

/-!
# The ribbons of a graph as disjoint arcs

The ribbons of a graph without annuli are disjoint arcs in the bordism.  If a point of every ribbon
is left out, a connected set of points of ribbons lies in one half of one ribbon.

## Main definitions

* `FurtherNotions.DualGraph.half T ψ m b`: the half of a ribbon with the base `b`.
* `FurtherNotions.DualGraph.closedHalf T ψ m b`: the same with the point of division.

## Main results

* `FurtherNotions.DualGraph.mem_half_of_isPreconnected`: connected sets lie in one half.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB RibbonGraphB.Diagram Set Filter DGGPR

noncomputable section

universe v u

namespace FurtherNotions.DualGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
  {T : CobordismGraph (S := S) (S' := S') W} {ψ : ℝ × ℝ × ℝ → W.carrier}

/-- The points of the ribbon of the base `b` between this base and the parameter `m b.1`. -/
def half (T : CobordismGraph (S := S) (S' := S') W) (ψ : ℝ × ℝ × ℝ → W.carrier)
    (m : Fin T.diagram.graph.ribbons → ℝ) (b : Fin T.diagram.graph.ribbons × Bool) :
    Set W.carrier :=
  {x | ∃ u ∈ Icc (0 : ℝ) 1, 0 < outward b.2 * (u - m b.1) ∧ ψ (T.diagram.strand b.1 u) = x}

/-- The points of the ribbon of the base `b` from this base to the parameter `m b.1`. -/
def closedHalf (T : CobordismGraph (S := S) (S' := S') W) (ψ : ℝ × ℝ × ℝ → W.carrier)
    (m : Fin T.diagram.graph.ribbons → ℝ) (b : Fin T.diagram.graph.ribbons × Bool) :
    Set W.carrier :=
  {x | ∃ u ∈ Icc (0 : ℝ) 1, 0 ≤ outward b.2 * (u - m b.1) ∧ ψ (T.diagram.strand b.1 u) = x}

/-- A half of a ribbon is a part of the closed half. -/
theorem half_subset_closedHalf (m : Fin T.diagram.graph.ribbons → ℝ)
    (b : Fin T.diagram.graph.ribbons × Bool) : half T ψ m b ⊆ closedHalf T ψ m b :=
  fun _ ⟨u, hu, h, e⟩ => ⟨u, hu, h.le, e⟩

/-- A closed half of a ribbon is a closed set. -/
theorem isClosed_closedHalf (hψ : IsClosedChart T ψ) (m : Fin T.diagram.graph.ribbons → ℝ)
    (b : Fin T.diagram.graph.ribbons × Bool) : IsClosed (closedHalf T ψ m b) := by
  have h : closedHalf T ψ m b = (fun u => ψ (T.diagram.strand b.1 u)) ''
      {u ∈ Icc (0 : ℝ) 1 | 0 ≤ outward b.2 * (u - m b.1)} :=
    Set.ext fun _ => ⟨fun ⟨u, hu, h, e⟩ => ⟨u, ⟨hu, h⟩, e⟩, fun ⟨u, ⟨hu, h⟩, e⟩ => ⟨u, hu, h, e⟩⟩
  rw [h]
  refine (IsCompact.image_of_continuousOn (isCompact_Icc.inter_right (isClosed_le continuous_const
    (continuous_const.mul (continuous_id.sub continuous_const)))) ?_).isClosed
  exact hψ.continuousOn.comp (T.diagram.strand_contDiff b.1).continuous.continuousOn
    fun u hu => T.diagram.strand_mem_support b.1 hu.1

/-- A point of the bordism is at most one point of the ribbons. -/
theorem eq_of_strand_eq (hψ : IsClosedChart T ψ) (hT : ∀ r, T.diagram.graph.annular r = false)
    {r r' : Fin T.diagram.graph.ribbons} {u u' : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hu' : u' ∈ Icc (0 : ℝ) 1) (h : ψ (T.diagram.strand r u) = ψ (T.diagram.strand r' u')) :
    r = r' ∧ u = u' := by
  obtain ⟨h1, h2⟩ := T.diagram.strand_injective r r' u u' hu hu' (hψ.injOn
    (T.diagram.strand_mem_support r hu) (T.diagram.strand_mem_support r' hu') h)
  exact ⟨h1, h2.resolve_right fun h3 => by simp [hT r] at h3⟩

/-- A half of a ribbon does not meet the closed halves of other ones. -/
theorem eq_of_mem_half (hψ : IsClosedChart T ψ) (hT : ∀ r, T.diagram.graph.annular r = false)
    {m : Fin T.diagram.graph.ribbons → ℝ} {b b' : Fin T.diagram.graph.ribbons × Bool}
    {x : W.carrier} (h : x ∈ half T ψ m b) (h' : x ∈ closedHalf T ψ m b') : b = b' := by
  obtain ⟨u, hu, h1, rfl⟩ := h
  obtain ⟨u', hu', h2, e⟩ := h'
  obtain ⟨e1, rfl⟩ := eq_of_strand_eq hψ hT hu' hu e
  refine Prod.ext e1.symm ?_
  rw [e1] at h2
  cases hb : b.2 <;> cases hb' : b'.2 <;> simp [hb, hb', outward] at h1 h2 ⊢ <;> linarith

/-- **A connected set of points lies in one half of one ribbon.** -/
theorem mem_half_of_isPreconnected (hψ : IsClosedChart T ψ)
    (hT : ∀ r, T.diagram.graph.annular r = false) {m : Fin T.diagram.graph.ribbons → ℝ}
    {J : Set ℝ} (hJ : _root_.IsPreconnected J) {η : ℝ → W.carrier} (hη : ContinuousOn η J)
    (hmem : ∀ s ∈ J, ∃ b, η s ∈ half T ψ m b) {b : Fin T.diagram.graph.ribbons × Bool} {s₀ : ℝ}
    (hs₀ : s₀ ∈ J) (hb : η s₀ ∈ half T ψ m b) {s : ℝ} (hs : s ∈ J) : η s ∈ half T ψ m b := by
  have : PreconnectedSpace J := Subtype.preconnectedSpace hJ
  have hKh : ∀ s ∈ J, ∀ b, η s ∈ closedHalf T ψ m b → η s ∈ half T ψ m b := fun s hs b h => by
    obtain ⟨b', hb'⟩ := hmem s hs
    exact eq_of_mem_half hψ hT hb' h ▸ hb'
  exact hKh s hs b (DefectTQFT.RT.Recolour.mem_of_isClosed_disjoint_cover (X := J)
    (K := fun b => (fun s : J => η s) ⁻¹' closedHalf T ψ m b)
    (fun b => (isClosed_closedHalf hψ m b).preimage (continuousOn_iff_continuous_domRestrict.1 hη))
    (fun s => (hmem s s.2).imp fun b h => half_subset_closedHalf m b h)
    (fun s b b' h h' => eq_of_mem_half hψ hT (hKh s s.2 b h) h') (x := ⟨s₀, hs₀⟩)
    (half_subset_closedHalf m b hb) ⟨s, hs⟩)

end FurtherNotions.DualGraph

end
