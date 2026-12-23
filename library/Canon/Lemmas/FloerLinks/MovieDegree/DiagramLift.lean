/-
The segments of a drawn diagram lifted to the link it draws.
-/
import Canon.FoamCategories.Lasagna.DrawnLink
import Canon.FoamCategories.Lasagna.MoveMaps

/-!
# Lifted segments

The segments of a diagram drawn on the projection of a link lift to arcs of the link, which cover
it and meet only at common ends.  A segment outside a strictly convex disc touches it at one point
at most.

## Main results

* `FoamCat.exists_lift`: the lifted segments.
* `FoamCat.touch_unique`: one point of contact at most.
-/

open GlFoam Set
open scoped Manifold ContDiff

noncomputable section

namespace FoamCat

variable {n : ℕ} {D : DrawnDiagram}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}

/-- A point of a segment at the parameter `s`. -/
def segmentPoint (D : DrawnDiagram) (e : Fin D.numEdges) (s : ℝ) : ℝ × ℝ :=
  AffineMap.lineMap (D.tail e) (D.head e) s

/-- The parameter of a point of a segment is unique. -/
theorem segmentPoint_injective (D : DrawnDiagram) (e : Fin D.numEdges) :
    Function.Injective (segmentPoint D e) :=
  AffineMap.lineMap_injective ℝ (D.tail_ne_head e)

/-- The parameters from zero to one give points of the segment. -/
theorem segmentPoint_mem (D : DrawnDiagram) (e : Fin D.numEdges) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    segmentPoint D e s ∈ segment ℝ (D.tail e) (D.head e) := by
  rw [segment_eq_image_lineMap]
  exact ⟨s, hs, rfl⟩

/-- A segment outside a strictly convex set touches it once at most. -/
theorem touch_unique {U : Set (ℝ × ℝ)} (hU : StrictConvex ℝ U) {e : Fin D.numEdges}
    (he : segment ℝ (D.tail e) (D.head e) ∩ interior U = ∅) {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) (h₁ : segmentPoint D e s ∈ U)
    (h₂ : segmentPoint D e s' ∈ U) : s = s' := by
  by_contra hne
  have hmid : segmentPoint D e ((s + s') / 2) ∈
      openSegment ℝ (segmentPoint D e s) (segmentPoint D e s') := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    simp only [segmentPoint, AffineMap.lineMap_apply_module]
    module
  refine (eq_empty_iff_forall_notMem.1 he) (segmentPoint D e ((s + s') / 2))
    ⟨segmentPoint_mem D e ⟨by linarith [hs.1, hs'.1], by linarith [hs.2, hs'.2]⟩, ?_⟩
  exact hU.openSegment_subset h₁ h₂ (fun h => hne (segmentPoint_injective D e h)) hmid

/-- Of two segments that end at one point one follows the other, or they are the same. -/
theorem endpoint_cases {e e' : Fin D.numEdges} {s s' : ℝ} (hs : s = 0 ∨ s = 1)
    (hs' : s' = 0 ∨ s' = 1) (h : segmentPoint D e s = segmentPoint D e' s') :
    (e = e' ∧ s = s') ∨ (D.tail e' = D.head e ∧ s = 1 ∧ s' = 0) ∨
      (D.tail e = D.head e' ∧ s = 0 ∧ s' = 1) := by
  rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;>
    simp only [segmentPoint, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] at h
  · obtain ⟨q, hq, -⟩ := D.existsUnique_prev e
    exact Or.inl ⟨(D.existsUnique_next q).unique hq.symm (h.symm.trans hq.symm), rfl⟩
  · exact Or.inr (Or.inr ⟨h, rfl, rfl⟩)
  · exact Or.inr (Or.inl ⟨h.symm, rfl, rfl⟩)
  · obtain ⟨q, hq, -⟩ := D.existsUnique_next e
    exact Or.inl ⟨(D.existsUnique_prev q).unique hq.symm (h.symm.trans hq.symm), rfl⟩

/-- **The lifted segments** of a drawing: arcs of the link over the segments, covering it, equal
at common ends and meeting nowhere else. -/
theorem exists_lift (hD : Draws D L h) :
    ∃ γ : Fin D.numEdges → ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ e, ContinuousOn (γ e) (Icc 0 1)) ∧
      (∀ e, ∀ s ∈ Icc (0 : ℝ) 1, γ e s ∈ L.carrier ∧
        planeProj (γ e s) = h (segmentPoint D e s)) ∧
      (∀ x ∈ L.carrier, ∃ e, ∃ s ∈ Icc (0 : ℝ) 1, γ e s = x) ∧
      (∀ e e' s s', (s = 0 ∨ s = 1) → (s' = 0 ∨ s' = 1) →
        segmentPoint D e s = segmentPoint D e' s' → γ e s = γ e' s') ∧
      ∀ e e', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, γ e s = γ e' s' →
        (e = e' ∧ s = s') ∨ (s = 0 ∨ s = 1) ∧ (s' = 0 ∨ s' = 1) := by
  obtain ⟨-, -, comp, u, hu, hjoin, hall, hover⟩ := hD
  refine ⟨fun e s => L (comp e) (u e s),
    fun e => (L.contMDiff (comp e)).continuous.comp_continuousOn (hu e).1,
    fun e s hs => ⟨mem_iUnion.2 ⟨comp e, u e s, rfl⟩, (hu e).2.2 s hs⟩, fun x hx => ?_,
    fun e e' s s' hs hs' he => ?_, fun e e' s hs s' hs' he => ?_⟩
  · obtain ⟨i, θ, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨e, s, hs, he⟩ := hall i θ
    exact ⟨e, s, hs, he.symm⟩
  · rcases endpoint_cases hs hs' he with ⟨rfl, rfl⟩ | ⟨h', rfl, rfl⟩ | ⟨h', rfl, rfl⟩
    exacts [rfl, (hjoin e e' h').symm, hjoin e' e h']
  have ep : segmentPoint D e s = segmentPoint D e' s' :=
    h.injective (((hu e).2.2 s hs).symm.trans ((congrArg planeProj he).trans ((hu e').2.2 s' hs')))
  rcases eq_or_ne e e' with rfl | hne
  · exact Or.inl ⟨rfl, segmentPoint_injective D e ep⟩
  refine Or.inr ?_
  by_cases hcr : ∀ c, ¬(D.overEdge c = e ∧ D.underEdge c = e') ∧
      ¬(D.overEdge c = e' ∧ D.underEdge c = e)
  · obtain ⟨h1, h2⟩ := D.meet e e' hne hcr
      ⟨segmentPoint_mem D e hs, ep ▸ segmentPoint_mem D e' hs'⟩
    have key : ∀ (g : Fin D.numEdges) (r : ℝ),
        segmentPoint D g r ∈ ({D.tail g, D.head g} : Set (ℝ × ℝ)) → r = 0 ∨ r = 1 := by
      rintro g r (hr | hr)
      · exact Or.inl (segmentPoint_injective D g (hr.trans (AffineMap.lineMap_apply_zero _ _).symm))
      · exact Or.inr (segmentPoint_injective D g (hr.trans (AffineMap.lineMap_apply_one _ _).symm))
    exact ⟨key e s h1, key e' s' (ep ▸ h2)⟩
  · exfalso
    push Not at hcr
    obtain ⟨c, hc⟩ := hcr
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) he
    by_cases hce : D.overEdge c = e ∧ D.underEdge c = e'
    · obtain ⟨rfl, rfl⟩ := hce
      exact (hover c s hs s' hs' ep).ne' h2
    · obtain ⟨rfl, rfl⟩ := hc (fun a b => hce ⟨a, b⟩)
      exact (hover c s' hs' s hs ep.symm).ne h2

end FoamCat
