/-
Isotopies that follow a link drawn twice.
-/
import Canon.Lemmas.FoamCategories.Lasagna.Placement
import Canon.Lemmas.FloerLinks.TraceMatching.Followers

/-!
# Following a link

Along a redrawing of a link the plain points stay on their arcs of the projection between double
points.

* `FurtherProofs.SplitProduct.image_freeSupport_of_draws`: the free points are those of the link.
* `FurtherProofs.SplitProduct.Follows`: plain points stay on their arcs.
-/

open Set GlFoam FoamCat Knot
open FloerLinks FloerLinks.TraceMatching
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SplitProduct

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {D D' : DrawnDiagram} {h h' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}

/-- Diagrams placed on one link have their free points at one set of places. -/
theorem image_freeSupport_of_draws (hD : Draws D L h) (hD' : Draws D' L h') :
    h '' freeSupport D = h' '' freeSupport D' := by
  have key : ∀ {D D' : DrawnDiagram} {h h' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}, Draws D L h → Draws D' L h' →
      h '' freeSupport D ⊆ h' '' freeSupport D' := by
    rintro D D' h h' hD hD' _ ⟨x, ⟨hx, hfree⟩, rfl⟩
    obtain ⟨y, hy, hyx⟩ := ((Placement.image_support hD').trans
      (Placement.image_support hD).symm).superset ⟨x, hx, rfl⟩
    refine ⟨y, ⟨hy, fun c hc => ?_⟩, hyx⟩
    obtain ⟨u, hu, v, hv, huv, eu, ev⟩ := Placement.isDouble_crossPoint hD' hc
    obtain ⟨c', hc'⟩ := Placement.exists_crossPoint_of_double hD hu hv huv (eu.trans ev.symm)
    rw [eu, hyx, Homeomorph.symm_apply_apply] at hc'
    exact hfree c' hc'
  exact Subset.antisymm (key hD hD') (key hD' hD)

/-- Plain points are free. -/
theorem mem_freeSupport_of_plain {x : ℝ × ℝ} (hx : x ∈ plainSupport D) : x ∈ freeSupport D := by
  obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 hx
  refine ⟨mem_iUnion.2 ⟨e, hxe⟩, fun c hc => ?_⟩
  obtain ⟨p, hp, h₁, h₂, -, -⟩ := Placement.exists_crossPoint c
  obtain rfl := Placement.crossPoint_unique hc hp
  exact (mem_ends_of_isPlain he (not_isPlain (.inl rfl)) hxe hp.1).elim h₁ h₂

/-- Each plain point of the first placed diagram ends on the arc of the projection between double
points on which it starts. -/
def Follows (D : DrawnDiagram) (h h' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (ρ : PlaneIsotopy) : Prop :=
  ∀ x ∈ plainSupport D, JoinedIn (h '' freeSupport D) (h x) (h' (ρ.toFun 1 x))

end FurtherProofs.SplitProduct
