/-
Moving a crosscut of a compact convex set of the plane.
-/
import Canon.Lemmas.Jordan.ConvexCell
import Canon.Lemmas.Jordan.CutHomeomorph

/-!
# Moving a crosscut of a convex cell

The boundary of a compact convex set of the plane with nonempty interior is a Jordan curve whose
inside is the interior of the set.  Two arcs between the same two points of the boundary that
otherwise run through the interior are therefore two crosscuts of this curve with the same end
points, and a homeomorphism of the plane which moves no point off the interior maps the one
onto the other.

## Main results

* `Jordan.exists_homeomorph_crosscut_of_convex`: the homeomorphism.
-/

open Set Topology

namespace Jordan

/-- **Moving a crosscut of a convex cell.**  Two arcs with the same end points on the boundary
of a compact convex set, running otherwise through its interior, are exchanged by a
homeomorphism of the plane that does not move the points off the interior. -/
theorem exists_homeomorph_crosscut_of_convex {A L L' : Set ℂ} {p x : ℂ} (hA : Convex ℝ A)
    (hAc : IsCompact A) (hL : IsArc L p x) (hL' : IsArc L' p x) (hp : p ∈ frontier A)
    (hx : x ∈ frontier A) (hLA : L ⊆ interior A ∪ {p, x}) (hL'A : L' ⊆ interior A ∪ {p, x}) :
    ∃ Φ : ℂ ≃ₜ ℂ, (∀ z, z ∉ interior A → Φ z = z) ∧ Φ '' L = L' := by
  -- the interior is not empty: the arc `L` has a point other than its ends
  obtain ⟨z, hzL, hzp, hzx⟩ := hL.exists_mem_ne
  have hAi : (interior A).Nonempty :=
    ⟨z, (hLA hzL).resolve_right fun h => h.elim hzp hzx⟩
  have hJ := isJordanCurve_frontier_of_convex hA hAc hAi
  have hin := inside_frontier_of_convex hA hAc hAi
  -- the two arcs are crosscuts of the boundary curve with the same ends
  obtain ⟨J₁, J₂, h₁, h₂, hun, hint⟩ := hJ.exists_arcs hp hx hL.ne
  have hcut : IsCut (frontier A) J₁ J₂ L p x := ⟨hJ, h₁, h₂, hun, hint, hL, hin ▸ hLA⟩
  have hcut' : IsCut (frontier A) J₁ J₂ L' p x := ⟨hJ, h₁, h₂, hun, hint, hL', hin ▸ hL'A⟩
  obtain ⟨g, hg, hgL⟩ := hcut.exists_homeomorph_fix hcut'
  exact ⟨g, fun z hz => hg z (hin ▸ hz), hgL⟩

end Jordan
