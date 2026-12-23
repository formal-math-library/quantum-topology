/-
The families of circles of based diagrams and the official sets of attaching circles.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Families
import Canon.Lemmas.Links2.AttachingCircles.Criteria

/-!
# The circles of based diagrams

The proofs change the circles of a based diagram through families of circles that can again be the
lower or the upper circles of a diagram with the same basepoints.  When their number is the official
one, these are the official sets of attaching circles with one basepoint in every component of the
complement.

## Main result

* `Published2.Links.AttachingCircles.isPointedSet_iff_isDiagramFamily`
-/

open Set FarFloer.Based

namespace Published2.Links.AttachingCircles

/-- **The families of circles of a based diagram and the official sets of attaching circles**: let
`D` be a based diagram of genus `g` with `k` basepoints. As many circles as it has on each side are
a set of attaching circles with one basepoint in every component of the complement exactly when they
can be the lower or the upper circles of a diagram with its basepoints and their number is
`g + k - 1`. -/
theorem isPointedSet_iff_isDiagramFamily {D : BasedDiagram} {c : Fin D.d → Circle → D.Surface} :
    Published2.AttachingCircles.IsPointedSet D.w c ↔
      D.d + 1 = D.genus + D.k ∧ Isotopy.IsDiagramFamily D c := by
  have hg : (∃ g, Surface.IsOfType D.Surface g 0 0 ∧ D.d + 1 = g + D.k) ↔
      D.d + 1 = D.genus + D.k := by
    refine ⟨fun ⟨g, h, hd⟩ => ?_, fun hd => ⟨D.genus, D.isOfType, hd⟩⟩
    have := (finrank_homology h).symm.trans (finrank_homology D.isOfType)
    omega
  rw [Published2.AttachingCircles.isPointedSet_iff, hg]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨⟨h₁, h₂, h₃⟩, h₄⟩
    refine ⟨h₁, h₂, fun k hk => ?_, h₄⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hk
    exact disjoint_left.1 (h₃ i) hi (mem_range_self k)
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    refine ⟨⟨h₁, h₂, fun i => disjoint_left.2 ?_⟩, h₄⟩
    rintro _ hx ⟨k, rfl⟩
    exact h₃ k (mem_iUnion_of_mem i hx)

end Published2.Links.AttachingCircles
