/-
Sets of attaching circles, told from the complement of the circles.
-/
import Canon.FloerAnalysis.Diagram
import Canon.Lemmas.Links2.AttachingCircles.Rank
import Canon.Published2.AttachingCircles.Basic

/-!
# Sets of attaching circles and their complement

On a closed Riemann surface the conditions on the homology classes of a set of attaching circles can
be read off from the complement of the circles: `g` disjoint circles on a surface of genus `g` have
independent classes exactly when they do not separate it, and disjoint circles with one of `k`
basepoints in every component of the complement span half of the first homology exactly when there
are `g + k - 1` of them.

## Main results

* `Published2.AttachingCircles.isAttachingSet_iff`: attaching circles have connected complement.
* `Published2.AttachingCircles.isPointedSet_iff` and `isPointedSet_iff_finrank`: with several
  basepoints the number of circles and the rank of their classes determine each other.
* `Published2.AttachingCircles.isPointedSet_diagram`: the circles of a pointed Heegaard diagram.
-/

open Set AlgebraicTopology Module

namespace Published2.AttachingCircles

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {n k : ℕ}
  {w : Fin k → S} {γ : Fin n → Circle → S}

/-- **Sets of attaching circles** on a closed surface are the systems of as many disjoint circles
as the genus that do not separate it. -/
theorem isAttachingSet_iff : IsAttachingSet γ ↔
    Surface.IsOfType S n 0 0 ∧ IsCircleSystem ∅ γ ∧ IsConnected (⋃ i, range (γ i))ᶜ := by
  have key (hS : Surface.IsOfType S n 0 0) (h : IsCircleSystem ∅ γ) :
      LinearIndependent ℤ h.homologyClass ↔ IsConnected (⋃ i, range (γ i))ᶜ :=
    Links.AttachingCircles.linearIndependent_curveClass_iff hS
      (c := fun i => ⟨γ i, (h.1 i).isEmbedding.continuous⟩) h.1 h.2.1
  exact ⟨fun h => ⟨h.2, h.3, (key h.2 h.3).1 h.4⟩, fun h =>
    ⟨HeegaardFloer.SmoothEmbedding.isManifold_real S, h.1, h.2.1, (key h.1 h.2.1).2 h.2.2⟩⟩

/-- On a closed surface of genus `g` let disjoint circles be given with exactly one of `k` points in
each component of the complement.  There are `g + k - 1` of them exactly when their classes span
half of the first homology. -/
theorem IsCircleSystem.add_one_eq_iff {g : ℕ} (hS : Surface.IsOfType S g 0 0)
    (h : IsCircleSystem (range w) γ)
    (hw : ∀ p ∉ ⋃ i, range (γ i), ∃! m, w m ∈ connectedComponentIn (⋃ i, range (γ i))ᶜ p) :
    n + 1 = g + k ↔ 2 * (range h.homologyClass).finrank ℤ =
      finrank ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S)) := by
  have key : (range h.homologyClass).finrank ℤ + k = n + 1 :=
    Links.AttachingCircles.finrank_range_curveClass_add hS
      (c := fun i => ⟨γ i, (h.1 i).isEmbedding.continuous⟩) h.1 h.2.1
      (fun m hm => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 hm
        exact disjoint_left.1 (h.2.2 i) hi (mem_range_self m)) hw
  rw [Links.AttachingCircles.finrank_homology hS]
  omega

/-- **Sets of attaching circles of a diagram with several basepoints**: if there are `g + k - 1`
disjoint circles on a closed surface of genus `g` and each component off them holds exactly one of
`k` basepoints, then the circles span half of the first homology. -/
theorem isPointedSet_iff : IsPointedSet w γ ↔
    (∃ g, Surface.IsOfType S g 0 0 ∧ n + 1 = g + k) ∧ IsCircleSystem (range w) γ ∧
      ∀ p ∉ ⋃ i, range (γ i), ∃! m, w m ∈ connectedComponentIn (⋃ i, range (γ i))ᶜ p :=
  ⟨fun h => ⟨h.1, h.2, h.4⟩, fun ⟨⟨g, hS, hn⟩, h, hw⟩ =>
    ⟨⟨g, hS, hn⟩, h, (h.add_one_eq_iff hS hw).1 hn, hw⟩⟩

/-- If disjoint circles on a closed surface span half of the first homology and each component off
them holds exactly one of `k` basepoints, then there are `g + k - 1` of them. -/
theorem isPointedSet_iff_finrank : IsPointedSet w γ ↔
    (∃ g, Surface.IsOfType S g 0 0) ∧ ∃ h : IsCircleSystem (range w) γ,
      2 * (range h.homologyClass).finrank ℤ =
        finrank ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S)) ∧
      ∀ p ∉ ⋃ i, range (γ i), ∃! m, w m ∈ connectedComponentIn (⋃ i, range (γ i))ᶜ p :=
  ⟨fun h => ⟨h.1.imp fun _ hg => hg.1, h.2, h.3, h.4⟩, fun ⟨⟨g, hS⟩, h, hr, hw⟩ =>
    ⟨⟨g, hS, (h.add_one_eq_iff hS hw).2 hr⟩, h, hr, hw⟩⟩

/-- One family of circles of a pointed Heegaard diagram is a set of attaching circles for any points
`z` off the circles, as many as the basepoints, exactly one of which lies in every component of the
complement. -/
theorem isPointedSet_of_diagram (D : FloerAnalysis.PointedDiagram) {z : Fin D.k → D.Surface}
    {γ : Fin D.d → Circle → D.Surface} (hγ : γ = D.lower ∨ γ = D.upper)
    (hz : ∀ m, z m ∉ ⋃ i, range (γ i))
    (h : ∀ p ∉ ⋃ i, range (γ i), ∃! m, z m ∈ connectedComponentIn (⋃ i, range (γ i))ᶜ p) :
    IsPointedSet z γ := by
  have hd : ∀ i, Disjoint (range (γ i)) (range z) := fun i => disjoint_right.2 <| by
    rintro _ ⟨m, rfl⟩ hm
    exact hz m (mem_iUnion.2 ⟨i, hm⟩)
  refine isPointedSet_iff.2 ⟨⟨D.genus, D.isOfType, D.d_add_one⟩, ?_, h⟩
  rcases hγ with rfl | rfl
  · exact ⟨D.lower_isSmoothEmbedding, D.lower_disjoint, hd⟩
  · exact ⟨D.upper_isSmoothEmbedding, D.upper_disjoint, hd⟩

/-- Both families of circles of a pointed Heegaard diagram are sets of attaching circles. -/
theorem isPointedSet_diagram (D : FloerAnalysis.PointedDiagram) :
    IsPointedSet D.w D.lower ∧ IsPointedSet D.w D.upper :=
  ⟨isPointedSet_of_diagram D (.inl rfl) (fun m h => D.w_notMem m (.inl h)) D.lower_component,
    isPointedSet_of_diagram D (.inr rfl) (fun m h => D.w_notMem m (.inr h)) D.upper_component⟩

end Published2.AttachingCircles
