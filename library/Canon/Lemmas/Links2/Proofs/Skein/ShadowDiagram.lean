/-
Shadow diagrams over a part of a surface and the official diagrams of links.
-/
import Canon.Export.Skein.ShadowDiagram
import Canon.Lemmas.Skein.Fibred.ShadowOver
import Canon.Lemmas.Skein.RelFibred.Collared

/-!
# Shadow diagrams over a part of a surface

A system of curves in a fibred 3-manifold has a diagram on the base surface.  The proofs say that a
link diagram is this shadow diagram over a subset of the surface.  For closed curves in general
position a link diagram is the official diagram of the curves exactly when it is their shadow
diagram over every member of a family of subsets that covers the surface, for example over the
surface itself.

## Main statements

* `Published2.Links.ShadowDiagram.isLinkDiagramOver_iff`: closed curves.
* `Published2.Links.ShadowDiagram.isLinkDiagramOver_iff_on`: systems of closed curves and arcs that
  have no arcs.
-/

open scoped Manifold ContDiff Topology
open Set Skein.Fibred Skein.RelFibred

namespace Published2.Links.ShadowDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation I M} {p : M → F} {n : ℕ} {c : Fin n → ℝ → M}
  {D : Skein.SurfaceDiagram (∅ : Set F)} {ι : Type*} {U : ι → Set F}

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The official vertical coordinates are the fibre charts of the proofs. -/
theorem isVerticalChart_iff {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} :
    Export.IsVerticalChart o p e ψ ↔ IsFibreChart o p e ψ :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩,
    fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩⟩

/-- **Diagrams of closed curves.** Let the subsets `U i` cover the surface.  A link diagram is the
official diagram of the closed curves `c` exactly when the surface is the base of a vertical
fibration, the curves are disjoint, embedded and have regular shadows, and the diagram is their
shadow diagram over each `U i`. -/
theorem isLinkDiagramOver_iff (hU : ⋃ i, U i = univ) :
    Export.IsLinkDiagramOver o p c D ↔ Export.IsVerticallyFibred o p ∧ IsCoreSystem I c ∧
      Export.HasRegularShadows o p c ∧ ∀ i, IsShadowDiagramOver o p c (U i) D := by
  have hmem : ∀ y, ∃ i, y ∈ U i := fun y => mem_iUnion.1 (hU ▸ mem_univ y)
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨h1, h2⟩ i
    exact ⟨by rw [h1], fun e ψ h i j s s' hss hs _ =>
      h2 e ψ (isVerticalChart_iff.2 h) i j s s' hss hs⟩
  · intro h
    refine ⟨Set.ext fun y => ?_, fun e ψ he i j s s' hss hs => ?_⟩
    · obtain ⟨i, hi⟩ := hmem y
      have := Set.ext_iff.1 (h i).1 y
      simpa [hi] using this
    · obtain ⟨k, hk⟩ := hmem (p (c i s))
      exact (h k).2 e ψ (isVerticalChart_iff.1 he) i j s s' hss hs hk

/-- On closed curves two parameters name the same point when they differ by an integer. -/
theorem sameParam_true_iff {x y : Fin n} {s s' : ℝ} :
    SameParam (fun _ => true) x y s s' ↔ x = y ∧ ∃ k : ℤ, s' = s + k :=
  and_congr_right fun _ =>
    ⟨fun h => h.elim (fun h => ⟨0, by simpa using h⟩) fun h => h.2, fun h => .inr ⟨rfl, h⟩⟩

/-- For a system of closed curves and arcs that has no arcs, the shadow diagrams over a subset are
those of the closed curves. -/
theorem isShadowDiagramOnOver_iff {V B : Set F} {D : Skein.SurfaceDiagram B} :
    IsShadowDiagramOnOver o p c (fun _ => true) V D ↔ IsShadowDiagramOver o p c V D := by
  simp [IsShadowDiagramOnOver, IsShadowDiagramOver, sameParam_true_iff, window]

/-- **Diagrams of systems of curves without arcs.** Let the subsets `U i` cover the surface.  A link
diagram is the official diagram of the closed curves `c` exactly when the surface is the base of a
vertical fibration, the curves are disjoint, embedded and have regular shadows, and the diagram is
the shadow diagram over each `U i` of the system in which all the curves are closed. -/
theorem isLinkDiagramOver_iff_on (hU : ⋃ i, U i = univ) :
    Export.IsLinkDiagramOver o p c D ↔ Export.IsVerticallyFibred o p ∧ IsCoreSystem I c ∧
      Export.HasRegularShadows o p c ∧
        ∀ i, IsShadowDiagramOnOver o p c (fun _ => true) (U i) D := by
  simp only [isShadowDiagramOnOver_iff, isLinkDiagramOver_iff hU]

end Published2.Links.ShadowDiagram
