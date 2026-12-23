import Canon.InfinityCat.Colimit
import Canon.InfinityCat.Equivalence
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.InfinityCat.NerveElements

/-!
# Colimits are unique up to an invertible edge

An edge between two strongly initial vertices of a simplicial set is invertible, so two colimit
cocones on the same diagram have vertices joined by an invertible edge: a colimit is unique up
to equivalence.

* `InfinityCat.IsStronglyInitial.isInvertibleEdge`: an edge between strongly initial vertices
  is invertible.
* `InfinityCat.IsColimitCocone.exists_isInvertibleEdge`: the vertices of two colimit cocones on
  the same diagram are joined by an invertible edge.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

/-- An edge between two strongly initial vertices is invertible: an edge back exists, and the
two triangles with the degenerate edges are filled, because every boundary that starts at a
strongly initial vertex is. -/
theorem IsStronglyInitial.isInvertibleEdge {X : SSet.{u}} {x y : X _⦋0⦌}
    (hx : IsStronglyInitial x) (hy : IsStronglyInitial y) (e : Edge x y) :
    IsInvertibleEdge e := by
  obtain ⟨σ, h₀, h₁⟩ := exists_boundary_one y x
  obtain ⟨g⟩ := (boundary_one_extension_iff σ).1 (hy 0 σ h₀)
  rw [h₀, h₁] at g
  obtain ⟨σ₁, h₁₀, hσ₁⟩ := exists_boundary_two e g (Edge.id x)
  obtain ⟨σ₂, h₂₀, hσ₂⟩ := exists_boundary_two g e (Edge.id y)
  exact ⟨g, g, hσ₁.1 (hx 1 σ₁ h₁₀), hσ₂.1 (hy 1 σ₂ h₂₀)⟩

/-- **Colimits are unique up to equivalence.**  The vertices of two colimit cocones on the same
diagram are joined by an invertible edge. -/
theorem IsColimitCocone.exists_isInvertibleEdge {K C : SSet.{u}} {h h' : K ⊗ Δ[1] ⟶ C}
    {x x' : C _⦋0⦌} (hh : IsColimitCocone h x) (hh' : IsColimitCocone h' x')
    (hp : ι₀ ≫ h = ι₀ ≫ h') : ∃ e : Edge x x', IsInvertibleEdge e := by
  obtain ⟨hx, -⟩ := id hh
  obtain ⟨hx', -⟩ := id hh'
  have hs := (isColimitCocone_iff_isStronglyInitial_coconeVertexOf h x hp hx).1 hh
  have hs' := (isColimitCocone_iff_isStronglyInitial_coconeVertexOf h' x' rfl hx').1 hh'
  obtain ⟨σ, h₀, h₁⟩ := exists_boundary_one (altSlice.coconeVertexOf h x hp hx)
    (altSlice.coconeVertexOf h' x' rfl hx')
  obtain ⟨a⟩ := (boundary_one_extension_iff σ).1 (hs 0 σ h₀)
  rw [h₀, h₁] at a
  have ha := (hs.isInvertibleEdge hs' a).map (altSlice.forget (ι₀ ≫ h'))
  have e₁ : (altSlice.forget (ι₀ ≫ h')).app _ (altSlice.coconeVertexOf h x hp hx) = x :=
    yonedaEquiv_const _
  have e₂ : (altSlice.forget (ι₀ ≫ h')).app _ (altSlice.coconeVertexOf h' x' rfl hx') = x' :=
    yonedaEquiv_const _
  revert ha
  generalize a.map (altSlice.forget (ι₀ ≫ h')) = b
  revert b
  rw [e₁, e₂]
  exact fun b hb => ⟨b, hb⟩

end InfinityCat
