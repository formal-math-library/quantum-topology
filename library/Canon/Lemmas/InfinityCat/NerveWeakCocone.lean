/-
Weakly initial cocones in the nerve of a category.
-/
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.NerveSlice

/-!
# Weakly initial cocones in the nerve of a category

A cocone on a diagram in the nerve of a category is a vertex of the slice under the diagram,
and an edge of the slice between two such vertices is a morphism between their apexes that
carries the legs of the first to the legs of the second.  A colimit cocone is a strongly
initial vertex: it has exactly one edge to every vertex.  A vertex with an edge to every
vertex, a weak colimit cocone, need not be a colimit cocone, and this file gives the cocones
of this kind that come for free: when the objects of the diagram have at most one morphism to
every object and any two objects are joined by a morphism, every cocone has an edge to every
cocone.

## Main results

* `InfinityCat.altSlice.nonempty_edge_coconeVertex_of_subsingleton`: the statement, for a
  simplicial set isomorphic to the nerve of a category.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace altSlice

variable {C : Type (max u v)} [Category.{v} C] {K W : SSet.{max u v}}

/-- Let `W` be isomorphic to the nerve of a category `C` in which any two objects are joined by
a morphism, and let `h` be a cocone in `W` with vertex `x` on a diagram each of whose objects
has at most one morphism to every object of `C`.  Then the vertex that `h` defines in the slice
under its diagram has an edge to every vertex of the slice: every cocone on the diagram
receives a morphism of cocones from `h`. -/
theorem nonempty_edge_coconeVertex_of_subsingleton (e : nerve C ≅ W) (h : K ⊗ Δ[1] ⟶ W)
    (x : W _⦋0⦌) (hx : ι₁ ≫ h = const x)
    (hsub : ∀ (k : K _⦋0⦌) (b : C),
      Subsingleton (nerveEquiv (e.inv.app _ ((ι₀ ≫ h).app _ k)) ⟶ b))
    (hne : ∀ a b : C, Nonempty (a ⟶ b)) (z : (altSlice (ι₀ ≫ h)) _⦋0⦌) :
    Nonempty (Edge (coconeVertex h x hx) z) := by
  let Ψ : altSlice (ι₀ ≫ h) ⟶ altSlice ((ι₀ ≫ h) ≫ e.inv) := postcomp e.inv rfl
  have : IsIso Ψ := isIso_postcomp e.inv rfl
  obtain ⟨a, α, ha, hα⟩ := exists_legs (Ψ.app _ (coconeVertex h x hx))
  obtain ⟨b, β, hb, hβ⟩ := exists_legs (Ψ.app _ z)
  obtain ⟨f⟩ := hne a b
  obtain ⟨ε, -, h1, h0⟩ := (exists_edge_iff_of_legs _ _ ha hα hb hβ f).2
    fun k => (hsub k b).elim _ _
  have hΨ : ∀ (n : SimplexCategoryᵒᵖ) (s : (altSlice (ι₀ ≫ h)).obj n),
      (inv Ψ).app n (Ψ.app n s) = s := fun n s =>
    congrFun (congrArg (fun φ : altSlice (ι₀ ≫ h) ⟶ altSlice (ι₀ ≫ h) =>
      (φ.app n : _ → _)) (IsIso.hom_inv_id Ψ)) s
  refine ⟨Edge.mk ((inv Ψ).app _ ε) ?_ ?_⟩
  · rw [← δ_naturality_apply, h1]
    exact hΨ _ _
  · rw [← δ_naturality_apply, h0]
    exact hΨ _ _

end altSlice

end InfinityCat
