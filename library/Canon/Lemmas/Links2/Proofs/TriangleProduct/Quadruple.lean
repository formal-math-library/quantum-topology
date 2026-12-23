/-
Associativity of the triangle maps of a quadruple of families of circles.
-/
import Canon.Lemmas.FloerAnalysis.HS.QuadrupleChoice
import Canon.Published2.TriangleProduct

/-!
# The triangle maps of four families of circles

The invariance of Heegaard Floer homology under handleslides uses the associativity of the triangle
maps for four families of circles.

* `Published2.Links.TriangleProduct.areTrianglesAssociative_iff_triangleFacts`: what is used there
  is associativity for a multi-diagram with four families.
-/

open FloerAnalysis FloerAnalysis.HS
open scoped Manifold

namespace Published2.Links.TriangleProduct

/-- For four families of circles the triangle maps of a multi-diagram are associative exactly when,
for all compatible levels, those of the triples are filtered chain maps and the two products for the
whole quadruple are filtered chain homotopic: it is the only quadruple in increasing order. -/
theorem areTrianglesAssociative_iff_triangleFacts {Q : MultiDiagram 4} {z : Finset Q.Surface}
    {J : Fin 4 → Fin 4 →
      HeegaardFloer.EndomorphismPath 𝓘(ℝ, Fin Q.d → ℂ) (SymmetricProductSpace Q.Surface Q.d)}
    {K : Fin 4 → Fin 4 → Fin 4 →
      EndomorphismFamily 𝓘(ℝ, Fin Q.d → ℂ) (SymmetricProductSpace Q.Surface Q.d)} :
    Published2.TriangleProduct.AreTrianglesAssociative Q z J K ↔ TriangleFacts Q z J K := by
  refine forall₂_congr fun A _ => ⟨fun h => ⟨h.isFilteredChainMap,
    h.areFilteredHomotopic 0 1 2 3 (by decide) (by decide) (by decide)⟩, fun h =>
    ⟨h.1, fun i j l m hij hjl hlm => ?_⟩⟩
  obtain ⟨rfl, rfl, rfl, rfl⟩ : i = 0 ∧ j = 1 ∧ l = 2 ∧ m = 3 := by
    clear h
    revert i j l m
    decide
  exact h.2

end Published2.Links.TriangleProduct
