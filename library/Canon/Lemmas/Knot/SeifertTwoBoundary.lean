/-
The first homology of a connected surface spanned by a link with two components is not trivial.
-/
import Canon.Lemmas.Knot.LinkSurfaceBoundary
import Canon.Lemmas.Surface.FirstHomology

/-!
# Connected surfaces spanned by a link with two components

A compact connected orientable surface in a 3-manifold whose boundary is a link with two
components has two boundary circles, so its abelianised fundamental group is free of rank
`2 g + 1`, where `g` is its genus.  In particular this group is not trivial.
-/

open scoped Manifold

namespace Knot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The abelianised fundamental group of a compact connected orientable surface in a 3-manifold
whose boundary is a link with two components is not trivial: the surface has two boundary
circles, and the group is free of rank `2 g + 1`. -/
theorem not_subsingleton_abelianization_of_two_boundary {L : Link (𝓡 3) M 2} {F : Set M}
    (h1 : ∀ p ∈ F \ L.carrier, IsSurfaceAt F p)
    (h2 : ∀ p ∈ L.carrier, IsSurfaceWithEdgeAt F L.carrier p) {g b : ℕ}
    (hF : Surface.IsOfType F g b 0) (x₀ : F) :
    ¬ Subsingleton (Additive (Abelianization (FundamentalGroup F x₀))) := by
  intro hsub
  obtain rfl : b = 2 := Link.boundaryCount_eq_of_isSurface h1 h2 hF
  obtain ⟨e⟩ := hF.nonempty_addEquiv_abelianization (m := 1) x₀
  have h3 : Subsingleton (Fin (2 * g + 1) → ℤ) := e.symm.injective.subsingleton
  have h4 := congrFun (Subsingleton.elim (fun _ : Fin (2 * g + 1) => (1 : ℤ)) fun _ => 0) 0
  exact one_ne_zero h4

end Knot
