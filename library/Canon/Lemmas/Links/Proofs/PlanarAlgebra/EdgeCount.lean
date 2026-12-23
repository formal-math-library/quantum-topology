import Canon.Lemmas.SharedLemmas.PresentationOperations.Operations
import Canon.Lemmas.PlanarAlgebra.Embedding.PrincipalGraphShape

/-!
# The number of edges of the principal graph as the dimension of a corner

Let `p` be a projection of the `n`-box space and `q` one of the `(n + 1)`-box space of a subfactor
planar algebra, both standing for vertices of the principal graph. The number of edges between them
is the dimension of `q P ι(p)`, where `ι` adds a strand (`ShadedPlanar.Operations.edgeDim`). In a
calculus of cups, caps and insertions with a system of vertices it is the dimension of the corner
`ι(p) P q` (`PlanarEmbedding.VertexSystem.count`). The two numbers agree, for the planar algebra of
every calculus and for the calculus of every subfactor planar algebra.

## Main results

* `Published.Links.EdgeCount.count_eq_edgeDim`: from a calculus to a subfactor planar algebra.
* `Published.Links.EdgeCount.count_eq_edgeDim_of_isSubfactor`: from a subfactor planar algebra to a
  calculus.
-/

universe u

namespace Published.Links.EdgeCount

open SharedLemmas.PresentedBoxes Module PlanarEmbedding PlanarEmbedding.SubfactorCalculus ShadedPlanar

variable {W : Bool → Type u} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)]
  {K : SubfactorCalculus W}

/-- An isomorphism of box spaces that respects products carries the space whose dimension counts the
edges to a corner. -/
theorem edgeDim_eq_finrank_corner {P : Colour → Type*} [∀ c, AddCommGroup (P c)]
    [∀ c, Module ℂ (P c)] {O : Operations P} {n : ℕ} (e : P (false, n + 1) ≃ₗ[ℂ] K.EndBox (n + 1))
    (he : ∀ x y, e (O.mul x y) = e x * e y) (p : P (false, n)) (q : P (false, n + 1)) :
    O.edgeDim p q = finrank ℂ (corner (e q) (e (O.incl p))) := by
  rw [Operations.edgeDim, ← LinearEquiv.finrank_map_eq e, Submodule.map_span]
  have h : e '' {z | ∃ x, O.mul (O.mul q x) (O.incl p) = z} =
      (corner (e q) (e (O.incl p)) : Set (K.EndBox (n + 1))) := by
    ext y
    rw [SetLike.mem_coe, mem_corner, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨e x, by rw [he, he]⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨x, rfl⟩ := e.surjective x
      exact ⟨_, ⟨x, rfl⟩, by rw [he, he]⟩
  rw [show e.toLinearMap '' {z | ∃ x, O.mul (O.mul q x) (O.incl p) = z} = _ from h,
    Submodule.span_eq]

/-- **From a calculus to a planar algebra.** The number of edges
`PlanarEmbedding.VertexSystem.count` between two vertices of a calculus is the number of edges
`ShadedPlanar.Operations.edgeDim` between the same projections in the subfactor planar algebra of
the calculus. -/
theorem count_eq_edgeDim {V : ℕ → Type*} (S : VertexSystem K V) {n : ℕ} (a : V n) (b : V (n + 1)) :
    S.count a b = (operations K).edgeDim (m := n) ((boxesEquiv K n).symm (S.rep n a))
      ((boxesEquiv K (n + 1)).symm (S.rep (n + 1) b)) := by
  rw [edgeDim_eq_finrank_corner (boxesEquiv K (n + 1)) (boxesEquiv_mul K), boxesEquiv_incl,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact finrank_corner_comm (EndBox.isStarProjection_addStrand (S.minimal n a).1)
    (S.minimal (n + 1) b).1

/-- **From a planar algebra to a calculus.** The number of edges
`PlanarEmbedding.VertexSystem.count` between two vertices of the calculus of a subfactor planar
algebra is the number of edges `ShadedPlanar.Operations.edgeDim` between the same projections of the
planar algebra. -/
theorem count_eq_edgeDim_of_isSubfactor {P : Colour → Type u} [∀ c, AddCommGroup (P c)]
    [∀ c, Module ℂ (P c)] {O : Operations P} {δ : ℝ} (h : IsSubfactor O δ) {V : ℕ → Type*}
    (S : VertexSystem (subfactorCalculus h) V) {n : ℕ} (a : V n) (b : V (n + 1)) :
    S.count a b = O.edgeDim ((boxEquiv h n).symm (S.rep n a))
      ((boxEquiv h (n + 1)).symm (S.rep (n + 1) b)) := by
  rw [edgeDim_eq_finrank_corner (boxEquiv h (n + 1)) (boxEquiv_mul h), boxEquiv_incl,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact finrank_corner_comm (EndBox.isStarProjection_addStrand (S.minimal n a).1)
    (S.minimal (n + 1) b).1

end Published.Links.EdgeCount
