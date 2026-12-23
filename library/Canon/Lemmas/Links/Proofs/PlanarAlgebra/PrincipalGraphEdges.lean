import Canon.Lemmas.SharedLemmas.PresentationOperations.Operations
import Canon.Lemmas.Links.Proofs.PlanarAlgebra.JonesProjection
import Canon.Lemmas.PlanarAlgebra.Embedding.GraphVertices

/-!
# The edges of the principal graph

`ShadedPlanar.Operations.upEdges` is the number of edges from a vertex of the principal graph of a
subfactor planar algebra up to another one. In a calculus of cups, caps and insertions the vertices
are listed by a system of vertices, a choice of one projection for each, and
`PlanarEmbedding.VertexSystem.upCount` counts the edges between them.

A planar algebra and a calculus have the same boxes when the algebras `P (+, n)` are the algebras of
boxes of the calculus (`Published.Links.PrincipalGraphEdges.IsBoxEquiv`). This is so for every
calculus and its planar algebra, and for every subfactor planar algebra and its calculus. Then every
system of vertices lists the vertices of the principal graph, each once, and the two numbers of edges
agree.

## Main results

* `Published.Links.PrincipalGraphEdges.IsBoxEquiv.bijective_vertex`: the vertices of a system are
  those of the principal graph.
* `Published.Links.PrincipalGraphEdges.IsBoxEquiv.upCount_eq`: the numbers of edges agree.
* `Published.Links.PrincipalGraphEdges.isBoxEquiv_boxesEquiv`: the planar algebra of a calculus.
* `Published.Links.PrincipalGraphEdges.isBoxEquiv_boxEquiv`: the calculus of a planar algebra.
-/

universe u v

open PlanarEmbedding PlanarEmbedding.SubfactorCalculus Module
open ShadedPlanar (Colour Operations IsSubfactor)

namespace Published.Links.PrincipalGraphEdges

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
  {W : Bool → Type v} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)]

/-- The isomorphisms `b` identify the algebras `P (+, n)` of a planar algebra with the algebras of
boxes of a calculus: they respect products, adjoints, the inclusion of `P (+, n)` in `P (+, n + 1)`
and the ideal of the last Jones projection. -/
structure IsBoxEquiv (O : Operations P) (K : SubfactorCalculus W)
    (b : ∀ n, P (false, n) ≃ₗ[ℂ] K.EndBox n) : Prop where
  /-- The products agree. -/
  mul {n : ℕ} (x y : P (false, n)) : b n (O.mul x y) = b n x * b n y
  /-- The adjoints agree. -/
  star {n : ℕ} (x : P (false, n)) : b n (O.star x) = star (b n x)
  /-- The inclusions agree. -/
  incl {n : ℕ} (x : P (false, n)) : b (n + 1) (O.incl x) = EndBox.addStrand (b n x)
  /-- The ideals agree. -/
  mem_basicIdeal {n : ℕ} (x : P (false, n)) :
    x ∈ O.basicIdeal n ↔ EndBox.val (b n x) ∈ K.through n

/-- The number of edges between two vertices of the principal graph can be computed with any
projections that represent them. -/
theorem upEdges_vertexMk {O : Operations P} {δ : ℝ} (h : IsSubfactor O δ) {n : ℕ} (p : P (false, n))
    (hp : O.IsMinimalProjection p ∧ p ∉ O.basicIdeal n) (q : P (false, n + 1))
    (hq : O.IsMinimalProjection q ∧ q ∉ O.basicIdeal (n + 1)) :
    O.upEdges (O.vertexMk p hp) (O.vertexMk q hq) = O.edgeDim p q := by
  have h₀ : O.upEdges (O.vertexMk q hq) (O.vertexMk p hp) = 0 :=
    dif_neg (show n ≠ n + 1 + 1 by omega)
  rw [← adj_vertexMk (graphVertexSystem h) (graphVertexSystem_rep h) p hp q hq]
  exact (congrArg (_ + ·) h₀).symm

namespace IsBoxEquiv

variable {O : Operations P} {K : SubfactorCalculus W} {b : ∀ n, P (false, n) ≃ₗ[ℂ] K.EndBox n}
  (hb : IsBoxEquiv O K b)

include hb

/-- The projections agree. -/
theorem isProjection_iff {n : ℕ} (p : P (false, n)) :
    O.IsProjection p ↔ IsStarProjection (b n p) := by
  rw [Operations.IsProjection, isStarProjection_iff', ← hb.star, ← hb.mul,
    (b n).injective.eq_iff, (b n).injective.eq_iff, and_comm]

/-- The minimal projections agree. -/
theorem isMinimalProjection_iff {n : ℕ} (p : P (false, n)) :
    O.IsMinimalProjection p ↔ IsMinimalProj (b n p) := by
  rw [(EndBox.isPosTrace n).isMinimalProj_iff, Operations.IsMinimalProjection, hb.isProjection_iff,
    (b n).surjective.forall]
  simp only [← hb.isProjection_iff, ← hb.mul, (b n).injective.eq_iff, ne_eq, map_eq_zero_iff _
    (b n).injective]

/-- The equivalences of projections agree. -/
theorem mvNEquiv_iff {n : ℕ} (p q : P (false, n)) :
    O.MvNEquiv p q ↔ ProjEquiv (b n p) (b n q) := by
  rw [Operations.MvNEquiv, ProjEquiv, (b n).surjective.exists]
  simp only [← hb.star, ← hb.mul, (b n).injective.eq_iff]

/-- The numbers of edges between two projections agree. -/
theorem edgeDim_eq {n : ℕ} (p : P (false, n)) (q : P (false, n + 1)) :
    O.edgeDim p q = finrank ℂ (corner (b (n + 1) q) (EndBox.addStrand (b n p))) := by
  rw [Operations.edgeDim, ← LinearEquiv.finrank_map_eq (b (n + 1)), Submodule.map_span]
  suffices e : (b (n + 1)).toLinearMap '' {z | ∃ x, O.mul (O.mul q x) (O.incl p) = z} =
      corner (b (n + 1) q) (EndBox.addStrand (b n p)) by
    rw [e, Submodule.span_eq]
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq, SetLike.mem_coe, mem_corner,
    (b (n + 1)).surjective.exists, ← hb.incl, ← hb.mul, exists_exists_eq_and, LinearEquiv.coe_coe]

variable {Vtx : ℕ → Type*} (S : VertexSystem K Vtx)

/-- The projections of a system of vertices are minimal and outside the ideals of the last Jones
projections. -/
theorem symm_rep {n : ℕ} (a : Vtx n) : O.IsMinimalProjection ((b n).symm (S.rep n a)) ∧
    (b n).symm (S.rep n a) ∉ O.basicIdeal n := by
  rw [hb.isMinimalProjection_iff, hb.mem_basicIdeal, LinearEquiv.apply_symm_apply]
  exact ⟨S.minimal n a, S.not_mem n a⟩

/-- The vertex of the principal graph that a member of a system of vertices represents: the class
of its projection. -/
def vertex (v : Σ n, Vtx n) : O.GraphVertex :=
  O.vertexMk ((b v.1).symm (S.rep v.1 v.2)) (hb.symm_rep S v.2)

variable {δ : ℝ} (h : IsSubfactor O δ)

include h

/-- **The vertices of the principal graph.** Every vertex of the principal graph of a subfactor
planar algebra is represented by exactly one member of a system of vertices. -/
theorem bijective_vertex : Function.Bijective (hb.vertex S) := by
  constructor
  · rintro ⟨n, a⟩ ⟨m, a'⟩ he
    obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.1 he
    have := (equivalence_mvNEquiv h n).quot_mk_eq_iff _ _ |>.1 (eq_of_heq he)
    rw [hb.mvNEquiv_iff, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at this
    rw [S.inj n a a' this]
  · rintro ⟨n, v⟩
    obtain ⟨p, rfl⟩ := Quot.exists_rep v
    obtain ⟨a, ha⟩ := S.exhaust n (b n p.1) ((hb.isMinimalProjection_iff _).1 p.2.1)
      fun hp => p.2.2 ((hb.mem_basicIdeal _).2 hp)
    refine ⟨⟨n, a⟩, congrArg (Sigma.mk n) (Quot.sound ?_)⟩
    rw [hb.mvNEquiv_iff, LinearEquiv.apply_symm_apply]
    exact ha.symm

/-- **The edges of the principal graph.** For a system of vertices
`PlanarEmbedding.VertexSystem.upCount` is the number of edges `ShadedPlanar.Operations.upEdges` from
one vertex of the principal graph up to another one. -/
theorem upCount_eq (v w : Σ n, Vtx n) :
    S.upCount v w = O.upEdges (hb.vertex S v) (hb.vertex S w) := by
  obtain ⟨n, a⟩ := v
  obtain ⟨m, c⟩ := w
  by_cases hm : m = n + 1
  · subst hm
    rw [S.upCount_up, vertex, vertex, upEdges_vertexMk h, hb.edgeDim_eq,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, VertexSystem.count]
    exact finrank_corner_comm (EndBox.isStarProjection_addStrand (S.minimal n a).1)
      (S.minimal (n + 1) c).1
  · rw [S.upCount_eq_zero hm]
    exact by_contra fun h₀ => hm (O.upEdges_ne_zero (Ne.symm h₀))

/-- The number of edges that join two vertices of the principal graph
`ShadedPlanar.Operations.principalGraph` is the number of edges of the system from the first one up
to the second one or from the second one up to the first one. -/
theorem adj_principalGraph (v w : Σ n, Vtx n) :
    (Operations.principalGraph h).1.adj (hb.vertex S v) (hb.vertex S w) =
      S.upCount v w + S.upCount w v := by
  rw [hb.upCount_eq S h, hb.upCount_eq S h]
  rfl

end IsBoxEquiv

/-- Every subfactor planar algebra has the same boxes as its calculus. -/
theorem isBoxEquiv_boxEquiv {O : Operations P} {δ : ℝ} (h : IsSubfactor O δ) :
    IsBoxEquiv O (subfactorCalculus h) (boxEquiv h) where
  mul := boxEquiv_mul h
  star := boxEquiv_star h
  incl := boxEquiv_incl
  mem_basicIdeal x := mem_basicIdeal_iff_val h x

open SharedLemmas.PresentedBoxes in
/-- Every calculus has the same boxes as its planar algebra, which is a subfactor planar algebra by
`SharedLemmas.PresentedBoxes.isSubfactor_operations`. -/
theorem isBoxEquiv_boxesEquiv (K : SubfactorCalculus W) :
    IsBoxEquiv (operations K) K (boxesEquiv K) where
  mul := boxesEquiv_mul K
  star := boxesEquiv_star K
  incl := boxesEquiv_incl K
  mem_basicIdeal x := JonesProjection.IsDrawnIn.mem_basicIdeal_iff
    (K := K.toSliceCalculus) (e := fun _ => LinearEquiv.refl ℂ _) (fun _ _ => rfl) K.δ_pos.ne' x

end Published.Links.PrincipalGraphEdges
