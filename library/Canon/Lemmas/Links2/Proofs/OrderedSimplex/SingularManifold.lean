/-
Ordered simplices, links and oriented singular manifolds of the proofs and of the library.
-/
import Canon.Lemmas.SharedLemmasB.Proofs.OrderedComplex
import Canon.Lemmas.Links3.SimplicialComplex.OneSkeleton
import Canon.Published2.OrientedSingularManifold
import Canon.Published3.SimplicialComplex.OneSkeleton

/-!
# Ordered simplices and oriented singular manifolds

The complexes of the proofs have all points of the set `V` as vertices.  With this condition a
`Canon.OrderedSimplicialComplex V` is the same as an `OrderedSimplicialComplex V`, by
`SharedLemmasB.orderedComplexEquiv`.  Under this correspondence the ordered simplices with their
vertices and faces agree, and so do the oriented singular three-manifolds with their signs.  The
vertices and edges of the link of a set agree for every complex.

## Main results

* `Published2.Links.OrderedSimplex.orderedSimplexEquiv`: the ordered simplices, with
  `Published2.Links.OrderedSimplex.vertices_orderedSimplexEquiv` for their vertices and
  `Published2.Links.OrderedSimplex.face_orderedSimplexEquiv` for their faces.
* `Published2.Links.OrderedSimplex.linkVertices_eq`, `Published2.Links.OrderedSimplex.linkGraphIso`:
  the vertices and the 1-skeleton of a link.
* `Published2.Links.OrderedSimplex.orientedSingularManifoldEquiv`: oriented singular manifolds.
-/

namespace Published2.Links.OrderedSimplex

open SharedLemmasB (orderedComplexEquiv)

variable {V : Type*} [DecidableEq V]

section Simplex

variable {K : Canon.OrderedSimplicialComplex V} {n : ℕ}

/-- **Ordered simplices.**  They are the same increasing sequences of vertices. -/
def orderedSimplexEquiv :
    (orderedComplexEquiv.symm K).1.OrderedSimplex n ≃ K.Simplex n :=
  Equiv.subtypeEquivRight fun f => and_congr_right fun _ =>
    ⟨fun ⟨_, hs, hf⟩ => (K.isRelLowerSet_faces hs).2
      (Finset.image_subset_iff.2 fun i _ => hf i) (Finset.univ_nonempty.image f),
    fun h => ⟨_, h, fun i => Finset.mem_image_of_mem f (Finset.mem_univ i)⟩⟩

/-- The set of the vertices of an ordered simplex is the same. -/
theorem vertices_orderedSimplexEquiv (σ : (orderedComplexEquiv.symm K).1.OrderedSimplex n) :
    (orderedSimplexEquiv σ).vertices = Published2.OrderedSimplex.vertices σ :=
  (Finset.map_eq_image ⟨σ.1, Published2.OrderedSimplex.injective σ⟩ Finset.univ).symm

/-- The faces of an ordered simplex are the same. -/
theorem face_orderedSimplexEquiv (σ : (orderedComplexEquiv.symm K).1.OrderedSimplex (n + 1))
    (i : Fin (n + 2)) :
    (orderedSimplexEquiv σ).face i = orderedSimplexEquiv (Published2.OrderedSimplex.face σ i) :=
  rfl

end Simplex

section Link

variable (K : AbstractSimplicialComplex V) (s : Finset V)

/-- **Vertices of links.**  For every complex and every finite set of points. -/
theorem linkVertices_eq : Canon.SimplicialComplex.linkVertices K s =
    (K.toPreAbstractSimplicialComplex.link s).vertices :=
  Set.ext fun _ => PreAbstractSimplicialComplex.mem_vertices_link.symm

/-- **Graphs of links.**  They are the 1-skeletons of the links: the identity of the vertices is an
isomorphism of graphs. -/
def linkGraphIso : Canon.SimplicialComplex.linkGraph K s ≃g
    Published3.SimplicialComplex.oneSkeleton (K.toPreAbstractSimplicialComplex.link s) where
  toEquiv := Equiv.setCongr (linkVertices_eq K s)
  map_rel_iff' {a b} := by
    rw [K.other_linkGraph_adj_iff]
    exact (Published3.SimplicialComplex.oneSkeleton_adj_iff _ _).trans
      (and_congr_left fun _ => Subtype.coe_ne_coe.symm)

end Link

/-- **Oriented singular manifolds.**  On a finite set `V` the ones of the proofs are those of the
library that have all points of `V` as vertices.  The ordered complexes correspond to each other by
`SharedLemmasB.orderedComplexEquiv`, and the signs are the same. -/
def orientedSingularManifoldEquiv [Finite V] :
    {M : OrientedSingularManifold V // ∀ v, {v} ∈ M.faces} ≃ Canon.OrientedSingularManifold V where
  toFun M :=
    { toOrderedSimplicialComplex := orderedComplexEquiv ⟨M.1.toOrderedSimplicialComplex, M.2⟩
      isSingularManifold :=
        (AbstractSimplicialComplex.isSingularManifold_iff_other _).1 M.1.isSingularManifold
      sign σ := M.1.sign (orderedSimplexEquiv.symm σ)
      sign_coherent _ _ i j hne h := M.1.sign_face _ _ j i
        (orderedSimplexEquiv.symm.injective.ne hne.symm)
        (congrArg orderedSimplexEquiv.symm h.symm) }
  invFun M :=
    { val :=
        { toOrderedSimplicialComplex := (orderedComplexEquiv.symm M.toOrderedSimplicialComplex).1
          isSingularManifold :=
            (AbstractSimplicialComplex.isSingularManifold_iff_other _).2 M.isSingularManifold
          sign σ := M.sign (orderedSimplexEquiv σ)
          sign_face _ _ i j hne h := M.sign_coherent _ _ j i
            (orderedSimplexEquiv.injective.ne hne.symm) (congrArg orderedSimplexEquiv h.symm) }
      property := M.singleton_mem }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Corresponding manifolds have the same faces, the same order and the same signs. -/
theorem orientedSingularManifoldEquiv_spec [Finite V]
    (M : {M : OrientedSingularManifold V // ∀ v, {v} ∈ M.faces}) :
    (orientedSingularManifoldEquiv M).faces = M.1.faces ∧
      (orientedSingularManifoldEquiv M).rel = M.1.lt ∧
      ∀ σ : (orientedSingularManifoldEquiv M).Simplex 3,
        (orientedSingularManifoldEquiv M).sign σ = M.1.sign (orderedSimplexEquiv.symm σ) :=
  ⟨rfl, rfl, fun _ => rfl⟩

end Published2.Links.OrderedSimplex
