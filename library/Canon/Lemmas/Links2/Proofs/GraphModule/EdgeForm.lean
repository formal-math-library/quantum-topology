import Canon.Lemmas.Ostrik.EdgeData
import Canon.Published2.GraphModule.EdgeForm

/-!
# The coefficients of a counit on the edges of a graph

The classification of module categories by graphs uses a basis of the edges of a self-adjoint
endofunctor `F` and, for the edge from `i` to `j`, the scalar `capCoeff` by which the counit acts on
this edge and its opposite. It is the value of `Published2.GraphModule.edgeForm`, for the counit as
the cap, on these two edges.

## Main statements

* `Published2.Links.GraphEdgeForm.capCoeff_eq`
-/

universe w v u t

open CategoryTheory CategoryTheory.Semisimple TensorCat.Ostrik

namespace Published2.Links.GraphEdgeForm

variable {k : Type w} [Field k] {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  {F : M ⥤ M} {I : Type t} {L : I → M} [Fintype I] {G : I → I → ℕ}

/-- **The coefficient of the counit on an edge is a value of the edge form.** Let `L` be a finite
family of nonzero objects whose endomorphisms are scalars and let `F` be an endofunctor with an
adjunction to itself and a basis of edges. For all `i` and `j` the coefficient `capCoeff` of the
counit is the edge form of the counit on the edge from `i` to `j` and the edge from `j` to `i`. -/
theorem capCoeff_eq (B : EdgeBasis k F L G)
    (hs : ∀ i (f : L i ⟶ L i), ∃ c : k, f = c • 𝟙 (L i)) (adj : F ⊣ F) (h0 : ∀ i, 𝟙 (L i) ≠ 0)
    (i j : I) : B.capCoeff hs adj i j =
      Published2.GraphModule.edgeForm k adj.counit (B.incl j i) (B.incl i j) := by
  have h : ∃! a : k, a • 𝟙 (L i) = B.incl j i ≫ F.map (B.incl i j) ≫ adj.counit.app (L i) :=
    ⟨_, scalar_smul_id hs i _, fun a ha => (scalar_eq hs (h0 i) ha.symm).symm⟩
  exact (h.choose_spec.2 _ (scalar_smul_id hs i _)).trans (dif_pos h).symm

end Published2.Links.GraphEdgeForm
