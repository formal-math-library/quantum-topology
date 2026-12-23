/-
The tables of edges of the Haagerup pair in the proofs and the official pair of pointed graphs.
-/
import Canon.Analysis.VonNeumannAlgebra.Subfactor.Haagerup
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.Haagerup

/-!
# The Haagerup graphs

The proof that the Haagerup graphs determine a subfactor works with a square of four bipartite
graphs, each given by a table of edges between two classes of vertices.  Two of them,
`SmallIndexSubfactors.haagerupTop` and `SmallIndexSubfactors.haagerupLeft`, are the official graph
`SimpleGraph.haagerupPrincipal` with the vertices numbered otherwise, and the table
`SmallIndexSubfactors.haagerupRes` of the other two is `SimpleGraph.haagerupDual`.

## Main statements

* `Published2.Links.SmallIndexSubfactors.haagerupTop_isomorphic`,
  `Published2.Links.SmallIndexSubfactors.haagerupLeft_isomorphic`.
* `Published2.Links.SmallIndexSubfactors.haagerupRes_isomorphic`.
-/

open SmallIndexSubfactors

namespace Published2.Links.SmallIndexSubfactors

/-- The pointed graph of a table of edges between two classes of vertices: two vertices of one
class are not joined, and the base vertex is chosen freely. -/
def pointedGraph {X Y : Type*} (E : X → Y → Bool) (b : X ⊕ Y) : PointedGraph (X ⊕ Y) where
  adj v w := Sum.elim (fun x => Sum.elim (fun _ => 0) fun y => (E x y).toNat)
    (fun y => Sum.elim (fun x => (E x y).toNat) fun _ => 0) v w
  adj_comm v w := by cases v <;> cases w <;> rfl
  base := b

/-- The new numbers of the vertices of a table with six and four vertices give an isomorphism onto
the official graph if they are all different and keep edges and the base vertex. -/
private theorem isomorphic_of_injective {m n k : ℕ} {G : PointedGraph (Fin m ⊕ Fin n)}
    {H : PointedGraph (Fin k)} (f : Fin m ⊕ Fin n → Fin k) (hk : m + n = k)
    (hf : Function.Injective f) (hb : f G.base = H.base)
    (h : ∀ v w, H.adj (f v) (f w) = G.adj v w) : G.Isomorphic H :=
  ⟨.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by simpa using hk⟩), hb, h⟩

/-- The table `haagerupTop` with the first vertex of the first class as base vertex is the first
graph of the official Haagerup pair. -/
theorem haagerupTop_isomorphic :
    (pointedGraph haagerupTop (.inl 0)).Isomorphic SimpleGraph.haagerupPrincipal :=
  isomorphic_of_injective (Sum.elim ![0, 6, 9, 2, 4, 7] ![1, 3, 5, 8]) rfl (by decide +kernel) rfl
    (by decide +kernel)

/-- The table `haagerupLeft` with the first vertex of the first class as base vertex is the first
graph of the official Haagerup pair. -/
theorem haagerupLeft_isomorphic :
    (pointedGraph haagerupLeft (.inl 0)).Isomorphic SimpleGraph.haagerupPrincipal :=
  isomorphic_of_injective (Sum.elim ![0, 9, 6, 2, 4, 7] ![1, 3, 5, 8]) rfl (by decide +kernel) rfl
    (by decide +kernel)

/-- The table `haagerupRes` with the first vertex of the second class as base vertex is the second
graph of the official Haagerup pair. -/
theorem haagerupRes_isomorphic :
    (pointedGraph haagerupRes (.inr 0)).Isomorphic SimpleGraph.haagerupDual :=
  isomorphic_of_injective (Sum.elim ![1, 3, 6, 7] ![0, 2, 4, 5]) rfl (by decide +kernel) rfl
    (by decide +kernel)

end Published2.Links.SmallIndexSubfactors
