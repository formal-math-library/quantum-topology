import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Setoid.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Words of letters over a row of sites

A word of letters over a row of sites builds a layered multigraph: every site carries a vertex,
all sites start on one vertex, and a letter adds an edge between the vertices of two sites
(`Letter.edge`), or puts a site on a new vertex joined to the old one (`Letter.lift`) or not
joined to it (`Letter.cut`).

The same word acts on the partitions of the sites: an edge merges two blocks, a new vertex takes
its site out of its block. `Graph.Transfer.wordValue` is the resulting value with two
parameters: `c` for every block that is left behind by all its sites and `d` for every edge that
joins two sites of one block, and a pair of weights for every edge, for its presence and its
absence.

* `Graph.Transfer.Letter`, `Graph.Transfer.merge`, `Graph.Transfer.detach`,
  `Graph.Transfer.IsAlone`, `Graph.Transfer.wordValue`: the letters and their value.
* `Graph.Transfer.edgesFrom`, `Graph.Transfer.wordEdges`, `Graph.Transfer.wordVertices`: the
  multigraph of a word.
-/

namespace Graph

namespace Transfer

variable {σ ι K : Type*}

/-- A letter of a word that builds a layered multigraph over a row of sites of type `σ`; every
site carries a vertex at each moment. -/
inductive Letter (σ ι : Type*)
  /-- An edge with the label `x` between the present vertices of the sites `i` and `j`. -/
  | edge (i j : σ) (x : ι)
  /-- A new vertex over the site `i`, joined to the old one by an edge with the label `x`. -/
  | lift (i : σ) (x : ι)
  /-- A new vertex over the site `i`, not joined to the old one. -/
  | cut (i : σ)

/-- The partition in which the blocks of `i` and `j` are merged. -/
def merge (P : Setoid σ) (i j : σ) : Setoid σ where
  r a b := P a b ∨ (P a i ∧ P j b) ∨ (P a j ∧ P i b)
  iseqv := by
    refine ⟨fun a => Or.inl (P.refl a), ?_, ?_⟩
    · rintro a b (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl (P.symm h)
      · exact Or.inr (Or.inr ⟨P.symm h2, P.symm h1⟩)
      · exact Or.inr (Or.inl ⟨P.symm h2, P.symm h1⟩)
    · rintro a b e (h | ⟨h1, h2⟩ | ⟨h1, h2⟩) (h' | ⟨h1', h2'⟩ | ⟨h1', h2'⟩)
      · exact Or.inl (P.trans h h')
      · exact Or.inr (Or.inl ⟨P.trans h h1', h2'⟩)
      · exact Or.inr (Or.inr ⟨P.trans h h1', h2'⟩)
      · exact Or.inr (Or.inl ⟨h1, P.trans h2 h'⟩)
      · exact Or.inr (Or.inl ⟨h1, h2'⟩)
      · exact Or.inl (P.trans h1 h2')
      · exact Or.inr (Or.inr ⟨h1, P.trans h2 h'⟩)
      · exact Or.inl (P.trans h1 h2')
      · exact Or.inr (Or.inr ⟨h1, h2'⟩)

/-- The partition in which `i` is taken out of its block and left alone. -/
def detach (P : Setoid σ) (i : σ) : Setoid σ where
  r a b := a = b ∨ (a ≠ i ∧ b ≠ i ∧ P a b)
  iseqv := by
    refine ⟨fun a => Or.inl rfl, ?_, ?_⟩
    · rintro a b (h | ⟨h1, h2, h3⟩)
      · exact Or.inl h.symm
      · exact Or.inr ⟨h2, h1, P.symm h3⟩
    · rintro a b e (h | ⟨h1, h2, h3⟩) (h' | ⟨h1', h2', h3'⟩)
      · exact Or.inl (h.trans h')
      · exact Or.inr ⟨h ▸ h1', h2', h ▸ h3'⟩
      · exact Or.inr ⟨h1, h' ▸ h2, h' ▸ h3⟩
      · exact Or.inr ⟨h1, h2', P.trans h3 h3'⟩

/-- The site `i` is a block of the partition by itself. -/
def IsAlone (P : Setoid σ) (i : σ) : Prop :=
  ∀ a, P a i → a = i

/-- Two sites lie in one block after merging the blocks of `i` and `j` when they did before,
or one lay in the block of `i` and the other in that of `j`. -/
theorem merge_apply (P : Setoid σ) (i j a b : σ) :
    merge P i j a b ↔ P a b ∨ (P a i ∧ P j b) ∨ (P a j ∧ P i b) :=
  Iff.rfl

/-- Two sites lie in one block after `i` is taken out when they are equal, or both differ from
`i` and lay in one block before. -/
theorem detach_apply (P : Setoid σ) (i a b : σ) :
    detach P i a b ↔ a = b ∨ (a ≠ i ∧ b ≠ i ∧ P a b) :=
  Iff.rfl

open Classical in
/-- The value of a word of letters on a partition of the sites, by recursion on the word, the
first letter first. An edge is present with the first weight of its label and absent with the
second; a present edge between two sites of one block gives a factor `d`, a site that leaves
its block while alone in it gives a factor `c`, and the empty word gives `c` to the number of
blocks minus one. -/
noncomputable def wordValue [CommSemiring K] (c d : K) (wt : ι → K × K) :
    List (Letter σ ι) → Setoid σ → K
  | [], P => c ^ (Nat.card (Quotient P) - 1)
  | .edge i j x :: w, P =>
      (wt x).2 * wordValue c d wt w P +
        (wt x).1 * ((if P i j then d else 1) * wordValue c d wt w (merge P i j))
  | .lift i x :: w, P =>
      (wt x).2 * ((if IsAlone P i then c else 1) * wordValue c d wt w (detach P i)) +
        (wt x).1 * wordValue c d wt w P
  | .cut i :: w, P => (if IsAlone P i then c else 1) * wordValue c d wt w (detach P i)

/-- The value of the empty word counts the classes. -/
theorem wordValue_nil [CommSemiring K] (c d : K) (wt : ι → K × K) (P : Setoid σ) :
    wordValue c d wt ([] : List (Letter σ ι)) P = c ^ (Nat.card (Quotient P) - 1) := by
  rw [wordValue]

/-- The number of vertices that a word adds. -/
def newVertices : List (Letter σ ι) → ℕ
  | [] => 0
  | .edge _ _ _ :: w => newVertices w
  | .lift _ _ :: w => newVertices w + 1
  | .cut _ :: w => newVertices w + 1

/-- The empty word makes no new vertex. -/
theorem newVertices_nil : newVertices ([] : List (Letter σ ι)) = 0 := by
  rw [newVertices]

/-- The edges that a word adds, with their labels, when `N` vertices `0, …, N - 1` are there and
the site `s` is on the vertex `f s`: a new vertex gets the next number. -/
def edgesFrom [DecidableEq σ] : List (Letter σ ι) → ℕ → (σ → ℕ) → List (ℕ × ℕ × ι)
  | [], _, _ => []
  | .edge i j x :: w, N, f => (f i, f j, x) :: edgesFrom w N f
  | .lift i x :: w, N, f => (f i, N, x) :: edgesFrom w (N + 1) (Function.update f i N)
  | .cut i :: w, N, f => edgesFrom w (N + 1) (Function.update f i N)

/-- The empty word has no edges. -/
theorem edgesFrom_nil [DecidableEq σ] (N : ℕ) (f : σ → ℕ) :
    edgesFrom ([] : List (Letter σ ι)) N f = [] := by
  rw [edgesFrom]

/-- The number of vertices of the multigraph of a word: all sites start on one vertex. -/
def wordVertices (w : List (Letter σ ι)) : ℕ :=
  newVertices w + 1

/-- The edges of the multigraph of a word, with their labels: all sites start on the
vertex `0`. -/
def wordEdges [DecidableEq σ] (w : List (Letter σ ι)) : List (ℕ × ℕ × ι) :=
  edgesFrom w 1 fun _ => 0

end Transfer

end Graph
