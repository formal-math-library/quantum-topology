/-
Trees of tori and their vertices.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Fibre
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.Lattice
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# The vertices of a tree of tori

The group of a three-manifold that is cut along tori acts on a tree.  The edges are the lifted
tori.  The group of a vertex is that of a piece, and it is known with its tori, the groups of the
edges at the vertex.

## Main definitions

* `UniversalPairing.IsTorusTree`: the action.
* `UniversalPairing.IsSeifertVertex`: the piece is a Seifert manifold over a large base.
* `UniversalPairing.IsLatticeVertex`: it is hyperbolic of finite volume.
* `UniversalPairing.IsKleinVertex`: it is the twisted line bundle over the Klein bottle.

This file contains auxiliary definitions only.
-/

open Function MulAction LowDimensionalTopology.SeifertBordered Hyperbolic Hyperbolic.HalfSpaceModel

namespace UniversalPairing

/-- A torsion free group acts on a tree without inversions, with finitely many orbits of edges, and
the groups of the edges are free abelian of rank two. -/
structure IsTorusTree (X : Type*) [Group X] {V : Type*} [MulAction X V] (T : SimpleGraph V) :
    Prop where
  isTree : T.IsTree
  smul_adj (g : X) {a b : V} : T.Adj a b → T.Adj (g • a) (g • b)
  smul_ne (g : X) ⦃a b : V⦄ : T.Adj a b → g • a = b → g • b ≠ a
  finite_edges : ∃ s : Finset (V × V), ∀ a b, T.Adj a b → ∃ g : X, (g • a, g • b) ∈ s
  edge {a b : V} : T.Adj a b →
    Nonempty (↥(stabilizer X a ⊓ stabilizer X b) ≃* Multiplicative (ℤ × ℤ))
  torsionFree (g : X) : IsOfFinOrder g → g = 1

variable {X V : Type*} [Group X] [MulAction X V] (T : SimpleGraph V) (v : V)

/-- The group of the vertex `v` is that of a Seifert manifold with boundary over a large base.  The
fibre is `t`, and the boundary tori are the edges at `v`, one for each orbit. -/
def IsSeifertVertex (t : X) : Prop :=
  ∃ (ε : Bool) (g r n : ℕ) (α : Fin r → ℕ) (β : Fin r → ℤ)
    (e : stabilizer X v ≃* BorderedGroup ε g n α β) (a : Fin n → V),
    IsLarge ε g n α ∧ (∀ i, IsCoprime (α i : ℤ) (β i)) ∧ (e.symm fibre : X) = t ∧
    (∀ j, T.Adj v (a j)) ∧
    (∀ j (k : stabilizer X v), (k : X) • a j = a j ↔ e k ∈ peripheralSubgroup j) ∧
    (∀ j j' (k : stabilizer X v), (k : X) • a j = a j' → j = j') ∧
    ∀ w, T.Adj v w → ∃ j, ∃ k : stabilizer X v, (k : X) • a j = w

variable (X) in
/-- The group of the vertex `v` is a lattice in the isometries of hyperbolic space, and the edges
at `v` are its cusps. -/
def IsLatticeVertex : Prop :=
  ∃ (ρ : stabilizer X v →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2))
    (c : V → (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)),
    Injective ρ ∧ IsTorsionFreeLattice ρ.range ∧
    (∀ w, T.Adj v w → ∃ k : stabilizer X v, k ≠ 1 ∧ fixedBoundary (ρ k) = {cuspPoint (c w)}) ∧
    (∀ w, T.Adj v w → ∀ g : stabilizer X v,
      boundaryMap (ρ g) (cuspPoint (c w)) = cuspPoint (c ((g : X) • w))) ∧
    (∀ w w', T.Adj v w → T.Adj v w' → cuspPoint (c w) = cuspPoint (c w') → w = w') ∧
    ∀ H : Subgroup (stabilizer X v), Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
      ∃ w, T.Adj v w ∧ ∀ g ∈ H, (g : X) • w = w

variable (X) in
/-- The vertex `v` has two edges, and an element of its group exchanges them and does not commute
with their group. -/
def IsKleinVertex : Prop :=
  ∃ (k : X) (b : V), k • v = v ∧ T.Adj v b ∧ k • b ≠ b ∧ (∀ c, T.Adj v c → c = b ∨ c = k • b) ∧
    ∃ x : X, x • v = v ∧ x • b = b ∧ x * k ≠ k * x

end UniversalPairing
