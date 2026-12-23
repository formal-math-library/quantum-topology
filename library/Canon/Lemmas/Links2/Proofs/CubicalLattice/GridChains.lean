import Canon.Other.Proofs.Lemmas.Topology.GridChains
import Canon.Published2.CubicalLattice

/-!
# Edges, squares and dual squares of the cubic lattice

In the proofs an edge of the lattice `ℤ³` is its lower end with its axis; in the official cubical
lattice `Published2.CubicalLattice` it is a cube that extends in one direction.  Under this
identification the sum of a function on edges around a square is its official coboundary, and the
boundary of the dual square of an edge, and so of any chain of dual squares, is the official
boundary of the dual chain.

## Main results

* `Published2.Links.CubicalLattice.squareSum_eq_coboundary`: the sum around a square.
* `Published2.Links.CubicalLattice.mapDomain_dualBoundary`: the boundary of a dual square.
* `Published2.Links.CubicalLattice.mapDomain_dualCycle`: the boundary of a chain of dual squares.
-/

namespace Published2.Links.CubicalLattice

open Canon.GridChains (Edge squareSum squareSum_swap step dualCycle)

/-- An edge of the proofs as a cube of the official lattice. -/
def edgeCube (e : Edge) : (Fin 3 → ℤ) × Finset (Fin 3) := (e.1, {e.2})

/-- Different edges are different cubes. -/
theorem edgeCube_injective : Function.Injective edgeCube :=
  Function.injective_id.prodMap Finset.singleton_injective

/-- The edges are the cubes of dimension one. -/
theorem exists_edgeCube_eq_iff (Q : (Fin 3 → ℤ) × Finset (Fin 3)) :
    (∃ e, edgeCube e = Q) ↔ Q.2.card = 1 := by
  rw [Finset.card_eq_one]
  exact ⟨fun ⟨e, he⟩ => ⟨e.2, he ▸ rfl⟩, fun ⟨i, hi⟩ => ⟨(Q.1, i), Prod.ext rfl hi.symm⟩⟩

/-- The two directions of a square: their signs and the remaining directions. -/
private theorem pair_facts {i j : Fin 3} (h : i < j) :
    (Finset.filter (· < i) {i, j} = ∅ ∧ Finset.filter (· < j) {i, j} = {i}) ∧
      ({i, j} : Finset (Fin 3)).erase i = {j} ∧ ({i, j} : Finset (Fin 3)).erase j = {i} := by
  revert i j
  decide

/-- **The sum around a square is the coboundary**: the sum of the values of a cochain `f` on the
edges of the square at `v`, turning from the axis `i` to the axis `j`, is the value of the official
coboundary of `f` at this square if `i < j`, and its negative if `j < i`. -/
theorem squareSum_eq_coboundary {A : Type*} [AddCommGroup A]
    (f : (Fin 3 → ℤ) × Finset (Fin 3) → A) (v : Fin 3 → ℤ) (i j : Fin 3) :
    (i < j → squareSum (fun e => f (edgeCube e)) v i j =
      Published2.CubicalLattice.coboundary f (v, {i, j})) ∧
    (j < i → squareSum (fun e => f (edgeCube e)) v i j =
      -Published2.CubicalLattice.coboundary f (v, {i, j})) := by
  have key : ∀ i j : Fin 3, i < j → squareSum (fun e => f (edgeCube e)) v i j =
      Published2.CubicalLattice.coboundary f (v, {i, j}) := by
    intro i j h
    obtain ⟨⟨hi, hj⟩, ei, ej⟩ := pair_facts h
    rw [Published2.CubicalLattice.coboundary, Finset.sum_pair h.ne]
    simp only [hi, hj, ei, ej, squareSum, edgeCube, step, Finset.card_empty, Finset.card_singleton,
      pow_zero, pow_one, one_smul, neg_smul]
    abel
  exact ⟨key i j, fun h => by rw [squareSum_swap, key j i h, Finset.pair_comm]⟩

/-- The official boundary of a square. -/
private theorem boundary_square {i j : Fin 3} (h : i < j) (p : Fin 3 → ℤ) (r : ℤ) :
    Published2.CubicalLattice.boundary ℤ (Finsupp.single (p, {i, j}) r) =
      r • (Finsupp.single (edgeCube (p + step i, j)) 1 - Finsupp.single (edgeCube (p, j)) 1 -
        (Finsupp.single (edgeCube (p + step j, i)) 1 - Finsupp.single (edgeCube (p, i)) 1)) := by
  obtain ⟨⟨hi, hj⟩, ei, ej⟩ := pair_facts h
  rw [Published2.CubicalLattice.boundary, Finsupp.linearCombination_single, Finset.sum_pair h.ne]
  simp only [hi, hj, ei, ej, edgeCube, step, Finset.card_empty, Finset.card_singleton, pow_zero,
    pow_one, one_smul, neg_smul, ← sub_eq_add_neg]

/-- The official dual of an edge is the square in the two other directions. -/
private theorem dual_edge (v : Fin 3 → ℤ) (i : Fin 3) :
    Published2.CubicalLattice.dual ℤ (Finsupp.single (edgeCube (v, i)) 1) =
      Finsupp.single (v - step (i + 1) - step (i + 2), {i}ᶜ) ((-1) ^ (i : ℕ)) := by
  have hc : ((({i} : Finset (Fin 3)) ×ˢ ({i} : Finset (Fin 3))ᶜ).filter fun x => x.2 < x.1).card =
      (i : ℕ) := by
    revert i
    decide
  rw [Published2.CubicalLattice.dual, Finsupp.linearCombination_single, one_smul, edgeCube, hc]
  congr 2
  funext l
  fin_cases i <;> fin_cases l <;> simp [step]

/-- The official boundary of the square in the directions other than `i`, with the sign of the
dual of an edge. -/
private theorem boundary_compl (p : Fin 3 → ℤ) (i : Fin 3) :
    Published2.CubicalLattice.boundary ℤ (Finsupp.single (p, {i}ᶜ) ((-1) ^ (i : ℕ))) =
      Finsupp.single (edgeCube (p + step (i + 1), i + 2)) 1 -
        Finsupp.single (edgeCube (p, i + 2)) 1 -
        (Finsupp.single (edgeCube (p + step (i + 2), i + 1)) 1 -
          Finsupp.single (edgeCube (p, i + 1)) 1) := by
  have hc : ({i}ᶜ : Finset (Fin 3)) = {i + 1, i + 2} ∧
      (i + 1 < i + 2 ∧ (-1 : ℤ) ^ (i : ℕ) = 1 ∨ i + 2 < i + 1 ∧ (-1 : ℤ) ^ (i : ℕ) = -1) := by
    revert i
    decide
  obtain ⟨hc, ⟨h, hs⟩ | ⟨h, hs⟩⟩ := hc
  · rw [hc, boundary_square h, hs, one_smul]
  · rw [hc, Finset.pair_comm, boundary_square h, hs, neg_one_smul, neg_sub]

/-- **The boundary of a dual square** is the official boundary of the dual of the edge. -/
theorem mapDomain_dualBoundary (e : Edge) :
    Finsupp.mapDomain edgeCube (Canon.GridChains.dualBoundary e) =
      Published2.CubicalLattice.dualBoundary ℤ (Finsupp.single (edgeCube e) 1) := by
  obtain ⟨v, i⟩ := e
  have hsub : ∀ f g : Edge →₀ ℤ, Finsupp.mapDomain edgeCube (f - g) =
      Finsupp.mapDomain edgeCube f - Finsupp.mapDomain edgeCube g := fun f g =>
    map_sub (Finsupp.mapDomain.addMonoidHom edgeCube) f g
  rw [Canon.GridChains.dualBoundary, hsub, hsub, Finsupp.mapDomain_add,
    Published2.CubicalLattice.dualBoundary, LinearMap.comp_apply, dual_edge, boundary_compl]
  simp only [Finsupp.mapDomain_single]
  have h1 : v - step (i + 1) - step (i + 2) + step (i + 1) = v - step (i + 2) := by abel
  have h2 : v - step (i + 1) - step (i + 2) + step (i + 2) = v - step (i + 1) := by abel
  rw [h1, h2]
  abel

/-- **The boundary of a chain of dual squares** is the official boundary of the dual of the chain of
edges. -/
theorem mapDomain_dualCycle (k : Edge →₀ ℤ) :
    Finsupp.mapDomain edgeCube (dualCycle k) =
      Published2.CubicalLattice.dualBoundary ℤ (Finsupp.mapDomain edgeCube k) := by
  induction k using Finsupp.induction_linear with
  | zero => simp [dualCycle]
  | add f g hf hg =>
    rw [dualCycle, Finsupp.sum_add_index' (by simp) (by simp [add_smul]), Finsupp.mapDomain_add,
      ← dualCycle, ← dualCycle, hf, hg, Finsupp.mapDomain_add, map_add]
  | single e n =>
    rw [dualCycle, Finsupp.sum_single_index (by simp), Finsupp.mapDomain_smul,
      mapDomain_dualBoundary, Finsupp.mapDomain_single, ← map_smul, Finsupp.smul_single', mul_one]

end Published2.Links.CubicalLattice
