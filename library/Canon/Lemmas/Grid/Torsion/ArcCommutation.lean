/-
The weighted counts of rectangles on the associated graded complexes of two diagrams related by
a commutation.
-/
import Canon.Lemmas.Grid.Torsion.WeightedPentagon
import Canon.Lemmas.Grid.Torsion.Collapse

/-!
# Weighted counts and commutations

Let `G'` be the grid diagram `G` with two adjacent columns `i`, `j` exchanged.  The pentagon map
of the associated graded complexes over the field with two elements carries the count weighted
by a cell outside the two columns to the same count of `G'`, up to the commutator of the
differentials with the pentagons weighted by that cell.

## Main results

* `Grid.Diagram.commPent_cellOp`: this identity, for functions on the cells that vanish on the
  two columns.
* `Grid.Diagram.commPent_weight_comp_mulVar`: the weighted pentagons commute with the variables
  as the pentagon map does.
-/

open Finset MonomialGenerators

namespace Grid

namespace Diagram

variable {n : ℕ} {G G' : Diagram n} {i j : Fin n}

/-- Without blocked `O`s the pentagons weighted by one are those of the pentagon map of the
associated graded complexes. -/
theorem commPent_univ_eq_pentWeight (ra : Fin n) (S : EmptyRectB n → ℤˣ) :
    G.commPent (ZMod 2) S univ i j ra =
      relabelVar (ZMod 2) (Equiv.swap i j) ∘ₗ G.pentWeight ∅ i j ra (fun _ => 1) := by
  have h1 : ∀ z : ℤˣ, (((z : ℤ) : ZMod 2)) = 1 := fun z => by
    rcases Int.units_eq_one_or z with rfl | rfl <;> simp
  have hw : (fun r : EmptyRectB n => ((-(sideSign j r.rect * ((S r : ℤˣ) : ℤ)) : ℤ) : ZMod 2)) =
      fun r : EmptyRectB n => (1 : ZMod 2) * G.oAvoid ∅ (pentChain j i ra r.rect) := by
    funext r
    rw [Int.cast_neg, Int.cast_mul, h1, CharTwo.neg_eq, oAvoid,
      if_pos fun k hk => absurd hk (Finset.notMem_empty k)]
    unfold sideSign
    split_ifs <;> simp
  unfold commPent pentOp pentWeight markOp
  rw [hw]

/-- The weighted pentagons, followed by the exchange of the variables, commute with the variables
as the pentagon map does. -/
theorem commPent_weight_comp_mulVar (ra l : Fin n) (w : EmptyRectB n → ZMod 2) :
    (relabelVar (ZMod 2) (Equiv.swap i j) ∘ₗ G.pentWeight ∅ i j ra w) ∘ₗ
        mulVar (ZMod 2) (Equiv.Perm (Fin n)) (Equiv.swap i j l) =
      mulVar (ZMod 2) (Equiv.Perm (Fin n)) l ∘ₗ
        (relabelVar (ZMod 2) (Equiv.swap i j) ∘ₗ G.pentWeight ∅ i j ra w) :=
  relabelVar_comp_comp_mulVar (Equiv.swap i j)
    (fun l => G.mulVar_comp_weightedChainOp _ _ _ _ l) l

/-- **A commutation and the weighted counts.**  For a function on the cells that vanishes on the
two exchanged columns, the pentagon map intertwines the weighted counts up to the commutator of
the differentials with the weighted pentagons. -/
theorem commPent_cellOp (hij : (i : ℕ) + 1 = j) (hO : G'.O = G.O * Equiv.swap i j)
    (hX : G'.X = G.X * Equiv.swap i j) (ra : Fin n) {c : Fin n × Fin n → ZMod 2}
    (hi : ∀ b, c (i, b) = 0) (hj : ∀ b, c (j, b) = 0) (S : EmptyRectB n → ℤˣ) (z : Gens n) :
    G'.cellOp ∅ c (G.commPent (ZMod 2) S univ i j ra z) +
        G.commPent (ZMod 2) S univ i j ra (G.cellOp ∅ c z) +
      (G'.countOp (ZMod 2) ∅ 0 ((relabelVar (ZMod 2) (Equiv.swap i j) ∘ₗ
          G.pentWeight ∅ i j ra (fun r => chainWeight c r.rect.chain)) z) +
        (relabelVar (ZMod 2) (Equiv.swap i j) ∘ₗ
          G.pentWeight ∅ i j ra (fun r => chainWeight c r.rect.chain))
            (G.countOp (ZMod 2) ∅ 0 z)) = 0 := by
  have hn : 2 ≤ n := by have := i.isLt; have := j.isLt; omega
  have hzero : ∀ k : Fin n, (∀ b, c (k, b) = 0) →
      chainWeight c (vAnnulus k (finRotate n k)) = 0 := fun k hk => by
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases hp : p.1 = k
    · obtain ⟨a, b⟩ := p
      obtain rfl : a = k := hp
      simp [hk b]
    · simp only [vAnnulus, inArc_finRotate_iff hn, hp, if_false, Int.cast_zero, mul_zero]
  have h := LinearMap.congr_fun (G.pentWeight_cellOp ∅ hij ra c) z
  rw [hzero i hi, hzero j hj, add_zero, zero_smul] at h
  have h' := congrArg (relabelVar (ZMod 2) (Equiv.swap i j)) h
  have hrr : ∀ u, relabelVar (ZMod 2) (Equiv.swap i j)
      (relabelVar (ZMod 2) (Equiv.swap i j) u) = u := relabelVar_swap_apply_apply i j
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply, map_add,
    map_zero] at h'
  simp only [← blockedBoundary_one_eq_countOp, G'.blockedBoundary_one_eq_markOp,
    commPent_univ_eq_pentWeight, cellOp, markOp_of_mul_swap hO hX, Finset.map_empty,
    LinearMap.comp_apply, hrr] at h' ⊢
  exact h'

end Diagram

end Grid
