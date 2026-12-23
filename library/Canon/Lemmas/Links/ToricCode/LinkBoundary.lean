import Canon.CombinatorialMap.Homology
import Canon.Lemmas.CombinatorialMap.Homology
import Canon.Published.ToricCode.MinimalChain
import Canon.Published.ToricCode.TorusLattice

/-!
# Boundaries on the two lattices of the toric code

The boundary modulo 2 of a chain of links of a quiver is computed site by site. On the square
lattice on the torus it is the boundary map of the combinatorial map `CombinatorialMapB.squareTorus
L`, on the dual lattice that of its dual.

## Main results

* `Published.ToricCode.linkBoundary_apply`: the value of a boundary at a site.
* `Published.ToricCode.linkBoundary_torusLattice`,
  `Published.ToricCode.linkBoundary_dualTorusLattice`: the boundary maps of the two lattices.
-/

namespace Published.ToricCode

open CombinatorialMapB

section Quiver

variable (Q : SourceTargetQuiver) [Fintype Q.I₁] [DecidableEq Q.I₀]

/-- The value of a boundary at a site is the number of ends of links of the chain there. -/
theorem linkBoundary_apply (c : Q.I₁ → ZMod 2) (x : Q.I₀) :
    linkBoundary Q c x =
      ∑ e, c e * ((if Q.s e = x then 1 else 0) + if Q.t e = x then 1 else 0) := by
  simp [linkBoundary, Fintype.linearCombination_apply, Pi.single_apply, eq_comm, mul_add]

end Quiver

/-- A boundary consists of an even number of sites. -/
theorem sum_linkBoundary (Q : SourceTargetQuiver) [Fintype Q.I₀] [Fintype Q.I₁] [DecidableEq Q.I₀]
    (c : Q.I₁ → ZMod 2) : ∑ x, linkBoundary Q c x = 0 := by
  simp_rw [linkBoundary_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  simp [CharTwo.add_self_eq_zero]

/-- A chain of links has at most twice as many boundary sites as links. -/
theorem card_linkBoundary_le {Q : SourceTargetQuiver} [Fintype Q.I₀] [Fintype Q.I₁]
    [DecidableEq Q.I₀] (c : Q.I₁ → ZMod 2) :
    (Finset.univ.filter fun x => linkBoundary Q c x = 1).card ≤
      2 * (Finset.univ.filter fun e => c e = 1).card := by
  have h : (Finset.univ.filter fun x => linkBoundary Q c x = 1) ⊆
      (Finset.univ.filter fun e => c e = 1).image Q.s ∪
        (Finset.univ.filter fun e => c e = 1).image Q.t := by
    intro x hx
    by_contra hx'
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or, not_exists, not_and] at hx hx'
    rw [linkBoundary_apply, Finset.sum_eq_zero] at hx
    · exact zero_ne_one hx
    · intro e _
      have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rcases h2 (c e) with h | h
      · rw [h, zero_mul]
      · rw [if_neg (hx'.1 e h), if_neg (hx'.2 e h), add_zero, mul_zero]
  refine (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans ?_)
  rw [two_mul]
  exact add_le_add Finset.card_image_le Finset.card_image_le

/-- Every boundary has a chain of minimal weight. -/
theorem exists_isMinimalChain (R : SourceTargetQuiver) [Fintype R.I₁] [DecidableEq R.I₀]
    (w : R.I₁ → ℝ) (c : R.I₁ → ZMod 2) :
    ∃ c', IsMinimalChain R w (linkBoundary R c) c' := by
  classical
  obtain ⟨c', h, h'⟩ := Set.exists_min_image {c' | linkBoundary R c' = linkBoundary R c}
    (fun c' => ∑ e with c' e = 1, w e) (Set.toFinite _) ⟨c, rfl⟩
  exact ⟨c', h, h'⟩

section Torus

variable (L : ℕ) [NeZero L]

/-- On the square lattice on the torus the boundary of a chain is that of the combinatorial map. -/
theorem linkBoundary_torusLattice (c : ZMod L × ZMod L × Fin 2 → ZMod 2) :
    linkBoundary (torusLattice L) c = (squareTorus L).boundary c := by
  ext v
  rw [linkBoundary_apply, boundary, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun e _ => ?_
  obtain ⟨x, y, k⟩ := e
  have h : (squareTorus L).edge (x, y, k.castAdd 2) = (x, y, k) := by fin_cases k <;> rfl
  rw [Matrix.of_apply, mul_comm, ← h, star_edge, h]

/-- On the dual lattice the boundary of a chain is that of the dual combinatorial map. -/
theorem linkBoundary_dualTorusLattice (c : ZMod L × ZMod L × Fin 2 → ZMod 2) :
    linkBoundary (dualTorusLattice L) c = (squareTorus L).dual.boundary c := by
  ext v
  rw [linkBoundary_apply, boundary, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun e _ => ?_
  obtain ⟨x, y, k⟩ := e
  have h : (squareTorus L).dual.edge (x, y, k.castAdd 2) = (x, y, k) := by fin_cases k <;> rfl
  rw [Matrix.of_apply, mul_comm, ← h, star_edge, h]

end Torus

end Published.ToricCode
