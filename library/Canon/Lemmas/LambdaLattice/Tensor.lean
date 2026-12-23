import Canon.LambdaLattice.Basic
import Canon.Lemmas.TensorTower.Lattice

/-!
# The tensor λ-lattice

The local algebras of intervals of sites in the infinite tensor power of `M_n(ℂ)`, with the
normalised trace, the partial traces and the projections onto the maximally entangled vectors of
neighbouring sites, form a standard λ-lattice of modulus `n`. It is the lattice of higher
relative commutants of the tower `ℂ ⊆ M_n ⊆ M_n ⊗ M_n ⊆ ⋯`, and of the subfactor
`N ⊆ N ⊗ M_n(ℂ)` of a factor `N` of type II₁.
-/

namespace LambdaLattice

open TensorTower

/-- The tensor λ-lattice of modulus `n`: `A i j` is the algebra of the sites `i, …, j - 1` of the
infinite tensor power of `M_n(ℂ)`, a copy of `M_n(ℂ)^{⊗ (j - i)}`; the Jones projection `e j` is
the projection onto the maximally entangled vector of the sites `j - 1` and `j`. -/
noncomputable def tensorLattice (n : ℕ) [NeZero n] : LambdaLattice (TensorTower n) where
  alg := interval n
  tr := TensorTower.tr
  cond := intervalCond
  e := jones n
  modulus := n
  alg_eq_bot := interval_eq_bot
  alg_mono := interval_mono
  alg_finite := fun _ _ => inferInstance
  exists_mem_alg := exists_mem_interval
  tr_one := TensorTower.tr_one
  tr_mul_comm := TensorTower.tr_mul_comm
  tr_star_mul_self_pos := TensorTower.tr_star_mul_self_pos
  cond_mem := intervalCond_mem
  tr_cond_mul := tr_intervalCond_mul
  cond_cond := intervalCond_intervalCond
  e_zero := jones_zero
  e_mem := jones_mem
  e_isStarProjection := isStarProjection_jones
  e_mul_comm := jones_mul_comm
  modulus_pos := Nat.cast_pos.2 (NeZero.pos n)
  e_mul_e_succ_mul_e := by simpa using jones_mul_jones_succ_mul_jones (n := n)
  e_succ_mul_e_mul_e_succ := by simpa using jones_succ_mul_jones_mul_jones_succ (n := n)
  e_mul_mul_e := jones_mul_mul_jones
  e_mul_mul_e' := jones_mul_mul_jones'
  finrank_alg_succ := finrank_interval_succ
  finrank_alg_mul_e := finrank_interval_mul_jones
  cond_e := by simpa using intervalCond_jones (n := n)
  cond_e' := by simpa using intervalCond_jones' (n := n)

/-- The tensor λ-lattice is standard: algebras of disjoint intervals of sites commute. -/
theorem tensorLattice_isStandard (n : ℕ) [NeZero n] : (tensorLattice n).IsStandard := by
  intro i j k l h1 h2 h3 x hx y hy
  exact interval_commute i j k l (by omega) hx hy

end LambdaLattice
