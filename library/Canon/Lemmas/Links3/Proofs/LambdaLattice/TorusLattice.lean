import Canon.Lemmas.LambdaLattice.Torus
import Canon.Lemmas.Links3.Proofs.SpinSystem.TensorLattice

/-!
# The torus λ-lattice and the tensor λ-lattice

The proofs form a λ-lattice of the torus-invariant elements of the infinite tensor power of the
`2 × 2` matrices; which elements these are is said in
`Canon/Lemmas/Links3/Proofs/SpinSystem/TorusFixed.lean`.  It is the part of the official tensor
λ-lattice that consists of these elements.

## Main result

* `Published3.Links.TorusLattice.torusLattice_eq_restrict`
-/

open TensorTower

namespace Published3.Links.TorusLattice

open Links.SpinSystem LambdaLattice

/-- The torus-invariant part of the algebra of an interval. -/
theorem mem_torus_iff_of_mem_torusTop {x : TensorTower 2} (hx : x ∈ torusTop) (i j : ℕ) :
    x ∈ torus i j ↔ x ∈ interval 2 i j := by
  refine ⟨fun h => torus_le_interval i j h, fun h => ?_⟩
  obtain ⟨k, hk⟩ := hx
  have h1 := intervalCond_mem_torus i j 0 k hk
  rwa [show intervalCond i j x = x from cond_of_mem h] at h1

/-- **The torus λ-lattice** is the part of the official tensor λ-lattice of modulus `2` in the
torus-invariant elements: its algebras, conditional expectations, Jones projections and trace are
the restrictions of those of the tensor λ-lattice. -/
theorem torusLattice_eq_restrict :
    (∀ i j (x : torusTop),
      x ∈ torusLattice.alg i j ↔ towerEquiv 2 x.1 ∈ (Published3.tensorLattice 2).alg i j) ∧
    (∀ i j (x : torusTop), towerEquiv 2 (torusLattice.cond i j x).1 =
      (Published3.tensorLattice 2).cond i j (towerEquiv 2 x.1)) ∧
    (∀ j, towerEquiv 2 (torusLattice.e j).1 = (Published3.tensorLattice 2).e j) ∧
    (∀ x : torusTop, torusLattice.tr x = (Published3.tensorLattice 2).tr (towerEquiv 2 x.1)) ∧
    torusLattice.modulus = (Published3.tensorLattice 2).modulus := by
  refine ⟨fun i j x => (mem_torus_iff_of_mem_torusTop x.2 i j).trans
    (towerEquiv_mem_supportedOn_Ico_iff i j x.1).symm, fun i j x => towerEquiv_intervalCond i j x.1,
    fun j => (towerEquiv_jones j).trans ?_, fun x => (normalizedTrace_towerEquiv x.1).symm, ?_⟩
  · rcases j with _ | j
    · rfl
    · rw [if_neg j.succ_ne_zero]
      rfl
  · exact (Nat.cast_ofNat (R := ℝ)).symm

end Published3.Links.TorusLattice
