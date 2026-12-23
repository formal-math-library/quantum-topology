import Canon.Lemmas.FurtherTheorems.IndexFour.Fork

/-!
# The lattices of index four with the dimensions of a fork with a leaf

Let the graph of a λ-lattice of modulus two fork at the depth `n`, where one of the two branches is
a leaf: there are at most `2 n + 1` dimensions at the depth `n + 1` beside the Jones projections.
Then the cup insertions of the new element are dependent and its third moment is fixed, so the
lattice is determined by `n` if nothing new appears after the fork.

## Main definitions

* `FurtherTheorems.IndexFour.IsLeafFork L n`: the hypotheses on the modulus and the dimensions.

## Main results

* `FurtherTheorems.IndexFour.IsLeafFork.exists_isCritical`: the new element.
* `FurtherTheorems.IndexFour.IsLeafFork.isomorphic`: uniqueness.
-/

open Module LambdaLattice

namespace FurtherTheorems.IndexFour

variable {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]

/-- A λ-lattice of modulus two with the dimensions of a chain that forks at the depth `n`, one of
the branches being a leaf. -/
structure IsLeafFork (L : LambdaLattice 𝔄) (n : ℕ) : Prop extends HasFork L n where
  /-- At most `2 n + 1` more at the next one. -/
  finrank_succ : finrank ℂ (L.alg 0 (n + 1)) ≤ catalan (n + 1) + (2 * n + 1)

namespace IsLeafFork

variable {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅} {n : ℕ} {x : 𝔄}

/-- The dual lattice has the same dimensions. -/
theorem dual (h : IsLeafFork L n) : IsLeafFork L.dual n :=
  ⟨h.toHasFork.dual, (finrank_comap_subtype (L.alg_succ_le_dualCarrier 0 (n + 1))).trans_le
    ((L.finrank_alg_succ 0 (n + 1) (Nat.zero_le _)).symm.trans_le h.finrank_succ)⟩

/-- The new element is a branch. -/
theorem isBranch (h : IsLeafFork L n) {ω : ℂ} (hx : L.IsCapless n x) (hx0 : x ≠ 0)
    (hself : ∀ y ∈ L.alg 0 n, ∃ g ∈ L.jonesAlg 0 n, ∃ c : ℂ, y = g + c • x)
    (hω : star (L.cupSide n x) = ω • L.cupSide n x) : L.IsBranch n x :=
  ⟨by have := h.two_le; omega, hx, hx0, fun j _ => h.eval_ne_zero j, hself,
    hx.alg_le_sup_cups h.two_le hx0 hω (m := 2 * n + 1) le_rfl (h.eval_ne_zero _)
      (by rw [h.finrank_jonesAlg]; exact h.finrank_succ)⟩

/-- **The new element**, of phase `1`. -/
theorem exists_isCritical (h : IsLeafFork L n) (hg : IsGeneratedFrom L n) :
    ∃ x, L.IsCritical n x 1 := by
  obtain ⟨x, hx, hx0, hself, ω, hω, hω1⟩ := h.exists_isCapless
  have hS := (h.isBranch hx hx0 hself hω).alg_succ (show L.cupSide n x ∈ _ from
    L.alg_mono _ _ _ _ (Nat.zero_le 1) le_rfl IsCapless.side_mem)
  exact ⟨x, h.two_le, hx, hx0, fun k hk => h.alg_le_jonesAlg hk, hself, hS,
    by rw [hω, phase_eq_one hx h.two_le hx0 h.modulus_eq hω hω1 hS], by simp, hg 0 zero_le_one,
    hg 1 le_rfl⟩

/-- The third moment of the new element, up to its sign. -/
theorem moment_eq (h : IsLeafFork L n) (hx : L.IsCritical n x 1) :
    L.tr (x * x * x) ^ 2 = 2 ^ (n + 2) / (n * (n + 1) * (n + 2)) * L.tr (x * x) ^ 3 := by
  have e := (h.isBranch hx.capless hx.ne_zero hx.alg_self hx.star_side).moment_eq
  have hw : ∀ j, L.wenzlTrace j = (j + 1) / 2 ^ j := fun j => by
    rw [wenzlTrace, h.modulus_eq, Polynomial.Chebyshev.S_eval_two, Int.cast_natCast]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := h.two_le; omega⟩
  have hm : ((m : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero m
  have hm1 : ((m : ℂ) + 1 + 1) ≠ 0 := by exact_mod_cast (m + 1).succ_ne_zero
  have hm2 : ((m : ℂ) + 1 + 2) ≠ 0 := by exact_mod_cast (m + 2).succ_ne_zero
  rw [hw, hw, h.modulus_eq, Nat.add_sub_cancel] at e
  push_cast at e ⊢
  rw [eq_comm, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero (mul_ne_zero hm hm1) hm2)]
  field_simp at e
  refine mul_left_cancel₀ (mul_ne_zero two_ne_zero (pow_ne_zero m (two_ne_zero' ℂ))) ?_
  simp only [pow_succ] at e ⊢
  linear_combination -e

/-- **Uniqueness.** Two lattices of this kind with the same depth and nothing new after the fork are
isomorphic. -/
theorem isomorphic (h : IsLeafFork L n) (h' : IsLeafFork L' n) (hg : IsGeneratedFrom L n)
    (hg' : IsGeneratedFrom L' n) : L.Isomorphic L' := by
  obtain ⟨x, hx⟩ := h.exists_isCritical hg
  obtain ⟨x', hx'⟩ := h'.exists_isCritical hg'
  exact HasFork.isomorphic_of_moment (h.modulus_eq.trans h'.modulus_eq.symm) hx hx'
    (h.moment_eq hx) (h'.moment_eq hx')

end IsLeafFork

end FurtherTheorems.IndexFour
