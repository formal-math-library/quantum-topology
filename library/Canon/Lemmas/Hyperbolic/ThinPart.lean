/-
The thin part of a discrete torsion-free group of isometries of hyperbolic 3-space.
-/
import Canon.Lemmas.Hyperbolic.Degeneration.BoundedTrace
import Canon.Lemmas.Hyperbolic.Degeneration.SmallAction

/-!
# Margulis lemma with collars in `SL(2, ℂ)`

For every radius `R` there is `ε > 0` such that, in any discrete subgroup of
`SL(2, ℂ)` with no torsion but `-1`, an element that moves some point by at most `ε` commutes with every element that moves
that point by at most `R`. Indeed one of its powers of bounded exponent is near the identity, so
commutes with the other element by the inequality of Jørgensen, and centralisers are abelian.
It follows that the thin parts of non-commuting elements are uniformly far apart.

## Main results

* `Hyperbolic.exists_margulis_collar`: the lemma with collars.
* `Hyperbolic.exists_lt_dist_of_not_commute`: thin parts of non-commuting elements are far apart.
-/

open Matrix MatrixGroups Set

namespace Hyperbolic

open Jorgensen UpperHalfSpace

/-- The entries of a matrix moving the base point by at most `ε` are at most `2 exp ε`. -/
theorem norm_entries_le_of_dist_basePoint {g : SL(2, ℂ)} {ε : ℝ}
    (h : dist basePoint (g • basePoint) ≤ ε) (i j : Fin 2) : ‖g i j‖ ≤ 2 * Real.exp ε := by
  have h0 : Geodesic.axisPoint 0 = basePoint :=
    UpperHalfSpace.ext (by simp [Geodesic.axisPoint, basePoint_z])
      (by simp [Geodesic.axisPoint, basePoint_t])
  rw [← h0] at h
  exact (norm_entries_le_of_dist_axisPoint_pair (β := 0) h (by rwa [neg_zero])).1 i j

/-- The displacement of a point by a power grows at most linearly in the exponent. -/
theorem dist_pow_smul_le (g : SL(2, ℂ)) (p : UpperHalfSpace) (k : ℕ) :
    dist p (g ^ k • p) ≤ k * dist p (g • p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_smul, Nat.cast_succ, add_mul, one_mul]
    linarith [dist_triangle p (g • p) (g • g ^ k • p), dist_smul g p (g ^ k • p)]

/-- A matrix with bounded entries has a positive power of bounded exponent near the identity, as
long as these powers keep bounded entries. -/
theorem exists_pow_norm_sub_one_le (C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, 0 < N ∧ ∀ g : SL(2, ℂ), (∀ k, k ≤ N → ∀ i j, ‖(g ^ k) i j‖ ≤ C) →
      ∃ k, 0 < k ∧ k ≤ N ∧ ∀ i j, ‖((g ^ k).val - 1) i j‖ ≤ η := by
  classical
  have hC : 0 < 4 * max C 1 := by positivity
  obtain ⟨t, htf, hcov⟩ := Metric.totallyBounded_iff.1
    (isCompact_closedBall (0 : Fin 2 → Fin 2 → ℂ) (max C 1)).totallyBounded
    (η / (4 * max C 1)) (div_pos hη hC)
  refine ⟨htf.toFinset.card + 1, Nat.succ_pos _, fun g hg => ?_⟩
  set N := htf.toFinset.card + 1
  have hball : ∀ k ∈ Finset.range (N + 1),
      ∃ c ∈ htf.toFinset, dist (fun i j => (g ^ k) i j) c < η / (4 * max C 1) := by
    intro k hk
    have hmem : (fun i j => (g ^ k) i j) ∈ Metric.closedBall (0 : Fin 2 → Fin 2 → ℂ) (max C 1) := by
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      exact fun j => (hg k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) i j).trans (le_max_left _ _)
    obtain ⟨c, hc, hd⟩ := mem_iUnion₂.1 (hcov hmem)
    exact ⟨c, htf.mem_toFinset.2 hc, hd⟩
  choose! c hc hd using hball
  obtain ⟨a, ha, b, hb, hab, hcab⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range (N + 1)) (t := htf.toFinset) (by simp [N]) (f := c) hc
  wlog hlt : a < b generalizing a b
  · exact this b hb a ha hab.symm hcab.symm (lt_of_le_of_ne (not_lt.1 hlt) hab.symm)
  have hbN : b ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)
  refine ⟨b - a, Nat.sub_pos_of_lt hlt, (Nat.sub_le b a).trans hbN, fun i j => ?_⟩
  have hdiff : ∀ i j, ‖((g ^ b).val - (g ^ a).val) i j‖ ≤ 2 * (η / (4 * max C 1)) := fun i j => by
    have h1 := dist_le_pi_dist (fun i j => (g ^ b) i j) (c b) i
    have h2 := dist_le_pi_dist (fun i j => (g ^ a) i j) (c a) i
    have h3 := (dist_le_pi_dist (fun j => (g ^ b) i j) (c b i) j).trans (h1.trans (hd b hb).le)
    have h4 := (dist_le_pi_dist (fun j => (g ^ a) i j) (c a i) j).trans (h2.trans (hd a ha).le)
    rw [Matrix.sub_apply, ← dist_eq_norm]
    rw [hcab] at h4
    linarith [dist_triangle_right ((g ^ b) i j) ((g ^ a) i j) (c b i j)]
  have e : (g ^ (b - a)).val - 1 = ((g ^ b).val - (g ^ a).val) * ((g ^ a)⁻¹ : SL(2, ℂ)).val := by
    rw [sub_mul, ← SpecialLinearGroup.coe_mul, ← SpecialLinearGroup.coe_mul, mul_inv_cancel,
      SpecialLinearGroup.coe_one, ← pow_sub g hlt.le]
  rw [e]
  refine (norm_mul_apply_le hdiff (norm_inv_apply_le fun i j =>
    (hg a (hlt.le.trans hbN) i j).trans (le_max_left C 1)) i j).trans (le_of_eq ?_)
  field_simp
  ring

/-- **Margulis lemma with collars**: for every `R` there is `ε > 0` such that in a discrete
subgroup of `SL(2, ℂ)` with no torsion but `-1` an element moving a point by at most `ε` commutes with every
element moving that point by at most `R`. -/
theorem exists_margulis_collar (R : ℝ) :
    ∃ ε > 0, ∀ (H : Subgroup SL(2, ℂ)) [DiscreteTopology H],
      (∀ g ∈ H, ∀ k : ℕ, 0 < k → g ^ k = 1 → g = 1 ∨ g = -1) →
      ∀ g ∈ H, ∀ h ∈ H, ∀ p : UpperHalfSpace,
        dist p (g • p) ≤ ε → dist p (h • p) ≤ R → Commute g h := by
  set x := 2 * Real.exp (max R 0) with hx
  have hx1 : 1 ≤ x := by linarith [Real.one_le_exp (le_max_right R 0)]
  set η := 1 / (100 * x ^ 2) with hη
  obtain ⟨N, hN, hpow⟩ := exists_pow_norm_sub_one_le (2 * Real.exp 1) (η := η) (by positivity)
  refine ⟨1 / N, by positivity, fun H _ htf g hg h hh p hgp hhp => ?_⟩
  obtain ⟨P, hP⟩ := exists_smul_eq_basePoint p
  refine commute_of_conj (P := P) ?_
  have := discreteTopology_map_conj H P
  have htf' := torsionFree_map_conj htf P
  have move : ∀ f : SL(2, ℂ),
      dist basePoint (MulAut.conj P f • basePoint) = dist p (f • p) := fun f => by
    rw [MulAut.conj_apply, mul_smul, mul_smul, ← hP, inv_smul_smul, dist_smul]
  have hgH : MulAut.conj P g ∈ H.map (MulAut.conj P).toMonoidHom := ⟨g, hg, rfl⟩
  have hhH : MulAut.conj P h ∈ H.map (MulAut.conj P).toMonoidHom := ⟨h, hh, rfl⟩
  have hgd := (move g).trans_le hgp
  have hhd := (move h).trans_le (hhp.trans (le_max_left R 0))
  generalize MulAut.conj P g = A at hgH hgd ⊢
  generalize MulAut.conj P h = B at hhH hhd ⊢
  obtain ⟨k, hk, hkN, hkη⟩ := hpow A fun k hk => norm_entries_le_of_dist_basePoint <| by
    refine (dist_pow_smul_le A basePoint k).trans ?_
    calc (k : ℝ) * dist basePoint (A • basePoint) ≤ N * (1 / N) :=
          mul_le_mul (by exact_mod_cast hk) hgd dist_nonneg (Nat.cast_nonneg N)
      _ = 1 := mul_one_div_cancel (by exact_mod_cast hN.ne')
  have hc : Commute (A ^ k) B := commute_of_norm_sub_one_le htf' (pow_mem hgH k) hhH hx1 hkη
    (norm_entries_le_of_dist_basePoint hhd) (by
      rw [hη, mul_one_div, div_lt_one (by positivity)]
      nlinarith)
  by_cases hA : A = 1 ∨ A = -1
  · rcases hA with rfl | rfl
    exacts [Commute.one_left B, (Commute.one_left B).neg_left]
  · have h1 : A ^ k ≠ 1 := fun h1 => hA (htf' A hgH k hk h1)
    have h2 : A ^ k ≠ -1 := fun h2 =>
      hA (htf' A hgH (k * 2) (Nat.mul_pos hk two_pos) (by rw [pow_mul, h2, neg_one_sq]))
    exact commute_of_commute_of_ne h1 h2 ((Commute.refl A).pow_left k) hc

/-- **Thin parts are far apart**: for every `R` there is `ε > 0` such that points displaced by at
most `ε` by non-commuting elements of a discrete subgroup with no torsion but `-1` are more than `R` apart. -/
theorem exists_lt_dist_of_not_commute (R : ℝ) :
    ∃ ε > 0, ∀ (H : Subgroup SL(2, ℂ)) [DiscreteTopology H],
      (∀ g ∈ H, ∀ k : ℕ, 0 < k → g ^ k = 1 → g = 1 ∨ g = -1) →
      ∀ g ∈ H, ∀ h ∈ H, ∀ p q : UpperHalfSpace,
        dist p (g • p) ≤ ε → dist q (h • q) ≤ ε → ¬ Commute g h → R < dist p q := by
  obtain ⟨ε, hε, hcom⟩ := exists_margulis_collar (2 * R + 1)
  refine ⟨min ε 1, lt_min hε one_pos, fun H _ htf g hg h hh p q hp hq hne => ?_⟩
  by_contra hle
  refine hne (hcom H htf g hg h hh p (hp.trans (min_le_left _ _)) ?_)
  have h1 := dist_triangle4 p q (h • q) (h • p)
  rw [dist_smul, dist_comm q p] at h1
  linarith [hq.trans (min_le_right ε 1), not_lt.1 hle]

end Hyperbolic
