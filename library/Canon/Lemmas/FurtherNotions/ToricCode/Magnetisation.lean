/-
The magnetisation of the random-bond Ising model on the Nishimori line.
-/
import Canon.Lemmas.FurtherNotions.ToricCode.MeanCorrelation
import Canon.ToricCode.RandomBond

/-!
# The magnetisation on the Nishimori line

The mean squared magnetisation per site of the random-bond Ising model on the `L × L` torus is the
average over all pairs of spins of their correlation, averaged over the bonds.  On the Nishimori
line it stays above `1 / 2` on large tori for `0 < p ≤ 1 / 256`, and it is at most `5 / L ^ 2` for
`1 / 4 ≤ p ≤ 1 / 2`.

## Main definitions

* `FurtherNotions.ToricCode.spinCorrelation`: the thermal mean of the product of two spins.
* `FurtherNotions.ToricCode.meanSquaredMagnetisation`: the mean squared magnetisation per site.

## Main results

* `FurtherNotions.ToricCode.eventually_le_meanSquaredMagnetisation`: small `p`.
* `FurtherNotions.ToricCode.meanSquaredMagnetisation_le`: `p` from `1 / 4` to `1 / 2`.

## See more

* E. Dennis, A. Kitaev, A. Landahl, J. Preskill, *Topological quantum memory*, p. 24
-/

open Finset Filter Topology EdgeTrail TorusChain

namespace FurtherNotions.ToricCode

section Definitions

variable (L : ℕ) [NeZero L]

/-- The thermal mean of the product of the spins at the faces `f` and `g`, for the coupling `β` and
the bond signs `τ`. -/
noncomputable def spinCorrelation (β : ℝ) (τ : ZMod L × ZMod L × Fin 2 → ℤˣ)
    (f g : ZMod L × ZMod L) : ℝ :=
  (∑ σ : ZMod L × ZMod L → ℤˣ, (((σ f * σ g : ℤˣ) : ℤ) : ℝ) * Real.exp (β * ∑ e,
      (((τ e * σ (ToricCode.edgeFaces L e).1 * σ (ToricCode.edgeFaces L e).2 : ℤˣ) : ℤ) : ℝ))) /
    ToricCode.randomBondPartition L β τ

/-- The **mean squared magnetisation per site** on the Nishimori line: the correlation of two spins,
averaged over independent bonds that are negative with probability `p` and over all ordered pairs of
the `L ^ 2` spins. -/
noncomputable def meanSquaredMagnetisation (p : ℝ) : ℝ :=
  (∑ c : ZMod L × ZMod L × Fin 2 → ZMod 2, ToricCode.bernoulliWeight p c * ∑ f, ∑ g,
    spinCorrelation L (ToricCode.nishimoriCoupling p) (ToricCode.bondSigns L c) f g) /
      ((L : ℝ) ^ 2) ^ 2

end Definitions

variable {L : ℕ} [NeZero L] {p : ℝ}

/-- The sign of a number modulo two. -/
def sgn (a : ZMod 2) : ℤˣ := if a = 0 then 1 else -1

/-- A chain of edges, with the edges named by their sites and directions. -/
def toEdge (c : ZMod L × ZMod L × Fin 2 → ZMod 2) (e : Edge L) : ZMod 2 := c (e.1.1, e.1.2, e.2)

/-- The two values of the Boltzmann factor of a bond on the Nishimori line. -/
theorem exp_nishimoriCoupling_mul (h0 : 0 < p) (h1 : p < 1) :
    Real.exp (ToricCode.nishimoriCoupling p) * Real.sqrt (p * (1 - p)) = 1 - p ∧
      Real.exp (-ToricCode.nishimoriCoupling p) * Real.sqrt (p * (1 - p)) = p := by
  have hq : 0 < 1 - p := sub_pos.2 h1
  have h : Real.exp (ToricCode.nishimoriCoupling p) * Real.sqrt (p * (1 - p)) = 1 - p := by
    rw [ToricCode.nishimoriCoupling, Real.exp_half, Real.exp_log (div_pos hq h0),
      ← Real.sqrt_mul (div_pos hq h0).le, show (1 - p) / p * (p * (1 - p)) = (1 - p) ^ 2 by
        field_simp, Real.sqrt_sq hq.le]
  refine ⟨h, ?_⟩
  have h2 : Real.sqrt (p * (1 - p)) ^ 2 = p * (1 - p) := Real.sq_sqrt (mul_pos h0 hq).le
  refine mul_left_cancel₀ hq.ne' ?_
  calc (1 - p) * (Real.exp (-ToricCode.nishimoriCoupling p) * Real.sqrt (p * (1 - p))) =
      Real.exp (ToricCode.nishimoriCoupling p) * Real.exp (-ToricCode.nishimoriCoupling p) *
        Real.sqrt (p * (1 - p)) ^ 2 := by
        nth_rewrite 1 [← h]
        ring
    _ = _ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, h2]; ring

/-- On the Nishimori line the Boltzmann factor of a configuration is the probability of a chain, up
to a constant. -/
theorem exp_mul_sqrt_pow (h0 : 0 < p) (h1 : p < 1) (c : ZMod L × ZMod L × Fin 2 → ZMod 2)
    (x : Site L → ZMod 2) :
    Real.exp (ToricCode.nishimoriCoupling p * ∑ e, (((ToricCode.bondSigns L c e *
        sgn (x (ToricCode.edgeFaces L e).1) * sgn (x (ToricCode.edgeFaces L e).2) : ℤˣ) : ℤ) : ℝ)) *
      Real.sqrt (p * (1 - p)) ^ Fintype.card (Edge L) =
        chainProb p (toEdge c + faceBoundary x) := by
  obtain ⟨hplus, hminus⟩ := exp_nishimoriCoupling_mul h0 h1
  rw [← Equiv.sum_comp (Equiv.prodAssoc (ZMod L) (ZMod L) (Fin 2)), mul_sum, Real.exp_sum,
    ← card_univ, ← prod_const, ← prod_mul_distrib, chainProb_eq_prod]
  have key : ∀ a u v : ZMod 2, Real.exp (ToricCode.nishimoriCoupling p *
      (((sgn a * sgn u * sgn v : ℤˣ) : ℤ) : ℝ)) * Real.sqrt (p * (1 - p)) =
        if a + (u + v) = 1 then p else 1 - p := fun a u v => by
    have h : sgn a * sgn u * sgn v = sgn (a + (u + v)) := by
      revert a u v
      decide
    rw [h]
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (a + (u + v)) with h | h <;>
      simp [h, sgn, hplus, hminus]
  refine prod_congr rfl fun e _ => ?_
  obtain ⟨⟨i, j⟩, b⟩ := e
  revert b
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · exact fun _ => (key (c (i, j, 0)) (x (i, j)) (x (i, j - 1))).trans
      (by simp [toEdge, faceBoundary])
  · exact fun _ => (key (c (i, j, 1)) (x (i, j)) (x (i - 1, j))).trans
      (by simp [toEdge, faceBoundary])

/-- The spins as numbers modulo two. -/
noncomputable def spinEquiv : (Site L → ZMod 2) ≃ (Site L → ℤˣ) :=
  Equiv.arrowCongr (Equiv.refl _) (Equiv.ofBijective sgn (by decide))

/-- On the Nishimori line the correlation of two spins is that of the classes of chains. -/
theorem spinCorrelation_eq (h0 : 0 < p) (h1 : p < 1) (c : ZMod L × ZMod L × Fin 2 → ZMod 2)
    (f g : ZMod L × ZMod L) :
    spinCorrelation L (ToricCode.nishimoriCoupling p) (ToricCode.bondSigns L c) f g =
      spinSum p f g (toEdge c) / classWeight p (toEdge c) := by
  have hK : 0 < Real.sqrt (p * (1 - p)) ^ Fintype.card (Edge L) :=
    pow_pos (Real.sqrt_pos.2 (mul_pos h0 (sub_pos.2 h1))) _
  rw [spinCorrelation, ← mul_div_mul_right _ _ hK.ne', sum_mul, ToricCode.randomBondPartition,
    sum_mul, spinSum, classWeight, ← Equiv.sum_comp spinEquiv, ← Equiv.sum_comp spinEquiv]
  congr 1
  · refine sum_congr rfl fun x _ => ?_
    have hs : ((((spinEquiv x f * spinEquiv x g : ℤˣ) : ℤ)) : ℝ) = spin (x f + x g) := by
      change (((sgn (x f) * sgn (x g) : ℤˣ) : ℤ) : ℝ) = _
      generalize x f = a
      generalize x g = b
      rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl | rfl <;>
        rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) b with rfl | rfl <;>
        simp [spin, sgn, CharTwo.add_self_eq_zero]
    rw [← exp_mul_sqrt_pow h0 h1, hs, mul_assoc, mul_comm]
    rfl
  · exact sum_congr rfl fun x _ => exp_mul_sqrt_pow h0 h1 c x

/-- The mean squared magnetisation is the mean of the averaged correlations. -/
theorem meanSquaredMagnetisation_eq (h0 : 0 < p) (h1 : p < 1) :
    meanSquaredMagnetisation L p =
      (∑ f : Site L, ∑ g, meanCorrelation p f g) / ((L : ℝ) ^ 2) ^ 2 := by
  have hw : ∀ c : ZMod L × ZMod L × Fin 2 → ZMod 2,
      ToricCode.bernoulliWeight p c = chainProb p (toEdge c) := fun c => by
    rw [chainProb_eq_prod, ToricCode.bernoulliWeight,
      ← Equiv.prod_comp (Equiv.prodAssoc (ZMod L) (ZMod L) (Fin 2))]
    refine prod_congr rfl fun e _ => ?_
    change (if toEdge c e = 0 then 1 - p else p) = _
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (toEdge c e) with h | h <;> simp [h]
  rw [meanSquaredMagnetisation]
  congr 1
  simp only [hw, spinCorrelation_eq h0 h1, meanCorrelation]
  refine (Equiv.sum_comp (Equiv.arrowCongr (Equiv.prodAssoc (ZMod L) (ZMod L) (Fin 2)).symm
    (Equiv.refl (ZMod 2))) fun z : Edge L → ZMod 2 =>
      chainProb p z * ∑ f, ∑ g, spinSum p f g z / classWeight p z).trans ?_
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun f _ => sum_comm

/-- **Order for small `p`**: for `0 < p ≤ 1 / 256` the mean squared magnetisation per site stays
above `1 / 2` on large tori. -/
theorem eventually_le_meanSquaredMagnetisation (h0 : 0 < p) (h1 : p ≤ 1 / 256) :
    ∀ᶠ n : ℕ in atTop, 1 / 2 ≤ meanSquaredMagnetisation (n + 2) p := by
  have h : Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ) ^ 2 * (3 / 8 : ℝ) ^ (n + 2)) atTop (𝓝 0) :=
    (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (r := 3 / 8)
      (by rw [abs_of_pos (by norm_num)]; norm_num)).comp (tendsto_add_atTop_nat 2)
  filter_upwards [h.eventually_le_const (show (0 : ℝ) < 1 / 128 by norm_num)] with n hn
  have hL : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) ^ 4 := by positivity
  rw [meanSquaredMagnetisation_eq h0 (by linarith), ← pow_mul, le_div_iff₀ hL]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hL.le)
    (le_sum_meanCorrelation (L := n + 2) (by omega) h0 h1)
  linarith

/-- **No order for large `p`**: for `1 / 4 ≤ p ≤ 1 / 2` the mean squared magnetisation per site is
at most five times the reciprocal of the number of spins. -/
theorem meanSquaredMagnetisation_le (h0 : 1 / 4 ≤ p) (h1 : p ≤ 1 / 2) :
    meanSquaredMagnetisation L p ≤ 5 / (L : ℝ) ^ 2 := by
  have hL : (0 : ℝ) < (L : ℝ) ^ 2 := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) 2
  have h : ∑ f : Site L, ∑ g, meanCorrelation p f g ≤ ∑ _f : Site L, (5 : ℝ) :=
    sum_le_sum fun f _ => sum_meanCorrelation_le h0 h1 f
  rw [sum_const, card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul] at h
  push_cast at h
  rw [meanSquaredMagnetisation_eq (by linarith) (by linarith), div_le_div_iff₀ (by positivity) hL]
  calc _ ≤ (L * L * 5 : ℝ) * (L : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h hL.le
    _ = _ := by ring

end FurtherNotions.ToricCode
