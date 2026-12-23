/-
The numbers of the recursions satisfy the formula of Ekedahl, Lando, Shapiro and Vainshtein.
-/
import Canon.Lemmas.GromovWitten.Hurwitz.FramingLimit

/-!
# The ELSV formula for the numbers of the recursions

By the formula of Mariño and Vafa, proved for the numbers of the recursions, the coefficients of one
framed leg are polynomials in the exponents with linear combinations of triple Hodge integrals as
coefficients.  For large framing two of the three Hodge classes become trivial, and what remains
is the formula of Ekedahl, Lando, Shapiro and Vainshtein: the connected part of the series of
factorisations at `w` is `∏ w_i ^ w_i / (w_i - 1)!` times the integral of
`∑ (-1)^j λ_j / ∏ (1 - w_i ψ_i)`.

## Main results

* `GromovWitten.coeff_cumulant_factorizationSeries`: the formula.
-/

noncomputable section

open Finset Filter SplitProduct TopologicalRecursion.Local Homfly.TorusKnot TopologicalVertex.OneLeg
open scoped Topology Nat

namespace GromovWitten

/-- The framed amplitude of genus `g` at `n + 1` exponents, as a coefficient. -/
theorem expansionCoeff_eq_coeff_cumulant (F : ℂ) (g : ℕ) (m : ℕ+) (K : List ℕ+) :
    expansionCoeff F 1 0 g (m : ℕ) K =
      (evalScaled 1 0 (cumulant (gPos F) m K)).coeff (2 * (g : ℤ) - 1 + K.length) := by
  rw [expansionCoeff, genusCoeff, fullCumulant_natCast, Units.val_one, one_zpow, one_mul, toInts,
    cumulant_map (fun k : ℕ+ => ((k : ℕ) : ℤ)) _ (framedProduct_nil _) m K]
  rfl

/-- The disc factor at an inverse framing. -/
theorem pow_mul_discCoeff_inv {s : ℂ} (hs : s ≠ 0) (m : ℕ) :
    s ^ (m - 1) * discCoeff s⁻¹ m = (∏ t ∈ Ico 1 m, ((t : ℂ) * s - m)) / ((m - 1)! : ℂ) := by
  have h : s ^ (m - 1) = ∏ t ∈ Ico 1 m, s := by simp
  rw [discCoeff, ← mul_div_assoc, h, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun t _ => ?_
  field_simp

/-- The disc factor for large framing. -/
theorem tendsto_pow_mul_discCoeff_inv (m : ℕ) :
    Tendsto (fun s => s ^ (m - 1) * discCoeff s⁻¹ m) (𝓝[≠] 0)
      (𝓝 ((-(m : ℂ)) ^ (m - 1) / ((m - 1)! : ℂ))) := by
  have hc : Continuous fun s : ℂ => (∏ t ∈ Ico 1 m, ((t : ℂ) * s - m)) / ((m - 1)! : ℂ) := by
    fun_prop
  have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  simp only [mul_zero, zero_sub, prod_const, Nat.card_Ico] at h
  exact h.congr' (eventually_nhdsWithin_of_forall fun s hs => (pow_mul_discCoeff_inv hs m).symm)

/-- The weights of the leg over a power of the framing. -/
def scaledWeight (s : ℂ) (p : ℕ) : ℂ :=
  ((2 * p + 1)! : ℂ) * (-1 + s ^ (2 * p + 1) + (s / (s - 1)) ^ (2 * p + 1))

/-- The coefficient of a monomial in the exponents at an inverse framing. -/
theorem pow_mul_legCoeff_inv {s : ℂ} (hs : s ≠ 0) (hs1 : s ≠ 1) {g n M : ℕ} (K : Fin (n + 1) → ℕ)
    (hM : (∑ i, K i) + M + 3 = 3 * g + (n + 1)) (h : 2 ≤ 2 * g + n) :
    s ^ (2 * g + 2 * n) * legCoeff s⁻¹ g K =
      (-1) ^ ((∑ i, K i) + M) * (s - 1) ^ (g + n) *
        taylorPart (scaledWeight s) M fun c => chNumber g c (labels K univ) := by
  have hF : s⁻¹ ≠ 0 := inv_ne_zero hs
  have hF1 : s⁻¹ ≠ 1 := fun h => hs1 (inv_eq_one.1 h)
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.2 hs1
  have hb : 1 - s⁻¹ = (s - 1) * s⁻¹ := by field_simp
  have hw : (fun p => s ^ (2 * p + 1) * reducedWeight s⁻¹ p) = scaledWeight s := funext fun p => by
    have e1 : s ^ (2 * p + 1) * (-s⁻¹) ^ (2 * p + 1) = -1 := by
      rw [← mul_pow, mul_neg, mul_inv_cancel₀ hs, (odd_two_mul_add_one p).neg_one_pow]
    have e2 : s ^ (2 * p + 1) * (s⁻¹ / (1 - s⁻¹)) ^ (2 * p + 1) = (s / (s - 1)) ^ (2 * p + 1) := by
      rw [← mul_pow, hb]
      congr 1
      field_simp
    rw [reducedWeight, scaledWeight]
    linear_combination ((2 * p + 1)! : ℂ) * (e1 + e2)
  have key := legCoeff_mul_pow hF hF1 K hM
  rw [← hw, ← pow_mul_taylorPart]
  generalize taylorPart (reducedWeight s⁻¹) M (fun c => chNumber g c (labels K univ)) = T at key ⊢
  have hpow : (1 - s⁻¹) ^ (2 * (n + 1) + 3 * ((∑ i, K i) + M)) =
      (1 - s⁻¹) ^ (4 * (2 * g + n - 1)) * ((s - 1) ^ (g + n) * (s⁻¹) ^ (g + n)) := by
    rw [← mul_pow, ← hb, ← pow_add]
    congr 1
    omega
  have hne : (1 - s⁻¹) ^ (4 * (2 * g + n - 1)) ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hF1.symm)
  rw [hpow, mul_div_assoc, mul_div_cancel_left₀ _ hne] at key
  have h1 : s ^ M * (s⁻¹) ^ M = 1 := by rw [← mul_pow, mul_inv_cancel₀ hs, one_pow]
  have h2 : s ^ (g + n) * (s⁻¹) ^ (g + n) = 1 := by rw [← mul_pow, mul_inv_cancel₀ hs, one_pow]
  calc s ^ (2 * g + 2 * n) * legCoeff s⁻¹ g K
      = s ^ (g + n) * s ^ (g + n) * s ^ M * (legCoeff s⁻¹ g K * (s⁻¹) ^ M) := by
        rw [show 2 * g + 2 * n = g + n + (g + n) by ring, pow_add]
        linear_combination -(s ^ (g + n) * s ^ (g + n) * legCoeff s⁻¹ g K) * h1
    _ = _ := by
        rw [key]
        linear_combination ((-1) ^ ((∑ i, K i) + M) * (s - 1) ^ (g + n) * s ^ M * T) *
          (s ^ (g + n) * (s⁻¹) ^ (g + n) + 1) * h2

/-- The integral of the total Chern class of the dual Hodge bundle has only one part. -/
theorem hodgeNumber_dualHodgePolynomial_one {g M : ℕ} {d : Multiset ℕ}
    (hM : d.sum + M + 3 = 3 * g + Multiset.card d) :
    hodgeNumber g d (dualHodgePolynomial g (1 : ℂ)) =
      (-1) ^ M * taylorPart (fun p => ((2 * p + 1)! : ℂ)) M fun c => chNumber g c d := by
  have hX : ∀ i, hodgeNumber g d (MvPolynomial.X i : MvPolynomial ℕ ℂ) =
      taylorPart (fun p => ((2 * p + 1)! : ℂ)) i fun c => chNumber g c d := fun i => by
    rw [hodgeNumber_X]
    simp [chNumber]
  have h0 : ∀ i, g < i → taylorPart (fun p => ((2 * p + 1)! : ℂ)) i (fun c => chNumber g c d) = 0 :=
    fun i hi => by
      have h := hodgeNumber_X_eq_zero hi d
      rw [hodgeNumber_X] at h
      have h' := congrArg (algebraMap ℚ ℂ) h
      rw [← algebraMap_taylorPart, map_zero] at h'
      simpa [chNumber] using h'
  rw [dualHodgePolynomial, hodgeNumber_sum, sum_eq_single M]
  · rw [hodgeNumber_C_mul, hX, one_pow, mul_one]
  · intro i _ hi
    rw [hodgeNumber_C_mul, hodgeNumber_eq_zero g d (k := i)
      (MvPolynomial.isWeightedHomogeneous_X ℂ id i) (by omega), mul_zero]
  · intro hg
    rw [hodgeNumber_C_mul, hX, h0 M (by simpa using hg), mul_zero]

/-- The coefficient of a monomial in the exponents for large framing. -/
theorem tendsto_pow_mul_legCoeff_inv {g n : ℕ} (K : Fin (n + 1) → ℕ) (h : 2 ≤ 2 * g + n) :
    Tendsto (fun s => s ^ (2 * g + 2 * n) * legCoeff s⁻¹ g K) (𝓝[≠] 0)
      (𝓝 (hodgeNumber g (labels K univ) (dualHodgePolynomial g (1 : ℂ)))) := by
  have hcard : Multiset.card (labels K univ) = n + 1 := by
    rw [card_labels, card_univ, Fintype.card_fin]
  have hsum : (labels K univ).sum = ∑ i, K i := sum_labels K univ
  by_cases hK : (∑ i, K i) + 3 ≤ 3 * g + (n + 1)
  · obtain ⟨M, hM⟩ : ∃ M, (∑ i, K i) + M + 3 = 3 * g + (n + 1) :=
      ⟨3 * g + (n + 1) - 3 - ∑ i, K i, by omega⟩
    have hT : Tendsto (fun s => taylorPart (scaledWeight s) M fun c => chNumber g c (labels K univ))
        (𝓝[≠] 0) (𝓝 (taylorPart (fun p => (-1) ^ (2 * p + 1) * ((2 * p + 1)! : ℂ)) M
          fun c => chNumber g c (labels K univ))) := by
      refine tendsto_taylorPart (fun p => ?_) M _
      have hc : ContinuousAt (fun s => scaledWeight s p) 0 := by
        unfold scaledWeight
        fun_prop (disch := simp)
      have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      rwa [show scaledWeight 0 p = (-1) ^ (2 * p + 1) * ((2 * p + 1)! : ℂ) by
        rw [(odd_two_mul_add_one p).neg_one_pow]
        simp [scaledWeight]] at h
    have hp : Tendsto (fun s : ℂ => (-1) ^ ((∑ i, K i) + M) * (s - 1) ^ (g + n)) (𝓝[≠] 0)
        (𝓝 ((-1) ^ ((∑ i, K i) + M) * (0 - 1) ^ (g + n))) :=
      ((by fun_prop : Continuous fun s : ℂ => (-1) ^ ((∑ i, K i) + M) * (s - 1) ^ (g + n)).tendsto
        0).mono_left nhdsWithin_le_nhds
    have hlim := hp.mul hT
    rw [← pow_mul_taylorPart, ← mul_assoc, zero_sub, ← pow_add,
      show (∑ i, K i) + M + (g + n) = 2 * (2 * g + n - 1) by omega, pow_mul, neg_one_sq, one_pow,
      one_mul, ← hodgeNumber_dualHodgePolynomial_one (by rw [hsum, hcard, hM])] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (eventually_ne_nhds zero_ne_one)] with s hs hs1
    exact (pow_mul_legCoeff_inv hs hs1 K hM h).symm
  · have h1 : hodgeNumber g (labels K univ) (dualHodgePolynomial g (1 : ℂ)) = 0 := by
      rw [← mul_one (dualHodgePolynomial g (1 : ℂ)), mul_comm _ (1 : MvPolynomial ℕ ℂ)]
      exact hodgeNumber_mul_eq_zero g _ (MvPolynomial.isWeightedHomogeneous_one ℂ (id : ℕ → ℕ))
        (by rw [hsum, hcard]; omega) _
    have h2 : ∀ F, legCoeff F g K = 0 := fun F => by
      have h0 : legNumber F g (labels K univ) = 0 := by
        by_contra hne
        have := (isLoopSolution_legNumber F).bound g _ hne
        rw [hsum, hcard] at this
        omega
      rw [legCoeff, h0, mul_zero]
    simp only [h1, h2, mul_zero]
    exact tendsto_const_nhds

/-- **The formula of Ekedahl, Lando, Shapiro and Vainshtein for the numbers of the recursions.** -/
theorem coeff_cumulant_factorizationSeries {g n : ℕ} (h : 2 ≤ 2 * g + n) (w : Fin (n + 1) → ℕ+) :
    (cumulant factorizationSeries (w 0) (List.ofFn (Fin.tail w))).coeff
        (2 * (g : ℤ) - 1 + n + (∑ i, (w i : ℕ) : ℕ)) =
      (∏ i, ((w i : ℕ) : ℂ) ^ (w i : ℕ) / (((w i : ℕ) - 1)! : ℂ)) *
        ∑ K ∈ Fintype.piFinset fun _ : Fin (n + 1) => range (3 * g + (n + 1)),
          (∏ i, ((w i : ℕ) : ℂ) ^ K i) *
            hodgeNumber g (labels K univ) (dualHodgePolynomial g (1 : ℂ)) := by
  set d := ∑ i, (w i : ℕ) with hd
  set B := Fintype.piFinset fun _ : Fin (n + 1) => range (3 * g + (n + 1))
  have hlen : (List.ofFn (Fin.tail w)).length = n := List.length_ofFn
  have hsum : (w 0 : ℕ) + ((List.ofFn (Fin.tail w)).map PNat.val).sum = d := by
    rw [List.map_ofFn, List.sum_ofFn, hd, Fin.sum_univ_succ]
    rfl
  obtain ⟨Q, hQ, hQ0⟩ := exists_coeff_evalScaled_cumulant (w 0) (List.ofFn (Fin.tail w)) hsum
    (2 * (g : ℤ) - 1 + (List.ofFn (Fin.tail w)).length)
  have hsub : ∑ i, ((w i : ℕ) - 1) + (n + 1) = d := by
    have h1 : ∑ i : Fin (n + 1), (((w i : ℕ) - 1) + 1) = d :=
      sum_congr rfl fun i _ => Nat.sub_add_cancel (w i).pos
    rw [sum_add_distrib] at h1
    simpa using h1
  -- the polynomial at an inverse framing
  have hval : ∀ s : ℂ, s ≠ 0 → s ≠ 1 → Q.eval s =
      (-1) ^ (n + 1) * (∏ i, ((w i : ℕ) : ℂ) * (s ^ ((w i : ℕ) - 1) * discCoeff s⁻¹ (w i))) *
        ∑ K ∈ B, (∏ i, ((w i : ℕ) : ℂ) ^ K i) * (s ^ (2 * g + 2 * n) * legCoeff s⁻¹ g K) := by
    intro s hs hs1
    have e := expansionCoeff_eq_sum_legCoeff (inv_ne_zero hs) (fun h => hs1 (inv_eq_one.1 h)) h w
    rw [expansionCoeff_eq_coeff_cumulant, hQ _ (inv_ne_zero hs), inv_inv, hlen,
      show 2 * (g : ℤ) - 1 + (n : ℤ) + (d : ℤ) =
        ((∑ i, ((w i : ℕ) - 1) + (2 * g + 2 * n) : ℕ) : ℤ) by omega,
      zpow_natCast, inv_pow, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hs), pow_add,
      ← prod_pow_eq_pow_sum] at e
    rw [e]
    simp only [prod_mul_distrib, mul_sum]
    refine sum_congr rfl fun K _ => ?_
    ring
  -- its constant term
  have hlim := (tendsto_const_nhds (x := (-1 : ℂ) ^ (n + 1))).mul
    (tendsto_finsetProd univ fun i _ =>
      (tendsto_pow_mul_discCoeff_inv (w i)).const_mul ((w i : ℕ) : ℂ)) |>.mul
    (tendsto_finsetSum B fun K _ =>
      (tendsto_pow_mul_legCoeff_inv K h).const_mul (∏ i, ((w i : ℕ) : ℂ) ^ K i))
  have hQ1 := tendsto_nhds_unique ((Q.continuous.tendsto 0).mono_left nhdsWithin_le_nhds)
    (hlim.congr' (by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (eventually_ne_nhds zero_ne_one)] with s hs hs1
      exact (hval s hs hs1).symm))
  rw [hQ0, hlen] at hQ1
  have hprod : ∏ i, ((w i : ℕ) : ℂ) * ((-((w i : ℕ) : ℂ)) ^ ((w i : ℕ) - 1) /
      (((w i : ℕ) - 1)! : ℂ)) = (-1) ^ (∑ i, ((w i : ℕ) - 1)) *
        ∏ i, ((w i : ℕ) : ℂ) ^ (w i : ℕ) / (((w i : ℕ) - 1)! : ℂ) := by
    rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    have hp : ((w i : ℕ) : ℂ) ^ (w i : ℕ) =
        ((w i : ℕ) : ℂ) ^ ((w i : ℕ) - 1) * ((w i : ℕ) : ℂ) := by
      rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ (w i : ℕ) from (w i).pos)]
    rw [neg_pow, hp]
    ring
  have hsign : ((-1 : ℂ)) ^ d = (-1) ^ (n + 1) * (-1) ^ (∑ i, ((w i : ℕ) - 1)) := by
    rw [← pow_add, ← hsub, add_comm]
  rw [hprod, ← mul_assoc, ← hsign, mul_assoc] at hQ1
  exact mul_left_cancel₀ (pow_ne_zero d (neg_ne_zero.2 one_ne_zero)) hQ1

end GromovWitten
