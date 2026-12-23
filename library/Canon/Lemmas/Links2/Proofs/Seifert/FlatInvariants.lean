import Canon.Lemmas.Links2.Proofs.Seifert.CotangentSum
import Canon.Lemmas.Links2.Proofs.Seifert.Labels

/-!
# Invariants of the flat connections on Brieskorn homology spheres

The proofs compute the invariants of a flat `SU(2)` connection from the rotation numbers of the
exceptional fibres, the official formulas compute them from the loops around these fibres. On a
homology sphere, `p₀ p₁ p₂ ∑ q k / p k = 1`, and for labels with the same traces they agree:

* `Published2.Links.Seifert.exists_csValue_eq`: the Chern–Simons invariants, modulo `1`;
* `Published2.Links.Seifert.exists_flowValue_eq`: the spectral flows, modulo `4`;
* `Published2.Links.Seifert.amplitude_eq_sqrtTorsion`: the roots of the torsion;
* `Published2.Links.Seifert.sum_summand_eq_stationaryPhase`: the leading terms of the Witten
  invariant, sums over all irreducible connections.
-/

open Real Gauge.SeifertLeadingTerm

namespace Published2.Links.Seifert

open Published2.Seifert

variable {p : Fin 3 → ℕ} {q : Fin 3 → ℤ}

/-- The equation of the homology spheres, in integers. -/
theorem sum_eq_one (hP : (∏ k, (p k : ℚ)) * eulerSum p q = 1) :
    (∀ k, 0 < p k) ∧ q 0 * (p 1 * p 2) + q 1 * (p 0 * p 2) + q 2 * (p 0 * p 1) = 1 := by
  have h0 : ∀ k, 0 < p k := fun k => Nat.pos_of_ne_zero fun h => by
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by rw [h, Nat.cast_zero]), zero_mul] at hP
    exact zero_ne_one hP
  have h1 : ∀ k, (p k : ℚ) ≠ 0 := fun k => by exact_mod_cast (h0 k).ne'
  refine ⟨h0, ?_⟩
  rw [eulerSum, Fin.sum_univ_three, Fin.prod_univ_three] at hP
  have a := h1 0
  have b := h1 1
  have c := h1 2
  field_simp at hP
  have hP' : (q 0 : ℚ) * (p 1 * p 2) + q 1 * (p 0 * p 2) + q 2 * (p 0 * p 1) = 1 := by
    linarith
  exact_mod_cast hP'

/-- The angles of a class and of its official label agree up to sign and multiples of `2π`. -/
theorem exists_lift {d : ℕ × (Fin 3 → ℕ)} {c : Fin 2 × (Fin 3 → ℕ)} (hp : ∀ k, 0 < p k)
    (h : SameTraces p q d c) (k : Fin 3) :
    ∃ u t : ℤ, (u = d.2 k ∨ u = -d.2 k) ∧ (p k - c.2 k : ℤ) = u * q k + 2 * p k * t := by
  obtain ⟨t, ht | ht⟩ := (cos_eq_cos_iff_exists (hp k) _ _).1 ((halfTrace_eq_iff k).1 (h.2 k))
  · exact ⟨_, t, .inl rfl, ht⟩
  · exact ⟨_, t, .inr rfl, by rw [ht]; ring⟩

/-- **The Chern–Simons invariants** agree modulo the integers. -/
theorem exists_csValue_eq (hP : (∏ k, (p k : ℚ)) * eulerSum p q = 1) {d : ℕ × (Fin 3 → ℕ)}
    {c : Fin 2 × (Fin 3 → ℕ)} (hd : d ∈ classes p q) (h : SameTraces p q d c) :
    ∃ N : ℤ, csValue p q d = chernSimonsInvariant p c.2 + N := by
  obtain ⟨hp, rel⟩ := sum_eq_one hP
  choose u t hu ht using exists_lift hp h
  have hs : ∀ k, ∃ s : ℤ, u k = d.1 + 2 * s := fun k => by
    have := ((mem_classes.1 hd).2.1 k).2.2
    rcases hu k with h | h
    · exact ⟨d.2 k / 2, by omega⟩
    · exact ⟨-d.1 - d.2 k / 2, by omega⟩
  choose s hs using hs
  have hv : ∀ k, (d.2 k : ℤ) ^ 2 = u k ^ 2 := fun k => by
    rcases hu k with h | h <;> rw [h]
    ring
  have hp' : ∀ k, (p k : ℝ) ≠ 0 := fun k => by exact_mod_cast (hp k).ne'
  have a := hp' 0
  have b := hp' 1
  have c' := hp' 2
  have h1 : csValue p q d = -((q 0 * (d.2 0 : ℤ) ^ 2 * (p 1 * p 2) + q 1 * (d.2 1 : ℤ) ^ 2 *
      (p 0 * p 2) + q 2 * (d.2 2 : ℤ) ^ 2 * (p 0 * p 1) : ℤ) : ℝ) / (4 * (p 0 * p 1 * p 2)) := by
    rw [csValue, Fin.sum_univ_three]
    push_cast
    field_simp
    try ring
  have h2 : (chernSimonsInvariant p c.2 : ℝ) = -(((p 0 * p 1 * p 2 + c.2 0 * (p 1 * p 2) + c.2 1 *
      (p 0 * p 2) + c.2 2 * (p 0 * p 1)) ^ 2 : ℤ) : ℝ) / (4 * (p 0 * p 1 * p 2)) := by
    rw [chernSimonsInvariant, Fin.sum_univ_three, Fin.prod_univ_three]
    push_cast
    field_simp
    try ring
  have hl : ∀ k, (c.2 k : ℤ) = p k - (u k * q k + 2 * p k * t k) := fun k => by
    rw [← ht]
    ring
  have key : ∃ N : ℤ, (p 0 * p 1 * p 2 + c.2 0 * (p 1 * p 2) + c.2 1 * (p 0 * p 2) +
      c.2 2 * (p 0 * p 1) : ℤ) ^ 2 = q 0 * (d.2 0 : ℤ) ^ 2 * (p 1 * p 2) + q 1 * (d.2 1 : ℤ) ^ 2 *
      (p 0 * p 2) + q 2 * (d.2 2 : ℤ) ^ 2 * (p 0 * p 1) + 4 * (p 0 * p 1 * p 2) * N := by
    let T := t 0 + t 1 + t 2
    let S := u 0 * q 0 * (p 1 * p 2) + u 1 * q 1 * (p 0 * p 2) + u 2 * q 2 * (p 0 * p 1)
    refine ⟨4 * (p 0 * p 1 * p 2) - 2 * (S + 2 * (p 0 * p 1 * p 2) * T) + T * S +
      p 0 * p 1 * p 2 * T ^ 2 - (q 0 * q 1 * p 2 * (s 0 - s 1) ^ 2 +
        q 0 * q 2 * p 1 * (s 0 - s 2) ^ 2 + q 1 * q 2 * p 0 * (s 1 - s 2) ^ 2), ?_⟩
    simp only [hl, hv, hs, S, T]
    linear_combination (q 0 * (d.1 + 2 * s 0) ^ 2 * (p 1 * p 2) + q 1 * (d.1 + 2 * s 1) ^ 2 *
      (p 0 * p 2) + q 2 * (d.1 + 2 * s 2) ^ 2 * (p 0 * p 1)) * rel
  obtain ⟨N, hN⟩ := key
  refine ⟨N, ?_⟩
  rw [h1, h2, hN]
  push_cast
  field_simp
  ring

/-- The product of the two other multiplicities. -/
def cofactor (p : Fin 3 → ℕ) : Fin 3 → ℤ :=
  ![p 1 * p 2, p 0 * p 2, p 0 * p 1]

/-- The quotient of `cofactor p k * q k - 1` by `p k`. -/
def quotient (p : Fin 3 → ℕ) (q : Fin 3 → ℤ) : Fin 3 → ℤ :=
  ![-(q 1 * p 2 + q 2 * p 1), -(q 0 * p 2 + q 2 * p 0), -(q 0 * p 1 + q 1 * p 0)]

theorem mul_cofactor (k : Fin 3) : (p k : ℤ) * cofactor p k = p 0 * p 1 * p 2 := by
  revert k
  simp only [Fin.forall_fin_succ, cofactor]
  refine ⟨?_, ?_, ?_, fun i => i.elim0⟩ <;> simp <;> ring

theorem cofactor_mul (rel : q 0 * (p 1 * p 2) + q 1 * (p 0 * p 2) + q 2 * (p 0 * p 1) = 1)
    (k : Fin 3) : cofactor p k * q k = 1 + p k * quotient p q k := by
  revert k
  simp only [Fin.forall_fin_succ, cofactor, quotient]
  refine ⟨?_, ?_, ?_, fun i => i.elim0⟩ <;> simp <;> linear_combination rel

/-- The absolute value of the sine has the period `π`. -/
theorem abs_sin_add_int_mul_pi (x : ℝ) (n : ℤ) : |sin (x + n * π)| = |sin x| := by
  rw [sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]

/-- **The square roots of the torsion** agree. -/
theorem amplitude_eq_sqrtTorsion (hP : (∏ k, (p k : ℚ)) * eulerSum p q = 1) {d : ℕ × (Fin 3 → ℕ)}
    {c : Fin 2 × (Fin 3 → ℕ)} (h : SameTraces p q d c) : amplitude p d = sqrtTorsion p c.2 := by
  obtain ⟨hp, rel⟩ := sum_eq_one hP
  choose u t hu ht using exists_lift hp h
  have key : ∀ k, |sin (π * (∏ i, (p i : ℝ)) * c.2 k / p k ^ 2)| = |sin (π * d.2 k / p k)| := by
    intro k
    have hk : (p k : ℝ) ≠ 0 := by exact_mod_cast (hp k).ne'
    have h1 : (∏ i, (p i : ℝ)) = p k * cofactor p k := by
      rw [Fin.prod_univ_three]
      exact_mod_cast (mul_cofactor k).symm
    have h2 : (cofactor p k : ℝ) * q k = 1 + p k * quotient p q k := by
      exact_mod_cast cofactor_mul rel k
    have h3 : (p k - c.2 k : ℝ) = u k * q k + 2 * p k * t k := by exact_mod_cast ht k
    have h4 : π * (∏ i, (p i : ℝ)) * c.2 k / p k ^ 2 = -(π * u k / p k) +
        (cofactor p k - quotient p q k * u k - 2 * cofactor p k * t k : ℤ) * π := by
      rw [h1]
      push_cast
      field_simp
      linear_combination -u k * h2 - cofactor p k * h3
    rw [h4, abs_sin_add_int_mul_pi, sin_neg, abs_neg]
    rcases hu k with h | h <;> rw [h]
    · simp
    · push_cast
      rw [mul_neg, neg_div, sin_neg, abs_neg]
  rw [amplitude, sqrtTorsion, Finset.prod_congr rfl fun k _ => key k, Finset.prod_div_distrib,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Real.sqrt_prod _ fun k _ => Nat.cast_nonneg _]
  ring

/-- The number `e` of the spectral flow, modulo a multiplicity. -/
theorem exists_sum_eq (hp : ∀ k, 0 < p k) (l : Fin 3 → ℕ) (k : Fin 3) : ∃ E : ℤ,
    (∏ j, (p j : ℝ)) * ∑ j, (p j - l j : ℝ) / p j =
      cofactor p k * (p k - l k : ℤ) + p k * E := by
  have hk : ∀ k, (p k : ℝ) ≠ 0 := fun k => by exact_mod_cast (hp k).ne'
  have a := hk 0
  have b := hk 1
  have c := hk 2
  have h : (∏ j, (p j : ℝ)) * ∑ j, (p j - l j : ℝ) / p j = (p 0 - l 0) * (p 1 * p 2) +
      (p 1 - l 1) * (p 0 * p 2) + (p 2 - l 2) * (p 0 * p 1) := by
    rw [Fin.sum_univ_three, Fin.prod_univ_three]
    field_simp
  rw [h]
  revert k
  simp only [Fin.forall_fin_succ, cofactor]
  refine ⟨⟨(p 1 - l 1) * p 2 + (p 2 - l 2) * p 1, ?_⟩, ⟨(p 0 - l 0) * p 2 + (p 2 - l 2) * p 0, ?_⟩,
    ⟨(p 0 - l 0) * p 1 + (p 1 - l 1) * p 0, ?_⟩, fun i => i.elim0⟩ <;> simp <;> ring

/-- The sum of cotangents of one exceptional fibre in the spectral flow. -/
theorem exists_sum_cot_eq (hp : ∀ k, 0 < p k)
    (rel : q 0 * (p 1 * p 2) + q 1 * (p 0 * p 2) + q 2 * (p 0 * p 1) = 1) {l : Fin 3 → ℕ}
    (hl : ∀ k, 0 < l k ∧ l k < p k) (k : Fin 3) : ∃ N : ℤ, 2 / p k * ∑ i ∈ Finset.Ico 1 (p k),
      cot (i * (∏ j, (p j : ℝ)) * π / p k ^ 2) * cot (i * π / p k) *
        sin (i * ((∏ j, (p j : ℝ)) * ∑ j, (p j - l j : ℝ) / p j) * π / p k) ^ 2 =
      2 * (p k - l k : ℤ) - 1 - 2 * cofactor p k * (p k - l k : ℤ) ^ 2 / p k +
        2 * (cofactor p k * (p k - l k) / p k : ℤ) + 4 * N := by
  have hk : ∀ k, (p k : ℝ) ≠ 0 := fun k => by exact_mod_cast (hp k).ne'
  have h1 : (∏ i, (p i : ℝ)) = p k * cofactor p k := by
    rw [Fin.prod_univ_three]
    exact_mod_cast (mul_cofactor k).symm
  have hco : IsCoprime (cofactor p k) (p k) :=
    ⟨q k, -quotient p q k, by linear_combination cofactor_mul rel k⟩
  obtain ⟨N, hN⟩ := exists_cotSum_eq (n := p k - l k) hco (by have := hl k; omega)
    (by have := hl k; omega)
  obtain ⟨E, hE⟩ := exists_sum_eq hp l k
  refine ⟨N, ?_⟩
  rw [Nat.cast_sub (hl k).2.le, Nat.cast_sub (hl k).2.le] at hN
  push_cast at hN ⊢
  rw [← hN, hE, h1, cotSum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have e1 : (i * (p k * cofactor p k) * π / p k ^ 2 : ℝ) = i * cofactor p k * π / p k := by
    have := hk k
    field_simp
  have e2 : (i * (cofactor p k * (p k - l k : ℤ) + p k * E) * π / p k : ℝ) =
      i * (cofactor p k * (p k - l k : ℤ)) * π / p k + (i * E : ℤ) * π := by
    have := hk k
    push_cast
    field_simp
  rw [e1, e2, ← sq_abs (sin (_ + _)), abs_sin_add_int_mul_pi, sq_abs]

/-- The two roundings of one exceptional fibre have the same parity. -/
theorem exists_ediv_add_ediv_eq {p v l m : ℕ} {A q C u t : ℤ} (hv : 0 < v ∧ v < p ∧ v % 2 = m)
    (hl : 0 < l ∧ l < p) (hA : A * q = 1 + p * C) (hu : u = v ∨ u = -v)
    (ht : (p - l : ℤ) = u * q + 2 * p * t) :
    ∃ M : ℤ, (v * q / p + A * (p - l) / p : ℤ) + (p - l) = m * (C + q) + 2 * M := by
  obtain ⟨s, hs⟩ : ∃ s : ℤ, (v : ℤ) = m + 2 * s := ⟨v / 2, by omega⟩
  have hp : (0 : ℤ) < p := by omega
  rcases hu with rfl | rfl
  · have h1 : (v * q / p : ℤ) = -2 * t :=
      ((Int.ediv_emod_unique (r := p - l) hp).2 ⟨by linarith, by omega, by omega⟩).1
    have h2 : (A * (p - l) / p : ℤ) = C * v + 2 * A * t :=
      ((Int.ediv_emod_unique (r := v) hp).2 ⟨by linear_combination -v * hA - A * ht, by omega,
        by omega⟩).1
    exact ⟨-t + C * s + A * t + s * q + p * t, by rw [h1, h2, ht, hs]; ring⟩
  · have h1 : (v * q / p : ℤ) = 2 * t - 1 :=
      ((Int.ediv_emod_unique (r := l) hp).2 ⟨by linarith, by omega, by omega⟩).1
    have h2 : (A * (p - l) / p : ℤ) = -C * v + 2 * A * t - 1 :=
      ((Int.ediv_emod_unique (r := p - v) hp).2 ⟨by linear_combination v * hA - A * ht, by omega,
        by omega⟩).1
    exact ⟨t - 1 - C * (m + s) + A * t - (m + s) * q + p * t, by rw [h1, h2, ht, hs]; ring⟩

/-- The parity that enters the spectral flow. -/
theorem exists_sum_quotient_eq
    (rel : q 0 * (p 1 * p 2) + q 1 * (p 0 * p 2) + q 2 * (p 0 * p 1) = 1) :
    ∃ L : ℤ, ∑ k, (quotient p q k + q k) = 2 * L + 1 := by
  have h : ∀ a b c x y z : ZMod 2, x * (b * c) + y * (a * c) + z * (a * b) = 1 →
      -(y * c + z * b) + x + (-(x * c + z * a) + y) + (-(x * b + y * a) + z) = 1 := by decide
  have h1 := h (p 0) (p 1) (p 2) (q 0) (q 1) (q 2)
    (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 2) rel)
  have h2 : ((∑ k, (quotient p q k + q k) - 1 : ℤ) : ZMod 2) = 0 := by
    rw [Fin.sum_univ_three]
    simp only [quotient, Matrix.cons_val]
    push_cast
    linear_combination h1
  obtain ⟨L, hL⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h2
  exact ⟨L, by push_cast at hL; linarith⟩

/-- **The spectral flows** agree modulo four. -/
theorem exists_flowValue_eq (hP : (∏ k, (p k : ℚ)) * eulerSum p q = 1) {d : ℕ × (Fin 3 → ℕ)}
    {c : Fin 2 × (Fin 3 → ℕ)} (hd : d ∈ classes p q) (hc' : c ∈ flatLabels p q)
    (h : SameTraces p q d c) : ∃ N : ℤ, flowValue p q d = spectralFlow p c.2 + 4 * N := by
  obtain ⟨hp, rel⟩ := sum_eq_one hP
  have hc := lt_of_mem_flatLabels hc'
  have hd' := (mem_classes.1 hd).2.1
  choose u t hu ht using exists_lift hp h
  choose M hM using fun k =>
    exists_ediv_add_ediv_eq (hd' k) (hc k) (cofactor_mul rel k) (hu k) (ht k)
  choose K hK using exists_sum_cot_eq hp rel hc
  obtain ⟨L, hL⟩ := exists_sum_quotient_eq rel
  have h0 : 0 < eulerSum p q := by
    by_contra h'
    have := mul_nonpos_of_nonneg_of_nonpos (Finset.prod_nonneg fun k _ => Nat.cast_nonneg (p k) :
      0 ≤ ∏ k, (p k : ℚ)) (not_lt.1 h')
    rw [hP] at this
    exact absurd this (by norm_num)
  have h1 : ∀ k, ((d.2 k : ℤ) - 1) / p k = 0 := fun k =>
    Int.ediv_eq_zero_of_lt (by have := hd' k; omega) (by have := hd' k; omega)
  have h2 : ∀ k, (p k : ℝ) ≠ 0 := fun k => by exact_mod_cast (hp k).ne'
  have a := h2 0
  have b := h2 1
  have e := h2 2
  have h3 : 2 * ((∏ j, (p j : ℝ)) * ∑ j, (p j - c.2 j : ℝ) / p j) ^ 2 / ∏ j, (p j : ℝ) =
      ∑ k, 2 * (cofactor p k : ℝ) * (p k - c.2 k : ℤ) ^ 2 / p k +
        4 * ((p 0 - c.2 0) * (p 1 - c.2 1) * p 2 + (p 0 - c.2 0) * (p 2 - c.2 2) * p 1 +
          (p 1 - c.2 1) * (p 2 - c.2 2) * p 0 : ℤ) := by
    rw [Fin.prod_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [cofactor, Matrix.cons_val]
    push_cast
    field_simp
    ring
  have h4 : ∀ k, ((d.2 k * q k / p k : ℤ) : ℝ) + (cofactor p k * (p k - c.2 k) / p k : ℤ) +
      (p k - c.2 k : ℤ) = d.1 * (quotient p q k + q k) + 2 * M k := fun k => by
    exact_mod_cast hM k
  have h5 : (quotient p q 0 + q 0 + (quotient p q 1 + q 1) + (quotient p q 2 + q 2) : ℝ) =
      2 * L + 1 := by
    rw [Fin.sum_univ_three] at hL
    exact_mod_cast hL
  refine ⟨1 + 2 * d.1 + d.1 * L + (M 0 + M 1 + M 2) + ((p 0 - c.2 0) * (p 1 - c.2 1) * p 2 +
    (p 0 - c.2 0) * (p 2 - c.2 2) * p 1 + (p 1 - c.2 1) * (p 2 - c.2 2) * p 0) +
      (K 0 + K 1 + K 2), ?_⟩
  simp only [flowValue, spectralFlow, if_pos h0, h1, hK, h3]
  have h40 := h4 0
  have h41 := h4 1
  have h42 := h4 2
  simp only [Fin.sum_univ_three]
  push_cast at h40 h41 h42 ⊢
  linear_combination 2 * h40 + 2 * h41 + 2 * h42 + 2 * d.1 * h5

/-- The contributions of a flat connection to the leading term at the level `k` agree. -/
theorem summand_eq (hP : (∏ k, (p k : ℚ)) * eulerSum p q = 1) {d : ℕ × (Fin 3 → ℕ)}
    {c : Fin 2 × (Fin 3 → ℕ)} (hd : d ∈ classes p q) (hc : c ∈ flatLabels p q)
    (h : SameTraces p q d c) (k : ℕ) : summand p q d (k + 2) =
      sqrtTorsion p c.2 * Complex.exp (-2 * π * Complex.I * spectralFlow p c.2 / 4) *
        Complex.exp (2 * π * Complex.I * (k + 2) * chernSimonsInvariant p c.2) := by
  obtain ⟨N, hN⟩ := exists_csValue_eq hP hd h
  obtain ⟨F, hF⟩ := exists_flowValue_eq hP hd hc h
  have h1 : Complex.exp (2 * π * Complex.I * csValue p q d * (k + 2)) =
      Complex.exp (2 * π * Complex.I * (k + 2) * chernSimonsInvariant p c.2) := by
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨N * (k + 2), ?_⟩
    rw [hN]
    push_cast
    ring
  have h2 : (-Complex.I) ^ flowValue p q d =
      Complex.exp (-2 * π * Complex.I * spectralFlow p c.2 / 4) := by
    rw [← Complex.exp_neg_pi_div_two_mul_I, ← Complex.exp_int_mul]
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-F, ?_⟩
    have hF' : (flowValue p q d : ℂ) = spectralFlow p c.2 + 4 * F := by exact_mod_cast hF
    rw [hF']
    push_cast
    ring
  rw [summand, h1, h2, amplitude_eq_sqrtTorsion hP h]
  ring

/-- **The leading terms** of the Witten invariant at the level `k` agree. -/
theorem sum_summand_eq_stationaryPhase (hP : (∏ k, (p k : ℚ)) * eulerSum p q = 1) (k : ℕ) :
    1 / 2 * Complex.exp (-3 * π * Complex.I / 4) * ∑ d ∈ classes p q, summand p q d (k + 2) =
      stationaryPhase p q k := by
  have hpq : ∀ k, IsCoprime (p k : ℤ) (q k) := fun k =>
    ⟨-quotient p q k, cofactor p k, by linear_combination cofactor_mul (sum_eq_one hP).2 k⟩
  refine congrArg _ (Finset.sum_bij (fun d hd => (existsUnique_mem_flatLabels hpq hd).choose)
    (fun d hd => (existsUnique_mem_flatLabels hpq hd).choose_spec.1.1) (fun d hd d' hd' e => ?_)
    (fun c hc => ?_) fun d hd => ?_)
  · obtain ⟨⟨h1, h2⟩, -⟩ := (existsUnique_mem_flatLabels hpq hd).choose_spec
    obtain ⟨⟨-, h3⟩, -⟩ := (existsUnique_mem_flatLabels hpq hd').choose_spec
    exact (existsUnique_mem_classes hpq h1).unique ⟨hd, h2⟩ ⟨hd', e ▸ h3⟩
  · obtain ⟨d, ⟨hd, h⟩, -⟩ := existsUnique_mem_classes hpq hc
    exact ⟨d, hd, (existsUnique_mem_flatLabels hpq hd).unique
      (existsUnique_mem_flatLabels hpq hd).choose_spec.1 ⟨hc, h⟩⟩
  · obtain ⟨⟨h1, h2⟩, -⟩ := (existsUnique_mem_flatLabels hpq hd).choose_spec
    exact summand_eq hP hd h1 h2 k

end Published2.Links.Seifert
