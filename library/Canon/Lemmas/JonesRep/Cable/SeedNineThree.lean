import Canon.Lemmas.JonesRep.Cable.SeedModels

/-!
# The seed of the cabled model with three strands in a cable

The claim `JonesRep.Face.Dense` at three cables for the coarse model `(r, m) = (9, 3)`: the
base case of the induction on the number of cables.

The scalars of the crossing of two cables are `lam 9 3 j`, the powers of `e^{2πi/36}` with the
exponents `0, 6, 16, 30`. The sectors at three cables have `2`, `4`, `3`, `1` coarse walks (at
`ℓ = 2, 4, 6, 8`), and the word `G_0 * star G_1` has infinite order in the first three.

* In the sectors `4` and `6` the top channel occurs. In the sector `4` the quotients of the
  scalars have one coincidence, `lam 9 3 1 / lam 9 3 0 = lam 9 3 0 / lam 9 3 3`.
* In the sector `2` the top channel does not occur; the second generator has no zero entry
  there (`gen_one_apply_ne_zero`).
-/

namespace JonesRep.Cable

open Matrix

/-- The scalars of the crossing of two cables of three strands at `r = 9` as powers of
`e^{2πi/36}`. -/
theorem lam_nine_three_eq {j : ℕ} (hj : j ≤ 3) :
    lam 9 3 j =
      Complex.exp (2 * Real.pi * Complex.I / ((36 : ℕ) : ℂ)) ^ [0, 6, 16, 30].getD j 0 := by
  have h := cableEigenvalue_nine_three ⟨j, by omega⟩
  have e : (![0, 6, 16, 30] : Fin 4 → ℕ) ⟨j, by omega⟩ = [0, 6, 16, 30].getD j 0 := by
    interval_cases j <;> rfl
  rw [← e, ← h]
  rfl

/-- **The seed of the model `(9, 3)`**: the claim `Dense` for three cables of three strands at
`r = 9`. -/
theorem dense_nine_three_three : Face.Dense 9 (Adm 9 3) (lastBlock 9 3) 3 := by
  have H2 : ∀ j, j ≤ 3 → ∀ w ∈ cableSpace 9 3 2 (2 * 3 + 1 - 2 * j),
      cableBraid 9 3 2 (2 * 3 + 1 - 2 * j) 0 *ᵥ w = lam 9 3 j • w :=
    fun j hj w hw => cableBraid_mulVec_two hw hj (by norm_num)
  have hμ0 := lam_zero 9 3
  have hμE : ∀ j, j ≤ 3 → lam 9 3 j =
      Complex.exp (2 * Real.pi * Complex.I / ((36 : ℕ) : ℂ)) ^ [0, 6, 16, 30].getD j 0 :=
    fun j hj => lam_nine_three_eq hj
  have hE : ∀ j j' : Fin (3 + 1),
      [0, 6, 16, 30].getD j 0 % 36 = [0, 6, 16, 30].getD j' 0 % 36 → j = j' := by
    decide
  have hM : 0 < 36 := by norm_num
  refine Face.dense_of_sectors le_rfl (fun ℓ => ⟨fun k hk => gen_mem_unitaryGroup hk,
    fun k k' hkk hk' => gen_comm hkk hk', fun k hk => gen_braid hk⟩) ?_
    fun ℓ ℓ' hne => card_nine_three_ne le_rfl ℓ ℓ' hne
  rintro ⟨ℓ, hlt⟩ hℓ
  obtain ⟨c⟩ : Nonempty (CPath 9 3 3 ℓ) :=
    Fintype.card_pos_iff.1 (lt_of_lt_of_le Nat.zero_lt_two hℓ)
  obtain ⟨h2, h4, h6, h8⟩ := card_nine_three_three
  have hcases : ℓ = 2 ∨ ℓ = 4 ∨ ℓ = 6 ∨ ℓ = 8 := by
    have h := last_nine_three c
    omega
  rcases hcases with rfl | rfl | rfl | rfl
  · -- the sector `2`, in which the top channel does not occur
    have hne : Nonempty (CPath 9 3 3 2) := ⟨c⟩
    have hdiff : lastBlock 9 3 1 3 4 4 ≠ lastBlock 9 3 1 5 4 4 := by
      have e2 := lastBlock_one_eq_of_scalars H2 (j := 2) (by norm_num)
        (alphaLow.init 3 vertex_alphaLow)
      have e1 := lastBlock_one_eq_of_scalars H2 (j := 1) (by norm_num)
        (alphaHigh.init 5 vertex_alphaHigh)
      norm_num at e1 e2
      rw [e1, e2]
      exact fun h => absurd (scalar_injective hM hμE hE (by norm_num) (by norm_num) h)
        (by norm_num)
    refine ⟨⟨1, pow_ne_smul_one_of_three H2 hM hμE 1 (pow_ne_one_of_commutant H2 hμE hE
      (fun X h0 h1 => eq_smul_one_of_commute_gen hdiff h0 h1) h2 (v := ![16, 6]) (by decide)
      (fun f hf hB hbr hirr k hk => by
        rw [pow_one, pow_one]
        exact pow_ne_one_of_card_two_of_nine hB hbr hirr f (c := 1)
          (by rw [one_mul, star_one]) (p := ![16, 6]) rfl hf k hk))⟩,
      fun L hL hLs hLc hLn W hW hWt => mem_of_card_le_three_of_three (ℓ := 2) H2 hM hμE
        (by rw [h2]; norm_num) (fun c => ?_) (by decide) hL hLs hLc hLn hW hWt⟩
    obtain ⟨c', hc'⟩ := Fintype.exists_ne_of_one_lt_card (by rw [h2]; norm_num) c
    exact ⟨c', hc', gen_one_apply_ne_zero hc'⟩
  · -- the sector `4`, with one coincidence of quotients
    have hT : TopAdm 9 3 (3 + 1) 4 := by decide
    have hne : Nonempty (CPath 9 3 3 4) := ⟨c⟩
    exact ⟨⟨1, pow_ne_smul_one_of_three H2 hM hμE 1 (pow_ne_one_of_commutant H2 hμE hE
      (fun X h0 h1 => eq_smul_one_of_commute_of_topAdm H2 (by norm_num) (by norm_num) hμ0 hM
        hμE hE hT h0 h1) h4 (v := ![30, 16, 6, 0]) (by decide)
      (fun f hf hB hbr hirr k hk => by
        rw [pow_one, pow_one]
        exact pow_ne_one_of_card_four_of_nine hB hbr hirr f (c := 1)
          (by rw [one_mul, star_one]) hf k hk))⟩,
      fun L hL hLs hLc hLn W hW hWt => mem_of_topAdm_of_coupled H2 (by norm_num) (by norm_num)
        hμ0 hM hμE hE hT h4 (v := ![1, 0, 3, 2]) (by decide) (by decide) hL hLs hLc hLn hW
        hWt⟩
  · -- the sector `6`
    have hT : TopAdm 9 3 (3 + 1) 6 := by decide
    have hne : Nonempty (CPath 9 3 3 6) := ⟨c⟩
    exact ⟨⟨1, pow_ne_smul_one_of_three H2 hM hμE 1 (pow_ne_one_of_commutant H2 hμE hE
      (fun X h0 h1 => eq_smul_one_of_commute_of_topAdm H2 (by norm_num) (by norm_num) hμ0 hM
        hμE hE hT h0 h1) h6 (v := ![16, 6, 0]) (by decide)
      (fun f hf hB hbr hirr k hk => by
        rw [pow_one, pow_one]
        exact pow_ne_one_of_card_three_of_nine hB hbr hirr f (c := 1)
          (by rw [one_mul, star_one]) hf k hk))⟩,
      fun L hL hLs hLc hLn W hW hWt => mem_of_topAdm H2 (by norm_num) (by norm_num) hμ0 hM hμE
        hE hT (by decide) hL hLs hLc hLn hW hWt⟩
  · exact absurd (hℓ.trans_eq h8) (by norm_num)

end JonesRep.Cable
