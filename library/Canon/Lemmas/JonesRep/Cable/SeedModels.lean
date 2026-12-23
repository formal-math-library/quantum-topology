import Canon.Lemmas.JonesRep.Cable.LamPhase
import Canon.Lemmas.JonesRep.Cable.RootsOfUnitySum
import Canon.Lemmas.JonesRep.Cable.Seeds
import Canon.Lemmas.JonesRep.Cable.SpectrumRec
import Canon.Lemmas.JonesRep.Cable.WalkCount

/-!
# The seeds of the cabled models with two strands in a cable

The claim `JonesRep.Face.Dense` at three cables for the coarse models `(r, m) = (7, 2)` and
`(9, 2)`: the base cases of the induction on the number of cables.

* `dense_seven_two_three`: the model `(7, 2)`. Its sectors at three cables have `1`, `3`, `2`
  coarse walks (at `ℓ = 1, 3, 5`); the word `G_0 * star G_1` has infinite order in the last two.
* `dense_nine_two_three`: the model `(9, 2)`. Its sectors have `1`, `3`, `2`, `1` coarse walks
  (at `ℓ = 1, 3, 5, 7`); in the sector `3` the word `G_0 * star G_1` has order nine, and its
  place is taken by `G_0 ^ 3 * star G_1 ^ 3`.

The scalars of the crossing of two cables are `lam r 2 j`, powers of `e^{2πi/(4r)}` with the
exponents `4, 10, 20` resp. `4, 14, 28`.
-/

namespace JonesRep.Cable

open Matrix

/-- The scalars of the crossing of two cables of two strands at `r = 7` as powers of
`e^{2πi/28}`. -/
theorem lam_seven_two_eq {j : ℕ} (hj : j ≤ 2) :
    lam 7 2 j = Complex.exp (2 * Real.pi * Complex.I / ((28 : ℕ) : ℂ)) ^ [4, 10, 20].getD j 0 := by
  have h := cableEigenvalue_seven_two ⟨j, by omega⟩
  have e : (![4, 10, 20] : Fin 3 → ℕ) ⟨j, by omega⟩ = [4, 10, 20].getD j 0 := by
    interval_cases j <;> rfl
  rw [← e, ← h]
  rfl

/-- The scalars of the crossing of two cables of two strands at `r = 9` as powers of
`e^{2πi/36}`. -/
theorem lam_nine_two_eq {j : ℕ} (hj : j ≤ 2) :
    lam 9 2 j = Complex.exp (2 * Real.pi * Complex.I / ((36 : ℕ) : ℂ)) ^ [4, 14, 28].getD j 0 := by
  have h := cableEigenvalue_nine_two ⟨j, by omega⟩
  have e : (![4, 14, 28] : Fin 3 → ℕ) ⟨j, by omega⟩ = [4, 14, 28].getD j 0 := by
    interval_cases j <;> rfl
  rw [← e, ← h]
  rfl

/-- **The seed of the model `(7, 2)`**: the claim `Dense` for three cables of two strands at
`r = 7`. -/
theorem dense_seven_two_three : Face.Dense 7 (Adm 7 2) (lastBlock 7 2) 3 := by
  have H2 : ∀ j, j ≤ 2 → ∀ w ∈ cableSpace 7 2 2 (2 * 2 + 1 - 2 * j),
      cableBraid 7 2 2 (2 * 2 + 1 - 2 * j) 0 *ᵥ w = lam 7 2 j • w :=
    fun j hj w hw => cableBraid_mulVec_two hw hj (by norm_num)
  have hμ0 := lam_zero 7 2
  have hμE : ∀ j, j ≤ 2 → lam 7 2 j =
      Complex.exp (2 * Real.pi * Complex.I / ((28 : ℕ) : ℂ)) ^ [4, 10, 20].getD j 0 :=
    fun j hj => lam_seven_two_eq hj
  have hE : ∀ j j' : Fin (2 + 1),
      [4, 10, 20].getD j 0 % 28 = [4, 10, 20].getD j' 0 % 28 → j = j' := by
    decide
  have hM : 0 < 28 := by norm_num
  refine Face.dense_of_sectors le_rfl (fun ℓ => ⟨fun k hk => gen_mem_unitaryGroup hk,
    fun k k' hkk hk' => gen_comm hkk hk', fun k hk => gen_braid hk⟩) ?_ ?_
  · rintro ⟨ℓ, hlt⟩ hℓ
    obtain ⟨c⟩ : Nonempty (CPath 7 2 3 ℓ) :=
      Fintype.card_pos_iff.1 (lt_of_lt_of_le Nat.zero_lt_two hℓ)
    obtain ⟨h1, h3, h5⟩ := card_seven_two_three
    rcases last_seven_two c with rfl | rfl | rfl
    · exact absurd (hℓ.trans_eq h1) (by norm_num)
    · -- the sector `3`
      have hT : TopAdm 7 2 (2 + 1) 3 := by decide
      have hc : Fintype.card (CPath 7 2 3 3) = 3 := h3
      have hne : Nonempty (CPath 7 2 3 3) := Fintype.card_pos_iff.1 (by rw [hc]; decide)
      refine ⟨⟨1, pow_ne_smul_one_of_three H2 hM hμE 1 (pow_ne_one_of_commutant H2 hμE hE
        (fun X h0 h1 => eq_smul_one_of_commute_of_topAdm H2 (by norm_num) (by norm_num) hμ0 hM
          hμE hE hT h0 h1) hc (v := ![20, 10, 4]) (by decide)
        (fun f hf hB hbr hirr k hk => by
          rw [pow_one, pow_one]
          exact pow_ne_one_of_card_three_of_seven hB hbr hirr f (c := 1)
            (by rw [one_mul, star_one]) hf k hk))⟩,
        fun L hL hLs hLc hLn W hW hWt => mem_of_topAdm H2 (by norm_num) (by norm_num) hμ0 hM hμE
          hE hT (by decide) hL hLs hLc hLn hW hWt⟩
    · -- the sector `5`
      have hT : TopAdm 7 2 (2 + 1) 5 := by decide
      have hc : Fintype.card (CPath 7 2 3 5) = 2 := h5
      have hne : Nonempty (CPath 7 2 3 5) := Fintype.card_pos_iff.1 (by rw [hc]; decide)
      refine ⟨⟨1, pow_ne_smul_one_of_three H2 hM hμE 1 (pow_ne_one_of_commutant H2 hμE hE
        (fun X h0 h1 => eq_smul_one_of_commute_of_topAdm H2 (by norm_num) (by norm_num) hμ0 hM
          hμE hE hT h0 h1) hc (v := ![10, 4]) (by decide)
        (fun f hf hB hbr hirr k hk => by
          rw [pow_one, pow_one]
          exact pow_ne_one_of_card_two_of_seven hB hbr hirr f (c := 1)
            (by rw [one_mul, star_one]) (p := ![10, 4]) rfl hf k hk))⟩,
        fun L hL hLs hLc hLn W hW hWt => mem_of_topAdm H2 (by norm_num) (by norm_num) hμ0 hM hμE
          hE hT (by decide) hL hLs hLc hLn hW hWt⟩
  · exact fun ℓ ℓ' hne => card_seven_two_ne le_rfl ℓ ℓ' hne

/-- **The seed of the model `(9, 2)`**: the claim `Dense` for three cables of two strands at
`r = 9`. -/
theorem dense_nine_two_three : Face.Dense 9 (Adm 9 2) (lastBlock 9 2) 3 := by
  have H2 : ∀ j, j ≤ 2 → ∀ w ∈ cableSpace 9 2 2 (2 * 2 + 1 - 2 * j),
      cableBraid 9 2 2 (2 * 2 + 1 - 2 * j) 0 *ᵥ w = lam 9 2 j • w :=
    fun j hj w hw => cableBraid_mulVec_two hw hj (by norm_num)
  have hμ0 := lam_zero 9 2
  have hμE : ∀ j, j ≤ 2 → lam 9 2 j =
      Complex.exp (2 * Real.pi * Complex.I / ((36 : ℕ) : ℂ)) ^ [4, 14, 28].getD j 0 :=
    fun j hj => lam_nine_two_eq hj
  have hE : ∀ j j' : Fin (2 + 1),
      [4, 14, 28].getD j 0 % 36 = [4, 14, 28].getD j' 0 % 36 → j = j' := by
    decide
  have hM : 0 < 36 := by norm_num
  refine Face.dense_of_sectors le_rfl (fun ℓ => ⟨fun k hk => gen_mem_unitaryGroup hk,
    fun k k' hkk hk' => gen_comm hkk hk', fun k hk => gen_braid hk⟩) ?_ ?_
  · rintro ⟨ℓ, hlt⟩ hℓ
    obtain ⟨c⟩ : Nonempty (CPath 9 2 3 ℓ) :=
      Fintype.card_pos_iff.1 (lt_of_lt_of_le Nat.zero_lt_two hℓ)
    obtain ⟨h1, h3, h5, h7⟩ := card_nine_two_three
    rcases last_nine_two c with rfl | rfl | rfl | rfl
    · exact absurd (hℓ.trans_eq h1) (by norm_num)
    · -- the sector `3`: the cube of the word
      have hT : TopAdm 9 2 (2 + 1) 3 := by decide
      have hc : Fintype.card (CPath 9 2 3 3) = 3 := h3
      have hne : Nonempty (CPath 9 2 3 3) := Fintype.card_pos_iff.1 (by rw [hc]; decide)
      refine ⟨⟨3, pow_ne_smul_one_of_three H2 hM hμE 3 (pow_ne_one_of_commutant H2 hμE hE
        (fun X h0 h1 => eq_smul_one_of_commute_of_topAdm H2 (by norm_num) (by norm_num) hμ0 hM
          hμE hE hT h0 h1) hc (v := ![28, 14, 4]) (by decide)
        (fun f hf hB hbr hirr =>
          pow_ne_one_of_card_three_of_nine_of_cube hB hbr hirr f (c := 1)
            (by rw [one_mul, star_one]) hf))⟩,
        fun L hL hLs hLc hLn W hW hWt => mem_of_topAdm H2 (by norm_num) (by norm_num) hμ0 hM hμE
          hE hT (by decide) hL hLs hLc hLn hW hWt⟩
    · -- the sector `5`
      have hT : TopAdm 9 2 (2 + 1) 5 := by decide
      have hc : Fintype.card (CPath 9 2 3 5) = 2 := h5
      have hne : Nonempty (CPath 9 2 3 5) := Fintype.card_pos_iff.1 (by rw [hc]; decide)
      refine ⟨⟨1, pow_ne_smul_one_of_three H2 hM hμE 1 (pow_ne_one_of_commutant H2 hμE hE
        (fun X h0 h1 => eq_smul_one_of_commute_of_topAdm H2 (by norm_num) (by norm_num) hμ0 hM
          hμE hE hT h0 h1) hc (v := ![14, 4]) (by decide)
        (fun f hf hB hbr hirr k hk => by
          rw [pow_one, pow_one]
          exact pow_ne_one_of_card_two_of_nine hB hbr hirr f (c := 1)
            (by rw [one_mul, star_one]) (p := ![14, 4]) rfl hf k hk))⟩,
        fun L hL hLs hLc hLn W hW hWt => mem_of_topAdm H2 (by norm_num) (by norm_num) hμ0 hM hμE
          hE hT (by decide) hL hLs hLc hLn hW hWt⟩
    · exact absurd (hℓ.trans_eq h7) (by norm_num)
  · exact fun ℓ ℓ' hne => card_nine_two_ne le_rfl ℓ ℓ' hne (fun h => absurd h (by norm_num))
      fun h => absurd h (by norm_num)

end JonesRep.Cable
