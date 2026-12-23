/-
The reduced homology of the left-handed trefoil.
-/
import Canon.Lemmas.FurtherTheory.ReducedHomology.ConeParity
import Canon.Lemmas.Soergel.Symmetrizer.TwoStrands
import Canon.Lemmas.Soergel.Symmetrizer.Invertible
import Canon.Lemmas.Soergel.Yified.ReducedRanks

/-!
# The reduced homology of the left-handed trefoil

The symmetrizer on two strands is a mapping cone of a map `F(σ⁻¹) → F(σ)` up to shifts, and it
absorbs inverse crossings.  Tensoring with two of them gives a cone of a map `F(σ⁻³) → F(σ⁻¹)`
that is a shift of the symmetrizer, and parity gives the ranks of the triply graded homology of
`σ⁻³`, hence those of the reduced homology of its closure.

## Main results

* `FurtherTheory.finrank_HHH_rouquierEH_leftTrefoil`: the triply graded homology of `σ⁻³`.
* `FurtherTheory.finrank_reducedPiece_leftTrefoil`: `a⁻² q² + a⁻² q⁻² t⁻² + a⁻⁴ t⁻³`.
-/

noncomputable section

namespace FurtherTheory

open Soergel BimoduleComplex Crossing

section Cone

variable (k : Type) [CommRing k]

/-- The symmetrizer on two strands is a mapping cone of a map between the two crossings. -/
theorem isCone_psiZeroCone (n : ℕ) (i : Fin (n - 1)) :
    IsCone (psiZeroCone k n i) ((negativeEH k n i).shift 2 0) (positiveEH k n i) :=
  isCone_iff_exists_mcone.2 ⟨_, psiZero_isChainMap k n i, HtpyEquiv.refl _⟩

/-- A shift of the symmetrizer is a mapping cone of a map from `F(σ⁻³)` to `F(σ⁻¹)`. -/
theorem isCone_rouquierEH_leftTrefoil :
    IsCone ((psiZeroCone k 2 0).shift 2 (-2))
      ((rouquierEH k 2 [(0, false), (0, false), (0, false)]).shift 2 0) (negativeEH k 2 0) := by
  have hP : HtpyEquiv ((negativeEH k 2 0).tensor (psiZeroCone k 2 0))
      ((psiZeroCone k 2 0).shift 1 (-1)) :=
    htpyEquiv_negativeEH_tensor_of_contractible 0 (contractible_soergel_tensor_psiZeroCone k 2 0)
  have hN : HtpyEquiv (negativeEH k 2 0) (rouquierEH k 2 [(0, false)]) :=
    (HtpyEquiv.rightUnit (negativeEH k 2 0)).symm
  refine ((((isCone_psiZeroCone k 2 0).tensorLeft (negativeEH k 2 0)).tensorLeft
    (negativeEH k 2 0)).congr ?_ ?_).of_htpyEquiv ?_
  · exact (((HtpyEquiv.refl _).tensor (HtpyEquiv.tensorShift _ _ 2 0)).trans
      (HtpyEquiv.tensorShift _ _ 2 0)).trans
        (((HtpyEquiv.refl _).tensor ((HtpyEquiv.refl _).tensor hN)).shift 2 0)
  · exact ((HtpyEquiv.refl _).tensor (htpyEquiv_negativeEH_tensor_positiveEH k 2 0)).trans
      (HtpyEquiv.rightUnit _)
  · exact ((((HtpyEquiv.refl _).tensor hP).trans (HtpyEquiv.tensorShift _ _ 1 (-1))).trans
      ((hP.shift 1 (-1)).trans (HtpyEquiv.shift_shift _ 1 (-1) 1 (-1) rfl rfl))).symm

/-- The homology of a negative crossing in the normalisation of Elias and Hogancamp. -/
theorem nonempty_HHH_negativeEH_equiv (a j b : ℤ) :
    Nonempty (HHH (negativeEH k 2 0) a j b ≃ₗ[k] HHH (negativeHM k 2 0) (a + -1) j (b + 1)) := by
  obtain ⟨e₁⟩ := HHH.nonempty_linearEquiv_shift (negativeEH k 2 0) (-1) 1 (a + -1) j (b + 1) a b
    (by ring) (by ring)
  obtain ⟨e₂⟩ := (negativeEH_shift k 2 0).homotopyEquivalent.nonempty_linearEquiv_HHH (a + -1) j
    (b + 1)
  exact ⟨e₁.symm.trans e₂⟩

/-- The homology of a positive crossing in the normalisation of Elias and Hogancamp. -/
theorem nonempty_HHH_positiveEH_equiv (a j b : ℤ) :
    Nonempty (HHH (positiveEH k 2 0) a j b ≃ₗ[k] HHH (positiveHM k 2 0) (a + 1) j (b + -1)) := by
  obtain ⟨e₁⟩ := HHH.nonempty_linearEquiv_shift (positiveEH k 2 0) 1 (-1) (a + 1) j (b + -1) a b
    (by ring) (by ring)
  obtain ⟨e₂⟩ := (positiveEH_shift k 2 0).homotopyEquivalent.nonempty_linearEquiv_HHH (a + 1) j
    (b + -1)
  exact ⟨e₁.symm.trans e₂⟩

/-- The homology of a negative crossing is free and lies in even degrees. -/
theorem isFreeOfParity_negativeEH : HHH.IsFreeOfParity (negativeEH k 2 0) 0 := by
  have h : HHH.IsFreeOfParity (negativeHM k 2 0) (-1) := fun a j b =>
    ⟨free_HHH_negativeHM k a j b, finite_HHH_negativeHM k a j b, fun hb =>
      HHH_negativeHM_subsingleton k fun h => by
        rw [h.1] at hb
        exact absurd hb (by decide)⟩
  exact h.of_linearEquiv (-1) 1 (nonempty_HHH_negativeEH_equiv k)

/-- The homology of a positive crossing is free and lies in odd degrees. -/
theorem isFreeOfParity_positiveEH : HHH.IsFreeOfParity (positiveEH k 2 0) (0 + 1) := by
  have h : HHH.IsFreeOfParity (positiveHM k 2 0) 2 := fun a j b =>
    ⟨free_HHH_positiveHM k a j b, finite_HHH_positiveHM k a j b, fun hb =>
      HHH_positiveHM_subsingleton k fun h => by
        rw [h.1] at hb
        exact absurd hb (by decide)⟩
  exact h.of_linearEquiv 1 (-1) (nonempty_HHH_positiveEH_equiv k)

/-- The ranks of the homology of a negative crossing. -/
theorem finrank_HHH_negativeEH [Nontrivial k] (a j b : ℤ) :
    Module.finrank k (HHH (negativeEH k 2 0) a j b) =
      if b = 0 ∧ (j = 1 ∨ j = 2) ∧ 0 ≤ a + 2 * j + 1 ∧ Odd a then 1 else 0 := by
  obtain ⟨e⟩ := nonempty_HHH_negativeEH_equiv k a j b
  rw [e.finrank_eq, finrank_HHH_negativeHM]
  simp only [Int.even_iff, Int.odd_iff]
  congr 1
  exact propext (by omega)

/-- The ranks of the homology of a positive crossing. -/
theorem finrank_HHH_positiveEH [Nontrivial k] (a j b : ℤ) :
    Module.finrank k (HHH (positiveEH k 2 0) a j b) =
      if b = 1 ∧ (j = 0 ∨ j = 1) ∧ 0 ≤ a + 2 * j + 1 ∧ Odd a then 1 else 0 := by
  obtain ⟨e⟩ := nonempty_HHH_positiveEH_equiv k a j b
  rw [e.finrank_eq, finrank_HHH_positiveHM]
  simp only [Int.even_iff, Int.odd_iff]
  congr 1
  exact propext (by omega)

/-- **The triply graded homology of `σ⁻³`** on two strands, in the normalisation of Elias and
Hogancamp, has the ranks of three shifted copies of the homology of the unknot. -/
theorem finrank_HHH_rouquierEH_leftTrefoil [Nontrivial k] (a j b : ℤ) :
    Module.finrank k (HHH (rouquierEH k 2 [(0, false), (0, false), (0, false)]) a j b) =
      (if b = 0 ∧ (j = 0 ∨ j = 1) ∧ 0 ≤ a + 1 + 2 * j ∧ Even (a + 1) then 1 else 0) +
        (if b + 2 = 0 ∧ (j - 1 = 0 ∨ j - 1 = 1) ∧ 0 ≤ a + 1 + 2 * (j - 1) ∧ Even (a + 1)
          then 1 else 0) +
        (if b = 0 ∧ (j - 1 = 0 ∨ j - 1 = 1) ∧ 0 ≤ a + 5 + 2 * (j - 1) ∧ Even (a + 5)
          then 1 else 0) := by
  have hN := isFreeOfParity_negativeEH k
  have eN := fun a j b : ℤ => HHH.nonempty_linearEquiv_shift (negativeEH k 2 0) 2 0 a j b
    (a + -2) (b + 0) (by ring) (by ring)
  obtain ⟨hP, rP⟩ := isFreeOfParity_cone (isCone_psiZeroCone k 2 0) (hN.of_linearEquiv (-2) 0 eN)
    (isFreeOfParity_positiveEH k)
  have eP := fun a j b : ℤ => HHH.nonempty_linearEquiv_shift (psiZeroCone k 2 0) 2 (-2) a j b
    (a + -2) (b + 2) (by ring) (by ring)
  obtain ⟨-, rM⟩ := isFreeOfParity_source (p := 2) (isCone_rouquierEH_leftTrefoil k)
    (hP.of_linearEquiv (-2) 2 eP) fun a j b => ⟨(hN a j b).1, (hN a j b).2.1, fun hb =>
      (hN a j b).2.2 (by rw [Int.odd_iff] at hb ⊢; omega)⟩
  obtain ⟨e₁⟩ := HHH.nonempty_linearEquiv_shift
    (rouquierEH k 2 [(0, false), (0, false), (0, false)]) 2 0 (a + 2) j b a b (by ring) (by ring)
  obtain ⟨e₂⟩ := eP (a + 2) j (b - 1)
  obtain ⟨e₃⟩ := eN (a + 2 + -2) j (b - 1 + 2 + 1)
  rw [← e₁.finrank_eq, rM, e₂.finrank_eq, rP, e₃.finrank_eq, finrank_HHH_negativeEH,
    finrank_HHH_negativeEH, finrank_HHH_positiveEH]
  simp only [Int.even_iff, Int.odd_iff]
  split_ifs <;> omega

end Cone

/-- **The reduced homology of the left-handed trefoil**: `a⁻² q² + a⁻² q⁻² t⁻² + a⁻⁴ t⁻³`. -/
theorem finrank_reducedPiece_leftTrefoil (k : Type) [Field k] [CharZero k] (a q t : ℤ) :
    Module.finrank k ↥(reducedPiece k 2 (List.replicate 3 (0, false)) 0 a q t) =
      if (a, q, t) = (-2, 2, 0) ∨ (a, q, t) = (-2, -2, -2) ∨ (a, q, t) = (-4, 0, -3)
        then 1 else 0 := by
  let w : List (Fin (2 - 1) × Bool) := [(0, false), (0, false), (0, false)]
  show Module.finrank k ↥(reducedPiece k 2 w 0 a q t) = _
  have he : Multiplicative.toAdd
      (Braid.BraidGroup.exponentSum 2 (Braid.BraidGroup.mk 2 (FreeGroup.mk w))) = -3 := by
    rw [Braid.BraidGroup.toAdd_exponentSum_mk]; rfl
  have hσ : ∀ i, (Braid.BraidGroup.toPerm 2
      (Braid.BraidGroup.mk 2 (FreeGroup.mk w)))⁻¹.SameCycle 0 i := fun i => by
    rw [← Braid.strandPerm_eq_toPerm_inv]
    fin_cases i
    · exact Equiv.Perm.SameCycle.refl _ _
    · exact ⟨1, by decide⟩
  by_cases ha : ∃ j : ℤ, 2 * j - 4 = a
  swap
  · rw [reducedPiece_eq_bot_of_parity 0 he (fun j h => ha ⟨j, by omega⟩), finrank_bot, if_neg]
    simp only [Prod.mk.injEq]
    exact fun h => ha ⟨(a + 4) / 2, by omega⟩
  obtain ⟨j, rfl⟩ := ha
  rw [reducedPiece_eq_basepointPiece 0 he (a' := q - 2 * j - 1) (j := j) (b := j - 3 - t)
    (by omega) (by omega) (by omega)]
  by_cases hj : j < 0 ∨ (2 : ℤ) ≤ j
  · rw [basepointPiece_erase_eq_bot 0 _ _ _ hj, finrank_bot, if_neg]
    simp only [Prod.mk.injEq]
    omega
  have hfin := moduleFinite_HHH_rouquierEH (k := k) w
  have hH : ∀ c h b : ℤ, Module.finrank k (HHH (rouquierEH k 2 w) c h b) = _ :=
    finrank_HHH_rouquierEH_leftTrefoil k
  obtain ⟨tr⟩ := nonempty_diagonalTranslation_rouquierEH k 2 w
  have h0 : ∀ c b : ℤ,
      Module.finrank k ↥((rouquierEH k 2 w).basepointPiece (Finset.univ.erase 0) 0 c 0 b) +
        Module.finrank k (HHH (rouquierEH k 2 w) (c - 2) 0 b) =
      Module.finrank k (HHH (rouquierEH k 2 w) c 0 b) := fun c b => by
    have h := finrank_basepointPiece_add (rouquierAction k 2 w) tr (isRightFinite_rouquierEH w)
      hσ c 0 b
    rwa [basepointPiece_erase_eq_bot (0 : Fin 2) _ (0 - 1) _ (Or.inl (by omega)), finrank_bot,
      add_zero] at h
  have hdiff : ∀ c h b : ℤ, Module.finrank k (HHH (rouquierEH k 2 w) c h b) =
      Module.finrank k (HHH (rouquierEH k 2 w) (c - 2) h b) +
        ((if b = 0 ∧ (h = 0 ∨ h = 1) ∧ c + 1 + 2 * h = 0 then 1 else 0) +
          (if b + 2 = 0 ∧ (h - 1 = 0 ∨ h - 1 = 1) ∧ c + 1 + 2 * (h - 1) = 0 then 1 else 0) +
          (if b = 0 ∧ (h - 1 = 0 ∨ h - 1 = 1) ∧ c + 5 + 2 * (h - 1) = 0 then 1 else 0)) :=
    fun c h b => by
    rw [hH, hH, show c - 2 + 1 = c + 1 - 2 by ring, show c - 2 + 5 = c + 5 - 2 by ring]
    rw [ite_nonneg_even_eq_add (b = 0) (h = 0 ∨ h = 1) (c + 1),
      ite_nonneg_even_eq_add (b + 2 = 0) (h - 1 = 0 ∨ h - 1 = 1) (c + 1),
      ite_nonneg_even_eq_add (b = 0) (h - 1 = 0 ∨ h - 1 = 1) (c + 5)]
    omega
  -- the ranks in Hochschild degree zero
  have r0 : ∀ c b : ℤ,
      Module.finrank k ↥((rouquierEH k 2 w).basepointPiece (Finset.univ.erase 0) 0 c 0 b) =
        if b = 0 ∧ c + 1 = 0 then 1 else 0 := fun c b => by
    have h := h0 c b
    rw [hdiff c, add_comm] at h
    rw [Nat.add_left_cancel h]
    simp
  -- the ranks in Hochschild degree one
  have r1 : ∀ c b : ℤ,
      Module.finrank k ↥((rouquierEH k 2 w).basepointPiece (Finset.univ.erase 0) 0 c 1 b) =
        (if b + 2 = 0 ∧ c + 1 = 0 then 1 else 0) + if b = 0 ∧ c + 5 = 0 then 1 else 0 :=
    fun c b => by
    have h := finrank_basepointPiece_add (rouquierAction k 2 w) tr (isRightFinite_rouquierEH w)
      hσ c 1 b
    rw [sub_self, r0, hdiff c, add_comm] at h
    have h2 := Nat.add_left_cancel h
    have h3 : c + 2 + 1 = c + 1 + 2 := by ring
    simp only [h3, sub_self, true_or, or_true, true_and, mul_one, mul_zero, add_zero] at h2
    omega
  simp only [Prod.mk.injEq]
  rcases show j = 0 ∨ j = 1 by omega with rfl | rfl
  · rw [r0]
    congr 1
    exact propext (by omega)
  · rw [r1]
    split_ifs <;> omega

end FurtherTheory
