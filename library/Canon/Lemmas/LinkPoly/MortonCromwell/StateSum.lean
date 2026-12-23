import Canon.Lemmas.LinkPoly.MortonCromwell.HookValue
import Canon.Lemmas.LinkPoly.MortonCromwell.OtherColours

/-!
# The state sums of the two cabled words differ

The state sum of a cabled word is the trace of its open closure with the twist and the weights;
in the basis of colours it is a sum over the diagonal, and only the two copies of the hook
contribute to the difference of the two words.
-/

namespace LinkPoly.MortonCromwell

open YangBaxter

attribute [local instance] prime_oneHundredOne

/-- The state sum of a cabled word at `s = 2` modulo `101`. -/
noncomputable def cableSum (w : List (Fin (4 - 1) × Bool)) : ZMod 101 :=
  ∑ f : Fin 12 → Fin 4, (∏ u, letterWeightMod (f u)) *
    wordMatrix crossing crossingInv 12 (threeCable w) f f

/-- The tensor power of a diagonal matrix is diagonal. -/
theorem siteTensor_diagonal {K : Type*} [CommRing K] {N m : ℕ} (μ : Fin N → K) :
    siteTensor (fun _ : Fin m => Matrix.diagonal μ) = Matrix.diagonal fun g => ∏ i, μ (g i) := by
  ext b a
  unfold siteTensor
  by_cases h : b = a
  · subst h
    simp
  · rw [Matrix.diagonal_apply_ne _ h]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (Matrix.diagonal_apply_ne _ hj)

/-- **The state sum in the basis of colours.** -/
theorem cableSum_eq (w : List (Fin (4 - 1) × Bool)) :
    cableSum w = ∑ j : Fin 64,
      colourOpen w j j * ((twistScalar j.val : ZMod 101) * (colourWeight j.val : ZMod 101)) := by
  set M := Matrix.diagonal (groupWeight letterWeightMod)
  have h1 : cableSum w = (cableOpen w * (threeMatrix twistLetters * M)).trace := by
    rw [cableSum, threeCable, sum_cableTwelve, cableOpen, trace_oneTangle_mul (by omega)]
    have hs : siteTensor (fun j : Fin 4 =>
        if j.val = 0 then threeMatrix twistLetters * M else M) =
        firstSite (threeMatrix twistLetters) *
          Matrix.diagonal fun g => ∏ i, groupWeight letterWeightMod (g i) := by
      rw [← siteTensor_diagonal, firstSite, siteTensor_mul]
      refine congrArg siteTensor (funext fun j => ?_)
      split_ifs <;> simp [M]
    rw [hs, ← Matrix.mul_assoc, Matrix.trace]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_diagonal, mul_comm]
    rfl
  have hT : cableOpen w = basisMatrix * (colourOpen w * dualMatrix) := by
    rw [← Matrix.mul_assoc, ← cableOpen_mul_basis, Matrix.mul_assoc, basis_mul_dual,
      Matrix.mul_one]
  have hD : dualMatrix * (threeMatrix twistLetters * M) * basisMatrix =
      Matrix.diagonal fun j : Fin 64 =>
        (twistScalar j.val : ZMod 101) * (colourWeight j.val : ZMod 101) := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc (threeMatrix twistLetters), weight_mul_basis,
      ← Matrix.mul_assoc (threeMatrix twistLetters), twist_mul_basis, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, dual_mul_basis, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
  rw [h1, hT, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, ← Matrix.mul_assoc dualMatrix, hD, Matrix.mul_diagonal]

/-- The two words differ by `69` on the two copies of the hook and agree elsewhere. -/
theorem colourOpen_sub (j : Fin 64) :
    colourOpen kinoshitaTerasakaWord j j =
      colourOpen conwayWord j j + if j.val < 40 then 69 else 0 := by
  rcases lt_or_ge j.val 20 with h | h
  · rw [if_pos (by omega), show j = hookEmb 0 ⟨j.val, h⟩ from Fin.ext (Nat.zero_add _).symm]
    exact colourOpen_hook_sub _ _
  rcases lt_or_ge j.val 40 with h' | h'
  · rw [if_pos h', show j = hookEmb 1 ⟨j.val - 20, by omega⟩ from Fin.ext (by
      show j.val = 20 + (j.val - 20)
      omega)]
    exact colourOpen_hook_sub _ _
  rw [if_neg (by omega), add_zero]
  rcases lt_or_ge j.val 60 with h'' | h''
  · rw [show j = colourEmb 40 20 (by omega) ⟨j.val - 40, by omega⟩ from Fin.ext (by
      show j.val = 40 + (j.val - 40)
      omega)]
    exact colourOpen_sym _
  · rw [show j = colourEmb 60 4 (by omega) ⟨j.val - 60, by omega⟩ from Fin.ext (by
      show j.val = 60 + (j.val - 60)
      omega)]
    exact colourOpen_alt _

/-- The weights of the two copies of the hook do not cancel. -/
theorem hookWeights_ne_zero :
    ∑ j : Fin 64, (if j.val < 40 then (69 : ZMod 101) else 0) *
      ((twistScalar j.val : ZMod 101) * (colourWeight j.val : ZMod 101)) ≠ 0 := by
  decide +kernel

/-- **The state sums of the cables of the two words differ.** -/
theorem cableSum_ne : cableSum kinoshitaTerasakaWord ≠ cableSum conwayWord := by
  intro h
  refine hookWeights_ne_zero ?_
  rw [cableSum_eq, cableSum_eq] at h
  simp only [colourOpen_sub, add_mul, Finset.sum_add_distrib] at h
  exact add_eq_left.mp h

end LinkPoly.MortonCromwell
