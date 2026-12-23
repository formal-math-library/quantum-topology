/-
The signed sum of the pieces when all dihedral angles are zero.
-/
import Canon.Lemmas.Hyperbolic.Lobachevsky
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.IdealPoint

/-!
# The pieces of the regular ideal octahedron

For six zero angles the ideal point with pairings `(1, 1, 1, 3 + 2√3)` cuts four pieces without
lower angles.  Their signed sum is `8 Λ(π/4)`.

## Main results

* `UpperHalfSpace.TruncatedTetrahedron.exists_isIdealPoint_pieceSum_zero`.
-/

noncomputable section

open Real Matrix

namespace UpperHalfSpace.TruncatedTetrahedron

/-- **The signed sum at zero angles is `8 Λ(π/4)`.** -/
theorem exists_isIdealPoint_pieceSum_zero :
    ∃ ν, IsIdealPoint 0 ν ∧ pieceSum 0 ν = 8 * Hyperbolic.lobachevsky (π / 4) := by
  set ν : Fin 4 → ℝ := ![1, 1, 1, 3 + 2 * √3] with hν
  have hpi := Real.pi_pos
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hpos : 0 < √3 := by positivity
  have hlt : √3 < 2 := (Real.sqrt_lt' two_pos).2 (by norm_num)
  have hG : ∀ i j, gramMatrix 0 i j = if i = j then 1 else -1 := fun i j => by
    simp [gramMatrix]
  have hGν : gramMatrix 0 *ᵥ ν = ![-4 - 2 * √3, -4 - 2 * √3, -4 - 2 * √3, 2 * √3] := by
    funext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_four, hG, hν] <;> ring
  have hc : ∀ i, idealPairing 0 ν i = if i = 3 then -2 * √3 else 4 + 2 * √3 := fun i => by
    rw [idealPairing, hGν]
    fin_cases i <;> simp <;> ring
  refine ⟨ν, ⟨fun t => ?_, ?_, fun i => ?_⟩, ?_⟩
  · fin_cases t <;> simp [hν]; positivity
  · rw [hGν]
    simp [dotProduct, Fin.sum_univ_four, hν]
    linear_combination 4 * h3
  · rw [hGν]
    fin_cases i <;> simp <;> linarith
  -- the planes through the ideal point
  have hone : ∀ k t : Fin 4, t ≠ k → 1 + pieceRatio 0 ν k t =
      if k = 3 then -2 / √3 else if t = 3 then 4 - 2 * √3 else 2 := fun k t htk => by
    rw [pieceRatio, hc, hc]
    split_ifs with h1 h2 h2
    · exact absurd (h1.trans h2.symm) htk
    · field_simp; linarith
    · field_simp; ring_nf
    · field_simp; ring
  have hform : ∀ k t u : Fin 4, t ≠ k → u ≠ k → pieceForm 0 ν k t u =
      (1 + pieceRatio 0 ν k t) * (1 + pieceRatio 0 ν k u) - if t = u then 0 else 2 :=
    fun k t u ht hu => by
      rw [pieceForm, hG, hG, hG, if_neg ht, if_neg hu.symm]
      split_ifs <;> ring
  have hbot : ∀ k i, pieceBottom 0 ν k i = 0 := fun k i => by
    have hne : k.succAbove i ≠ k := Fin.succAbove_ne _ _
    rw [pieceBottom, hform k _ _ hne hne, if_pos rfl, sub_zero, Real.sqrt_mul_self_eq_abs, hG,
      if_neg hne.symm, sub_neg_eq_add, add_comm _ (1 : ℝ), hone k _ hne, hc]
    by_cases hk : k = 3
    · have hd : -2 / √3 < 0 := div_neg_of_neg_of_pos (by norm_num) hpos
      rw [if_pos hk, if_pos hk, Real.sign_of_neg (by linarith), abs_of_neg hd, neg_one_mul,
        neg_div_neg_eq, div_self hd.ne, Real.arccos_one]
    · rw [if_neg hk, if_neg hk, Real.sign_of_pos (by positivity), one_mul,
        abs_of_pos (by split_ifs <;> linarith), div_self (by split_ifs <;> linarith),
        Real.arccos_one]
  have hangle : ∀ k i, pieceAngle 0 ν k i =
      if k = 3 then π / 3 else if i = 2 then 2 * π / 3 else π / 6 := fun k i => by
    set t := k.succAbove (i + 1) with ht
    set u := k.succAbove (i + 2) with hu
    have htk : t ≠ k := Fin.succAbove_ne _ _
    have huk : u ≠ k := Fin.succAbove_ne _ _
    have htu : t ≠ u := by
      intro h
      have := Fin.succAbove_right_injective h
      revert this
      fin_cases i <;> decide
    have h3' : k ≠ 3 → (t = 3 ∨ u = 3 ↔ i ≠ 2) := by
      rw [ht, hu]
      clear * - k i
      revert k i
      decide
    rw [pieceAngle, ← ht, ← hu, hform k t u htk huk, hform k t t htk htk, hform k u u huk huk,
      if_neg htu, if_pos rfl, if_pos rfl, sub_zero, sub_zero, ← mul_mul_mul_comm,
      Real.sqrt_mul_self_eq_abs, hone k t htk, hone k u huk]
    by_cases hk : k = 3
    · rw [if_pos hk, if_pos hk, if_pos hk,
        show -2 / √3 * (-2 / √3) = (4 : ℝ) / 3 by field_simp; linarith,
        show -((4 : ℝ) / 3 - 2) / |4 / 3| = 1 / 2 by norm_num, ← Real.cos_pi_div_three,
        Real.arccos_cos (by positivity) (by linarith)]
    rw [if_neg hk, if_neg hk, if_neg hk]
    by_cases hi : i = 2
    · have hno := mt (h3' hk).1 (not_not.2 hi)
      rw [if_neg fun h => hno (Or.inl h), if_neg fun h => hno (Or.inr h), if_pos hi,
        show -((2 : ℝ) * 2 - 2) / |2 * 2| = -(1 / 2) by norm_num, ← Real.cos_pi_div_three,
        Real.arccos_neg, Real.arccos_cos (by positivity) (by linarith)]
      ring
    · rw [if_neg hi]
      have hprod : (if t = 3 then 4 - 2 * √3 else 2) * (if u = 3 then 4 - 2 * √3 else 2) =
          (8 - 4 * √3 : ℝ) := by
        rcases (h3' hk).2 hi with h | h
        · rw [if_pos h, if_neg fun h' => htu (h.trans h'.symm)]; ring
        · rw [if_neg fun h' => htu (h'.trans h.symm), if_pos h]; ring
      have he : -((8 - 4 * √3) - 2) / |8 - 4 * √3| = √3 / 2 := by
        rw [abs_of_pos (by linarith), div_eq_div_iff (by linarith) two_ne_zero]
        linear_combination 4 * h3
      rw [hprod, he, ← Real.cos_pi_div_six, Real.arccos_cos (by positivity) (by linarith)]
  -- the special values
  set L := Hyperbolic.lobachevsky (π / 3) with hL
  set X := Hyperbolic.lobachevsky (5 * π / 12) with hX
  have h23 : Hyperbolic.lobachevsky (2 * π / 3) = -L := by
    rw [show 2 * π / 3 = -(π / 3) + π by ring, Hyperbolic.lobachevsky_add_pi,
      Hyperbolic.lobachevsky_neg]
  have h6 : Hyperbolic.lobachevsky (π / 6) = 3 / 2 * L := by
    have h := Hyperbolic.lobachevsky_nat_mul 2 (π / 6)
    rw [show ((2 : ℕ) : ℝ) * (π / 6) = π / 3 by norm_num; ring, ← hL,
      Finset.sum_range_succ, Finset.sum_range_one] at h
    norm_num at h
    rw [show π / 6 + π / 2 = 2 * π / 3 by ring, h23] at h
    linarith
  have h12 : Hyperbolic.lobachevsky (π / 12) = 3 / 4 * L + X := by
    have h := Hyperbolic.lobachevsky_nat_mul 2 (π / 12)
    rw [show ((2 : ℕ) : ℝ) * (π / 12) = π / 6 by norm_num; ring, h6,
      Finset.sum_range_succ, Finset.sum_range_one] at h
    norm_num at h
    rw [show π / 12 + π / 2 = -(5 * π / 12) + π by ring, Hyperbolic.lobachevsky_add_pi,
      Hyperbolic.lobachevsky_neg, ← hX] at h
    linarith
  have h4 : 8 * Hyperbolic.lobachevsky (π / 4) = 9 / 2 * L + 12 * X := by
    have h := Hyperbolic.lobachevsky_nat_mul 3 (π / 12)
    rw [show ((3 : ℕ) : ℝ) * (π / 12) = π / 4 by norm_num; ring,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
    norm_num at h
    rw [show π / 12 + π / 3 = 5 * π / 12 by ring,
      show π / 12 + 2 * π / 3 = -(π / 4) + π by ring, Hyperbolic.lobachevsky_add_pi,
      Hyperbolic.lobachevsky_neg, h12, ← hX] at h
    linarith
  rw [h4, pieceSum]
  simp only [Fin.sum_univ_four, Hyperbolic.oneIdealVertexVolume, Hyperbolic.verticalEdgeTerm,
    hangle, hbot, hc]
  simp only [Fin.reduceEq, if_true, if_false]
  rw [Real.sign_of_pos (by positivity), Real.sign_of_neg (by linarith)]
  simp only [add_zero, sub_zero]
  rw [show (π - π / 3) / 2 = π / 3 by ring, show (π - 2 * π / 3) / 2 = π / 6 by ring,
    show (π - π / 6) / 2 = 5 * π / 12 by ring, h23, h6, ← hL, ← hX]
  ring

end UpperHalfSpace.TruncatedTetrahedron
