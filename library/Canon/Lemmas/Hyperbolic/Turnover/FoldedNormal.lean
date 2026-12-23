/-
The reflection in a truncation plane, and the fourth face of a neighbour folded across it.
-/
import Canon.Lemmas.Hyperbolic.Turnover.ModelBody
import Canon.Lemmas.Hyperbolic.Turnover.PairReflection

/-!
# Folding across a truncation plane

The reflection in the plane of the truncation `i` keeps the pairings with the other three faces.
If a neighbour is matched across this triangle and then reflected, its fourth face is a unit
normal `y` on the side of the face `i` with the neighbour's pairings with the other three.  When
these are near those of the face `i`, the pairing of `y` with it is near `-1`, by a quadratic
equation with one root on this side.

## Main results

* `UpperHalfSpace.TruncatedTetrahedron.exists_truncation_reflection`.
* `UpperHalfSpace.TruncatedTetrahedron.exists_folded_normal`.
* `UpperHalfSpace.TruncatedTetrahedron.abs_pairing_add_one_le`.
-/

open Matrix Real Finset

noncomputable section

namespace UpperHalfSpace.TruncatedTetrahedron

open Hyperbolic.UpperHalfSpace Hyperbolic.Turnover

variable (T : TruncatedTetrahedron) (hV : IsNearRegular T.vertexGram) (i : Fin 4)

include hV

/-- **The reflection in a truncation plane.** -/
theorem exists_truncation_reflection :
    ∃ ρ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace, ρ ≠ 1 ∧ ∀ X,
      (∀ j, j ≠ i → T.faceCoord (ρ X) j = T.faceCoord X j) ∧
      (T.vertexGram *ᵥ T.faceCoord (ρ X)) i = -(T.vertexGram *ᵥ T.faceCoord X) i := by
  have hii : minkowskiPairing (T.dualVertex i) (T.dualVertex i) < 0 :=
    T.minkowskiPairing_dualVertex_self_neg i
  set e := (√(-minkowskiPairing (T.dualVertex i) (T.dualVertex i)))⁻¹ • T.dualVertex i with he
  have hsq := sq_sqrt (neg_nonneg.2 hii.le)
  have hs0 := sqrt_pos.2 (neg_pos.2 hii)
  have hee : minkowskiPairing e e = -1 := by
    rw [he, minkowskiPairing_smul_left, minkowskiPairing_smul_right]
    field_simp
    linear_combination hsq
  have hp : ∀ x y, minkowskiPairing (reflect e x) (reflect e y) = minkowskiPairing x y := fun x y => by
    simp only [reflect, minkowskiPairing_add_left, minkowskiPairing_add_right,
      minkowskiPairing_smul_left, minkowskiPairing_smul_right, minkowskiPairing_comm x e, hee]
    ring
  have h0 : ∀ X : Hyperbolic.UpperHalfSpace, 0 < reflect e (sheetVector X) 0 := fun X => by
    refine (minkowskiPairing_pos_iff (by rw [sheetVector_self]; exact one_pos)
      (by rw [hp, sheetVector_self]; exact one_pos) (sheetVector_zero_pos X)).1 ?_
    rw [reflect, minkowskiPairing_add_right, minkowskiPairing_smul_right, sheetVector_self,
      minkowskiPairing_comm (sheetVector X) e]
    nlinarith [mul_self_nonneg (minkowskiPairing e (sheetVector X))]
  obtain ⟨G, hG, hGv⟩ := exists_isometry_sheetVector_eq _ hp h0
  have hinv : ∀ X, G (G X) = X := fun X => sheetVector_injective (by
    rw [hGv, hGv]
    simp only [reflect, minkowskiPairing_add_right, minkowskiPairing_smul_right, hee]
    module)
  have hspec : ∀ X, (∀ j, j ≠ i → T.faceCoord (G X) j = T.faceCoord X j) ∧
      (T.vertexGram *ᵥ T.faceCoord (G X)) i = -(T.vertexGram *ᵥ T.faceCoord X) i := fun X => by
    refine ⟨fun j hj => ?_, ?_⟩
    · rw [faceCoord, faceCoord, hGv, reflect, minkowskiPairing_add_left,
        minkowskiPairing_smul_left, he, minkowskiPairing_smul_left (x := T.dualVertex i)
          (y := T.unitNormal j), T.minkowskiPairing_dualVertex_unitNormal, if_neg (Ne.symm hj)]
      ring
    · rw [T.vertexGram_mulVec_faceCoord, T.vertexGram_mulVec_faceCoord, hGv, reflect,
        minkowskiPairing_add_left, minkowskiPairing_smul_left, he,
        minkowskiPairing_comm _ (sheetVector X), minkowskiPairing_smul_right,
        minkowskiPairing_smul_left]
      field_simp
      linear_combination minkowskiPairing (sheetVector X) (T.dualVertex i) * 2 * hsq
  refine ⟨⟨⟨G, G, hinv, hinv⟩, hG.edist_eq⟩, fun hG1 => ?_, hspec⟩
  obtain ⟨o, s, hs, -, -, ho, -⟩ := T.exists_centre hV
  have hGo : G o = o := congrArg (fun f : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace =>
    f o) hG1
  have h2 := (hspec o).2
  rw [hGo, mulVec, dotProduct] at h2
  simp only [ho, ← sum_mul] at h2
  nlinarith [mul_pos (show (0 : ℝ) < ∑ j, T.vertexGram i j by
    linarith [(T.row_sum_bounds hV i).1]) hs]

/-- **The pairing of a folded normal with the face it came from.** -/
theorem abs_pairing_add_one_le {y : Fin 4 → ℝ} (hy : minkowskiPairing y y = -1)
    (hside : 0 < minkowskiPairing y (T.dualVertex i)) {ε : ℝ} (hε : ε ≤ 1 / 2)
    (hnear : ∀ j, j ≠ i → |minkowskiPairing y (T.unitNormal j) -
      minkowskiPairing (T.unitNormal i) (T.unitNormal j)| ≤ ε) :
    |minkowskiPairing y (T.unitNormal i) + 1| ≤ 10 * ε ^ 2 := by
  set d := fun j => minkowskiPairing (y - T.unitNormal i) (T.unitNormal j) with hd
  set L := ∑ j ∈ Finset.univ.erase i, T.vertexGram i j * d j with hL
  set Q := ∑ j ∈ Finset.univ.erase i, d j * ∑ k ∈ Finset.univ.erase i, T.vertexGram j k * d k with hQ
  have ht : d i = minkowskiPairing y (T.unitNormal i) + 1 := by
    simp [hd, minkowskiPairing_sub_left, T.minkowskiPairing_unitNormal_self]
  have hdj : ∀ j ∈ Finset.univ.erase i, |d j| ≤ ε := fun j hj => by
    simpa [hd, minkowskiPairing_sub_left] using hnear j (ne_of_mem_erase hj)
  have hε0 : 0 ≤ ε := by
    obtain ⟨j, hj⟩ : ∃ j : Fin 4, j ≠ i := exists_ne i
    exact (abs_nonneg _).trans (hnear j hj)
  have hpair : ∀ j, minkowskiPairing (y - T.unitNormal i) (T.dualVertex j) =
      (T.vertexGram *ᵥ d) j := fun j => by
    rw [T.minkowskiPairing_eq_sum, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [vertexGram, hd, minkowskiPairing_comm (T.dualVertex k), mul_comm]
  have hn : minkowskiPairing (y - T.unitNormal i) (y - T.unitNormal i) = -2 * d i := by
    rw [ht]
    simp [minkowskiPairing_sub_left, minkowskiPairing_sub_right, hy,
      T.minkowskiPairing_unitNormal_self, minkowskiPairing_comm (T.unitNormal i) y]
    ring
  rw [T.minkowskiPairing_eq_sum] at hn
  have hn' : ∑ j, d j * (T.vertexGram *ᵥ d) j = -2 * d i := by
    rw [← hn]
    exact Finset.sum_congr rfl fun j _ => by
      rw [minkowskiPairing_comm (T.dualVertex j), hpair]
  have hrow : ∀ j, (T.vertexGram *ᵥ d) j = T.vertexGram j i * d i +
      ∑ k ∈ Finset.univ.erase i, T.vertexGram j k * d k := fun j => by
    rw [mulVec, dotProduct, add_sum_erase _ (fun k => T.vertexGram j k * d k) (Finset.mem_univ i)]
  rw [← add_sum_erase _ _ (Finset.mem_univ i), hrow i] at hn'
  have hsum : ∑ j ∈ Finset.univ.erase i, d j * (T.vertexGram *ᵥ d) j = d i * L + Q := by
    rw [hL, hQ, mul_sum, ← sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hrow, hV.symm.apply i j]
    ring
  rw [hsum, ← hL] at hn'
  have hside' : 0 < T.vertexGram i i * d i + L + 1 := by
    have := hpair i
    rw [hrow, minkowskiPairing_sub_left, minkowskiPairing_comm (T.unitNormal i),
      T.minkowskiPairing_dualVertex_unitNormal, if_pos rfl] at this
    rw [hL]
    linarith
  have hterm : ∀ j k, k ∈ Finset.univ.erase i → |T.vertexGram j k * d k| ≤ 26 / 100 * ε :=
    fun j k hk => by
      rw [abs_mul]
      refine mul_le_mul ?_ (hdj k hk) (abs_nonneg _) (by norm_num)
      rcases eq_or_ne j k with rfl | h
      · exact abs_le.2 ⟨(hV.diag j).1, by linarith [(hV.diag j).2]⟩
      · exact abs_le.2 ⟨by linarith [(hV.off h).1], (hV.off h).2⟩
  have hcard : (Finset.univ.erase i).card = 3 := by simp
  have hLb : |L| ≤ 78 / 100 * ε := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun k hk => hterm i k hk).trans_eq ?_
    rw [hcard, nsmul_eq_mul]
    norm_num
    ring
  have hQb : |Q| ≤ 234 / 100 * ε ^ 2 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (ε * (78 / 100 * ε)) fun j hj => ?_).trans_eq ?_
    · rw [abs_mul]
      refine mul_le_mul (hdj j hj) ?_ (abs_nonneg _) hε0
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ _ fun k hk => hterm j k hk).trans_eq ?_
      rw [hcard, nsmul_eq_mul]
      norm_num
      ring
    · rw [hcard, nsmul_eq_mul]
      ring
  have hfac : d i * (T.vertexGram i i * d i + 2 * L + 2) = -Q := by linear_combination hn'
  have hbig : 1 / 2 ≤ T.vertexGram i i * d i + 2 * L + 2 := by
    linarith [(abs_le.1 hLb).1]
  have h2 : |d i| * (1 / 2) ≤ 234 / 100 * ε ^ 2 := by
    refine le_trans ?_ hQb
    rw [← abs_neg Q, ← hfac, abs_mul]
    exact mul_le_mul_of_nonneg_left (hbig.trans (le_abs_self _)) (abs_nonneg _)
  rw [← ht]
  nlinarith [sq_nonneg ε]

variable {T' : TruncatedTetrahedron} (γ : Equiv.Perm (Fin 4))

omit hV in
/-- **The fourth face of the folded neighbour.** -/
theorem exists_folded_normal
    (hang : ∀ j k, j ≠ i → k ≠ i →
      minkowskiPairing (T'.unitNormal (γ j)) (T'.unitNormal (γ k)) =
        minkowskiPairing (T.unitNormal j) (T.unitNormal k))
    {H : Hyperbolic.UpperHalfSpace → Hyperbolic.UpperHalfSpace}
    (hc : ∀ X j, j ≠ i → T'.faceCoord (H X) (γ j) = T.faceCoord X j)
    (ht : ∀ X, (T'.vertexGram *ᵥ T'.faceCoord (H X)) (γ i) / √(-T'.vertexGram (γ i) (γ i)) =
      (T.vertexGram *ᵥ T.faceCoord X) i / √(-T.vertexGram i i)) :
    ∃ y, minkowskiPairing y y = -1 ∧ 0 < minkowskiPairing y (T.dualVertex i) ∧
      (∀ j, j ≠ i → minkowskiPairing y (T.unitNormal j) =
        minkowskiPairing (T'.unitNormal (γ i)) (T'.unitNormal (γ j))) ∧
      ∀ X, T'.faceCoord (H X) (γ i) = minkowskiPairing (sheetVector X) y := by
  set V' := T'.vertexGram (γ i) with hV'
  set z := ∑ j ∈ Finset.univ.erase i, V' (γ j) • T.unitNormal j with hz
  set z' := ∑ j ∈ Finset.univ.erase i, V' (γ j) • T'.unitNormal (γ j) with hz'
  have hii : T.vertexGram i i < 0 := T.minkowskiPairing_dualVertex_self_neg i
  have hii' : V' (γ i) < 0 := T'.minkowskiPairing_dualVertex_self_neg (γ i)
  have hr := sqrt_pos.2 (neg_pos.2 hii)
  have hr' := sqrt_pos.2 (neg_pos.2 hii')
  set κ := √(-V' (γ i)) / √(-T.vertexGram i i) with hκ
  have hκ0 : 0 < κ := div_pos hr' hr
  have hκ2 : κ ^ 2 * T.vertexGram i i = V' (γ i) := by
    rw [hκ, div_pow, sq_sqrt (neg_nonneg.2 hii.le), sq_sqrt (neg_nonneg.2 hii'.le), neg_div_neg_eq,
      div_mul_cancel₀ _ hii.ne]
  have hzv : minkowskiPairing z (T.dualVertex i) = 0 := by
    simp only [hz, minkowskiPairing_sum_left, minkowskiPairing_smul_left]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [minkowskiPairing_comm, T.minkowskiPairing_dualVertex_unitNormal,
      if_neg (ne_of_mem_erase hj).symm, mul_zero]
  have hz'eq : z' = T'.dualVertex (γ i) - V' (γ i) • T'.unitNormal (γ i) := by
    rw [eq_sub_iff_add_eq, hz', sum_erase_add _ _ (Finset.mem_univ i),
      Equiv.sum_comp γ (fun k => V' k • T'.unitNormal k)]
    exact (sum_pairing_smul_of_dual (v := T'.unitNormal) (n := T'.dualVertex) (fun t s => by
        rw [minkowskiPairing_comm, T'.minkowskiPairing_dualVertex_unitNormal]
        simp only [eq_comm]) (T'.dualVertex (γ i)))
  have hzn : ∀ j, j ≠ i → minkowskiPairing z (T.unitNormal j) =
      -V' (γ i) * minkowskiPairing (T'.unitNormal (γ i)) (T'.unitNormal (γ j)) := fun j hj => by
    have : minkowskiPairing z (T.unitNormal j) = minkowskiPairing z' (T'.unitNormal (γ j)) := by
      simp only [hz, hz', minkowskiPairing_sum_left, minkowskiPairing_smul_left]
      exact Finset.sum_congr rfl fun k hk => by rw [hang k j (ne_of_mem_erase hk) hj]
    rw [this, hz'eq, minkowskiPairing_sub_left, minkowskiPairing_smul_left,
      T'.minkowskiPairing_dualVertex_unitNormal, if_neg (γ.injective.ne hj).symm]
    ring
  have hzz : minkowskiPairing z z = -V' (γ i) - V' (γ i) ^ 2 := by
    have : minkowskiPairing z z = minkowskiPairing z' z' := by
      simp only [hz, hz', minkowskiPairing_sum_left, minkowskiPairing_sum_right,
        minkowskiPairing_smul_left, minkowskiPairing_smul_right]
      exact Finset.sum_congr rfl fun k hk => congrArg _ (Finset.sum_congr rfl fun l hl => by
        rw [hang _ _ (ne_of_mem_erase hl) (ne_of_mem_erase hk)])
    rw [this, hz'eq]
    simp only [minkowskiPairing_sub_left, minkowskiPairing_sub_right, minkowskiPairing_smul_left,
      minkowskiPairing_smul_right, minkowskiPairing_comm (T'.unitNormal (γ i)) (T'.dualVertex _),
      T'.minkowskiPairing_dualVertex_unitNormal, if_pos, T'.minkowskiPairing_unitNormal_self]
    rw [show minkowskiPairing (T'.dualVertex (γ i)) (T'.dualVertex (γ i)) = V' (γ i) from rfl]
    ring
  have hne : V' (γ i) ≠ 0 := hii'.ne
  clear_value κ
  refine ⟨(V' (γ i))⁻¹ • (κ • T.dualVertex i - z), ?_, ?_, fun j hj => ?_, fun X => ?_⟩
  · simp only [minkowskiPairing_smul_left, minkowskiPairing_smul_right, minkowskiPairing_sub_left,
      minkowskiPairing_sub_right, minkowskiPairing_comm (T.dualVertex i) z, hzv, hzz,
      show minkowskiPairing (T.dualVertex i) (T.dualVertex i) = T.vertexGram i i from rfl]
    field_simp
    linear_combination hκ2
  · simp only [minkowskiPairing_smul_left, minkowskiPairing_sub_left, hzv, sub_zero,
      show minkowskiPairing (T.dualVertex i) (T.dualVertex i) = T.vertexGram i i from rfl]
    exact mul_pos_of_neg_of_neg (inv_lt_zero.2 hii') (mul_neg_of_pos_of_neg hκ0 hii)
  · simp only [minkowskiPairing_smul_left, minkowskiPairing_sub_left, hzn j hj,
      T.minkowskiPairing_dualVertex_unitNormal, if_neg hj.symm]
    field_simp
    ring
  · have hw := ht X
    rw [T.vertexGram_mulVec_faceCoord] at hw
    rw [mulVec, dotProduct, ← Equiv.sum_comp γ, ← add_sum_erase _ _ (Finset.mem_univ i),
      sum_congr rfl fun j hj => by rw [hc X j (ne_of_mem_erase hj)], ← hV'] at hw
    simp only [minkowskiPairing_smul_right, minkowskiPairing_sub_right, hz,
      minkowskiPairing_sum_right, hκ]
    simp only [faceCoord] at hw ⊢
    field_simp at hw ⊢
    linear_combination hw

end UpperHalfSpace.TruncatedTetrahedron
