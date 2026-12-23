/-
The sign of a closed curve of frames after orthonormalisation.
-/
import Canon.Lemmas.Skein.FrameSign.Flag

/-!
# Orthonormalising a curve of frames

Each frame of `ℝ³` is joined by a segment of frames to the orthonormal frame
`Skein.FrameSign.flagFrame` of its first two vectors. So a closed curve of frames has the same sign
as the curve of these orthonormal frames.

## Main results

* `Published2.Links.FrameSign.seg_eq_seg_flagFrame`
-/

noncomputable section

open Matrix Set FundamentalGroup Skein.FrameSign

namespace Published2.Links.FrameSign

/-- The segment from a frame to the orthonormal frame of its first two vectors consists of frames.
-/
theorem det_segment_pos (F : Frame) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    0 < ((1 - u) • F.1 + u • (flagFrame (F.1.col 0) (F.1.col 1)).1).det := by
  set a := F.1.col 0 with ha
  set b := F.1.col 1 with hb
  set c := F.1.col 2 with hc
  have hF : F.1 = columns a b c := (columns_col F.1).symm
  have hdet : 0 < c ⬝ᵥ a ⨯₃ b := by
    have h : 0 < F.1.det := F.2
    rwa [hF, det_columns, triple_product_permutation, triple_product_permutation] at h
  have hab : a ⨯₃ b ≠ 0 := fun h => by rw [h, dotProduct_zero] at hdet; exact lt_irrefl _ hdet
  have ha0 := ne_zero_of_cross_ne_zero hab
  set α := (Real.sqrt (a ⬝ᵥ a))⁻¹ with hα
  set δ := (Real.sqrt ((a ⨯₃ b) ⬝ᵥ (a ⨯₃ b)))⁻¹ with hδ
  have hα0 : 0 < α := inv_pos.2 (Real.sqrt_pos.2 (dotProduct_self_pos ha0))
  have hδ0 : 0 < δ := inv_pos.2 (Real.sqrt_pos.2 (dotProduct_self_pos hab))
  have e2 : unit (a ⨯₃ b) ⨯₃ unit a = (-(δ * α * (b ⬝ᵥ a))) • a + (δ * α * (a ⬝ᵥ a)) • b := by
    rw [unit, unit, LinearMap.map_smul₂, map_smul, cross_cross_eq_smul_sub_smul, smul_sub,
      smul_sub, smul_smul, smul_smul, smul_smul, smul_smul, neg_smul, sub_eq_neg_add]
  have hx : 0 < (1 - u) + u * α := by
    rcases h0.eq_or_lt with rfl | h
    · norm_num
    · have := mul_pos h hα0
      linarith
  have hz : 0 < (1 - u) + u * (δ * α * (a ⬝ᵥ a)) := by
    rcases h0.eq_or_lt with rfl | h
    · norm_num
    · have := mul_pos h (mul_pos (mul_pos hδ0 hα0) (dotProduct_self_pos ha0))
      linarith
  have hw : 0 < (1 - u) * (c ⬝ᵥ a ⨯₃ b) + u * (δ * ((a ⨯₃ b) ⬝ᵥ (a ⨯₃ b))) := by
    have h2 := mul_pos hδ0 (dotProduct_self_pos hab)
    rcases h0.eq_or_lt with rfl | h
    · simpa using hdet
    · have := mul_pos h h2
      have := mul_nonneg (sub_nonneg.2 h1) hdet.le
      linarith
  have hM : (1 - u) • F.1 + u • (flagFrame a b).1 = columns (((1 - u) + u * α) • a)
      ((u * -(δ * α * (b ⬝ᵥ a))) • a + ((1 - u) + u * (δ * α * (a ⬝ᵥ a))) • b)
      ((1 - u) • c + (u * δ) • a ⨯₃ b) := by
    have h3 : (flagFrame a b).1 = columns (α • a)
        ((-(δ * α * (b ⬝ᵥ a))) • a + (δ * α * (a ⬝ᵥ a)) • b) (δ • a ⨯₃ b) := by
      rw [coe_flagFrame hab, ← e2]
      rfl
    rw [h3, hF]
    ext l k
    fin_cases k <;> simp [columns] <;> ring
  rw [hM, det_columns, triple_product_permutation, triple_product_permutation]
  have hcr : (((1 - u) + u * α) • a) ⨯₃
      ((u * -(δ * α * (b ⬝ᵥ a))) • a + ((1 - u) + u * (δ * α * (a ⬝ᵥ a))) • b) =
        (((1 - u) + u * α) * ((1 - u) + u * (δ * α * (a ⬝ᵥ a)))) • a ⨯₃ b := by
    rw [LinearMap.map_smul₂, map_add, map_smul, map_smul, cross_self, smul_zero, zero_add,
      smul_smul]
  rw [hcr, dotProduct_smul, add_dotProduct, smul_dotProduct, smul_dotProduct]
  refine mul_pos (mul_pos hx hz) ?_
  simpa only [smul_eq_mul, mul_assoc] using hw

/-- The first two vectors of a frame are independent. -/
theorem cross_col_ne_zero (F : Frame) : F.1.col 0 ⨯₃ F.1.col 1 ≠ 0 := fun h => by
  have h1 : 0 < F.1.det := F.2
  rw [← columns_col F.1, det_columns, triple_product_permutation, triple_product_permutation, h,
    dotProduct_zero] at h1
  exact lt_irrefl _ h1

/-- **The sign of a closed curve of frames** is the sign of the curve of the orthonormal frames of
their first two vectors. -/
theorem seg_eq_seg_flagFrame {A : ℝ → Frame} (hA : Continuous A) (h01 : A 0 = A 1) :
    seg A 0 1 = seg (fun t => flagFrame ((A t).1.col 0) ((A t).1.col 1)) 0 1 := by
  let u : ℝ → ℝ := fun s => max 0 (min s 1)
  let B : ℝ → Frame := fun t => flagFrame ((A t).1.col 0) ((A t).1.col 1)
  let G : ℝ × ℝ → Frame := fun p => ⟨(1 - u p.2) • (A p.1).1 + u p.2 • (B p.1).1,
    det_segment_pos _ (le_max_left _ _) (max_le zero_le_one (min_le_right _ _))⟩
  have hA' : Continuous fun t => (A t).1 := continuous_subtype_val.comp hA
  have hcol : ∀ k, Continuous fun t => (A t).1.col k := fun k => continuous_pi fun l =>
    hA'.matrix_elem l k
  have hB : Continuous B := continuousOn_univ.1 (continuousOn_flagFrame_comp
    (hcol 0).continuousOn (hcol 1).continuousOn fun t _ => cross_col_ne_zero (A t))
  have hG : Continuous G := by
    have hu : Continuous fun p : ℝ × ℝ => u p.2 := by fun_prop
    exact Continuous.subtype_mk (((continuous_const.sub hu).smul
      (continuous_subtype_val.comp (hA.comp continuous_fst))).add
        (hu.smul (continuous_subtype_val.comp (hB.comp continuous_fst)))) _
  have h := segValue_eq_of_homotopy_loop (φ := spin) (η := spider) (G := G) (a := 0) (b := 1)
    (c := 0) (d := 1) hG.continuousOn fun s _ => Subtype.ext (by simp only [G, B, h01])
  have h0 : (fun t => G (t, 0)) = A := funext fun t => Subtype.ext (by simp [G, u])
  have h1 : (fun t => G (t, 1)) = B := funext fun t => Subtype.ext (by simp [G, u])
  rwa [h0, h1] at h

end Published2.Links.FrameSign
