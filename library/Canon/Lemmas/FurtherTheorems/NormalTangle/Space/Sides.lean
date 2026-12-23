/-
The class of framed tangles side by side.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Space.Rescaling

/-!
# The class of framed tangles side by side

It is the tensor product of the classes.

## Main results

* `FurtherTheorems.FramedCurves.HasClass.isBeside`
-/

open Set HigherFusion.Ribbon

noncomputable section

namespace FurtherTheorems.FramedCurves

variable {a b c d : List Bool}

/-- The normal vectors after stretching the row, read in the box. -/
theorem boxVec_slideFrame (γ : ℝ) (g : Fin (1 + 1) → EuclideanSpace ℝ (Fin (1 + 2))) :
    boxVec (slideFrame γ g 0) = boxScale γ 1 (boxVec (g 0)) ∧
      boxVec (slideFrame γ g 1) = γ⁻¹ • boxScale γ 1 (boxVec (g 1)) := by
  have h0 : slideFrame γ g 0 = g 0 + ((γ - 1) * g 0 row) • along 1 := by
    rw [slideFrame, if_neg (by decide), one_smul]
  have h1 : slideFrame γ g 1 = γ⁻¹ • (g 1 + ((γ - 1) * g 1 row) • along 1) := by
    rw [slideFrame, if_pos (by decide)]
  rw [h0, h1]
  simp only [boxScale_apply]
  constructor <;> ext i <;> fin_cases i <;> simp [boxVec, along, row] <;> ring

/-- Stretching the row, read in the box. -/
theorem slide_toCube {δ r : ℝ} (h : 2 * r + δ = 0) (x : Space) :
    slide 2 δ (toCube (x + toBox.symm (r, 0, 0))) = toCube (boxScale 2 1 x) := by
  refine ext_coords ?_ ?_ fun j => ?_
  · rw [slide_height]
    simp [boxScale_apply, toBox]
  · rw [slide_row]
    simp [boxScale_apply, toBox]
    linarith
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [slide_depth]
    simp [boxScale_apply, toBox]

/-- **The class of framed tangles side by side.** -/
theorem HasClass.isBeside {L : FramedCurves 1 (a ++ c) (b ++ d)} {M : FramedCurves 1 a b}
    {N : FramedCurves 1 c d} {g : TangleB.FramedHom a b} {h : TangleB.FramedHom c d}
    (hM : M.HasClass g) (hN : N.HasClass h) (hL : L.IsBeside M N) : L.HasClass (g.tensor h) := by
  obtain ⟨T, f, hT, hp, hiso⟩ := hL.exists_isPair
  refine HasClass.of_isIsotopic ?_ hiso.symm
  obtain ⟨e, he⟩ := exists_hasClass (hT.curves 1)
  set K := hT.curves 1
  have hK := K.isFamily_still
  have hm : ∀ x, HigherFusion.Ribbon.height x ∈ Icc (0 : ℝ) 1 → (x ∈ slice (boxPart K.still) 0 ↔
      slide 2 0 (toCube x) ∈ M.carrier ∨ slide 2 (-1) (toCube x) ∈ N.carrier) := fun x hx =>
    Iff.trans (and_iff_left ⟨by linarith [hx.1], by linarith [hx.2]⟩) (hp (toCube x)).1
  have hleft : ∀ x, slide 2 0 (toCube x) ∈ M.carrier → x 0 < 2⁻¹ := fun x hx => by
    have : slide 2 0 (toCube x) row < 1 := (M.mem_Ioo _ hx (Fin.last 1)).2
    rw [slide_row, toCube_row] at this
    linarith
  have hright : ∀ x, slide 2 (-1) (toCube x) ∈ N.carrier → 2⁻¹ < x 0 := fun x hx => by
    have : 0 < slide 2 (-1) (toCube x) row := (N.mem_Ioo _ hx (Fin.last 1)).1
    rw [slide_row, toCube_row] at this
    linarith
  have hK0 : ∀ x, slide 2 0 (toCube x) ∈ M.carrier →
      K.frameAt (toCube x) = slideFrame 2 (M.frameAt (slide 2 0 (toCube x))) := fun x h =>
    (hT.curves_frameAt ((hp (toCube x)).1.2 (.inl h))).trans ((hp (toCube x)).2.1 h)
  have hK1 : ∀ x, slide 2 (-1) (toCube x) ∈ N.carrier →
      K.frameAt (toCube x) = slideFrame 2 (N.frameAt (slide 2 (-1) (toCube x))) := fun x h =>
    (hT.curves_frameAt ((hp (toCube x)).1.2 (.inr h))).trans ((hp (toCube x)).2.2 h)
  have h1 : e = g.tensor h := by
    refine IsCurveClass.eq_tensor (W₁ := 2⁻¹) (W₂ := 2⁻¹)
      ((isBoxFamily_box hK).isFramedCurve (isFibreField_box hK) (isFramingField_box hK) 0)
      (fun x hx hh => ?_) (by rwa [show (2⁻¹ : ℝ) + 2⁻¹ = 1 by norm_num]) ?_ ?_
    · exact ((hm x hh).1 hx).elim (fun h => (hleft x h).ne) fun h => (hright x h).ne'
    · have hl : ∀ x, slide 2 0 (toCube x) = toCube (boxScale 2 1 x) := fun x => by
        rw [← slide_toCube (δ := 0) (r := 0) (by norm_num),
          show ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = 0 from rfl, map_zero, add_zero]
      refine hM.rescale (α := 2⁻¹) (κ := 2⁻¹) (by norm_num) one_pos (by norm_num) (fun x hx => ?_)
        fun x hx hh => ?_ <;> rw [inv_inv, inv_one, ← hl]
      · exact ⟨fun h => ((hm x hx).1 h.1).resolve_right fun h' => (hright x h').not_gt h.2,
          fun h => ⟨(hm x hx).2 (.inl h), hleft x h⟩⟩
      · have h2 := ((hm x hh).1 hx.1).resolve_right fun h' => (hright x h').not_gt hx.2
        rw [boxFrame, boxFrame, hK0 x h2]
        exact boxVec_slideFrame 2 _
    · have hr := slide_toCube (δ := -1) (r := 2⁻¹) (by norm_num)
      have hh' : ∀ x : Space, HigherFusion.Ribbon.height (x + toBox.symm (2⁻¹, 0, 0)) =
          HigherFusion.Ribbon.height x := fun x => by
        rw [map_add, ← toBox_snd_snd (toBox.symm _), toBox.apply_symm_apply, add_zero]
      refine hN.rescale (α := 2⁻¹) (κ := 2⁻¹) (by norm_num) one_pos (by norm_num) (fun x hx => ?_)
        fun x hx hh => ?_ <;> rw [inv_inv, inv_one, ← hr]
      · rw [← hh'] at hx
        exact ⟨fun h => ((hm _ hx).1 h.1).resolve_left fun h' => (hleft _ h').not_gt h.2,
          fun h => ⟨(hm _ hx).2 (.inr h), hright _ h⟩⟩
      · rw [← hh'] at hh
        have h2 := ((hm _ hh).1 hx.1).resolve_left fun h' => (hleft _ h').not_gt hx.2
        rw [boxFrame, boxFrame, hK1 _ h2]
        exact boxVec_slideFrame 2 _
  exact h1 ▸ he

end FurtherTheorems.FramedCurves
