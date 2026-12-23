/-
Kirby tangles in the halves of the cube show Kirby tangles side by side.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.Pieces
import Canon.Lemmas.Kirby.EmbeddedTangle.Shown
import Canon.Lemmas.StatementNotions.KirbyTensorIsotopy
import Canon.Lemmas.Tangle.WidenBox

/-!
# Kirby tangles side by side, in the cube

If two Kirby tangles in the cube show the factors of a tensor product, then the same Kirby tangles
in the halves of the cube show the product.

## Main results

* `Kirby.CubeTangle.Shows.isHalves`: Kirby tangles side by side are shown by Kirby tangles in the
  halves of the cube.
-/

open Set StatementNotions TangleB

noncomputable section

namespace Kirby.CubeTangle

variable {X Y X₁ Y₁ X₂ Y₂ : Finset ℝ} {a c m a₁ c₁ m₁ a₂ c₂ m₂ : ℕ}

/-- **Kirby tangles side by side** are shown by Kirby tangles in the halves of the cube. -/
theorem Shows.isHalves {L₁ : CubeTangle X₁ Y₁} {L₂ : CubeTangle X₂ Y₂} {L : CubeTangle X Y}
    {K₁ : KirbyTangle a₁ c₁ m₁} {K₂ : KirbyTangle a₂ c₂ m₂} {K : KirbyTangle a c m}
    (h₁ : L₁.Shows K₁) (h₂ : L₂.Shows K₂) (hL : L₁.IsHalves L₂ L)
    (h : K₁.toTangleB.IsTensor K₂.toTangleB K.toTangleB)
    (hd : range K.disk = range K₁.disk ∪ (fun Δ w => Δ w + (K₁.width, 0, 0)) '' range K₂.disk) :
    L.Shows K := by
  obtain ⟨rfl, rfl, rfl⟩ := KirbyTangle.AreBeside.eq_add ⟨h, hd⟩
  obtain ⟨M₁, i₁, w₁, l₁, u₁, d₁⟩ := h₁
  obtain ⟨M₂, i₂, w₂, l₂, u₂, d₂⟩ := h₂
  have hh : M₁.height = M₂.height := l₁.trans l₂.symm
  let U := KirbyTangle.juxtapose
    (FramedTangleB.isTensor_tensor M₁.toFramedTangleB M₂.toFramedTangleB hh)
  have hU := KirbyTangle.areBeside_juxtapose M₁ M₂ hh
  have hi := KirbyTangle.AreBeside.freeEndIsotopic ⟨h, hd⟩ hU i₁ i₂
  have hf := FramedTangleB.isIncrDiffeo_const_mul (one_half_pos (α := ℝ))
  have e₁ : (fun q : ℝ × ℝ × ℝ => (1 / 2 * q.1, q.2.1, q.2.2)) = fun q => (q.1 / 2, q.2) := by
    ext1 q
    rw [one_div_mul_eq_div]
  have e₂ : (fun q : ℝ × ℝ × ℝ => (q.1 / 2, q.2)) ∘ (fun q => q + (1, 0, 0)) =
      fun q => ((q.1 + 1) / 2, q.2) := by
    ext1 q
    simp
  refine ⟨U.rescale hf isIncrDiffeo_id (mul_zero _) rfl,
    hi.trans (U.isRescaling_rescale _ _ _ _).freeEndIsotopic,
    (congrArg₂ (fun x y => 1 / 2 * (x + y)) w₁ w₂).trans (by norm_num), l₁,
    (U.toTangleB.image_carrier_rescale hf isIncrDiffeo_id (mul_zero _) rfl).trans ?_,
    (U.range_image_disk_rescale hf isIncrDiffeo_id (mul_zero _) rfl).trans ?_⟩
  · rw [e₁, hU.1.carrier_eq, image_union, ← image_comp, w₁, e₂, u₁, u₂, hL.1]
  · rw [e₁, KirbyTangle.range_image_disk_juxtapose, w₁, d₁, d₂, hL.2, image_union, image_image]
    simp only [← image_comp, e₂]

end Kirby.CubeTangle

end
