/-
Squeezing subsets of `ℂ × ℝ` vertically.
-/
import Canon.BarNatan.EmbeddedCob3
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Basic

/-!
# The vertical squeeze

A stack of two subsets of `ℂ × ℝ` consists of the two sets, squeezed vertically by the factor `2`,
the second one above the first one.

## Main definitions

* `Supplements.squeeze b`: the map `(z, t) ↦ (z, (t + b) / 2)`.

## Main results

* `Supplements.stack_eq_squeeze`: stacks.
* `Supplements.squeeze_image_squeeze`: a homeomorphism that moves only points between the levels
  `0` and `1`, squeezed into one half, fixes the points of the other half.
* `Supplements.isWindow_squeeze`: a parametrised ball stays one.
-/

open Set BarNatan.EmbeddedCob3 FurtherNotions.AnnularCobordism

namespace Supplements

/-- The vertical squeeze `(z, t) ↦ (z, (t + b) / 2)` of `ℂ × ℝ`. -/
noncomputable def squeeze (b : ℝ) : ℂ × ℝ ≃ₜ ℂ × ℝ where
  toFun p := (p.1, (p.2 + b) / 2)
  invFun p := (p.1, 2 * p.2 - b)
  left_inv p := Prod.ext rfl (by ring)
  right_inv p := Prod.ext rfl (by ring)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A stack consists of the two squeezed sets. -/
theorem stack_eq_squeeze (C D : Set (ℂ × ℝ)) : stack C D = squeeze 0 '' D ∪ squeeze 1 '' C := by
  rw [stack_eq_union]
  simp [squeeze]

/-- A homeomorphism squeezed into one half moves the squeezed sets of this half. -/
theorem squeeze_image_squeeze_self {b : ℝ} (h : ℂ × ℝ ≃ₜ ℂ × ℝ) (C : Set (ℂ × ℝ)) :
    (squeeze b).symm.trans (h.trans (squeeze b)) '' (squeeze b '' C) = squeeze b '' (h '' C) := by
  simp [image_image]

/-- A homeomorphism that moves only points between the levels `0` and `1`, squeezed into one half,
fixes the points of the other half. -/
theorem squeeze_image_squeeze {b c : ℝ} (hbc : b = 0 ∧ c = 1 ∨ b = 1 ∧ c = 0) {h : ℂ × ℝ ≃ₜ ℂ × ℝ}
    (hh : ∀ q, q.2 ∉ Ioo (0 : ℝ) 1 → h q = q) {C : Set (ℂ × ℝ)}
    (hC : ∀ q ∈ C, q.2 ∈ Icc (0 : ℝ) 1) :
    (squeeze b).symm.trans (h.trans (squeeze b)) '' (squeeze c '' C) = squeeze c '' C := by
  rw [image_image]
  refine image_congr fun q hq => ?_
  have h1 : ((squeeze b).symm (squeeze c q)).2 ∉ Ioo (0 : ℝ) 1 := fun h => by
    have h2 : 0 < 2 * ((q.2 + c) / 2) - b := h.1
    have h3 : 2 * ((q.2 + c) / 2) - b < 1 := h.2
    rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith [(hC q hq).1, (hC q hq).2]
  rw [Homeomorph.trans_apply, Homeomorph.trans_apply, hh _ h1, Homeomorph.apply_symm_apply]

variable {e : ℂ × ℝ → ℂ × ℝ}

/-- A ball between the levels `0` and `1` stays one when it is squeezed vertically. -/
theorem isWindow_squeeze {U : Set ℂ} (he : IsWindow (U ×ˢ Ioo 0 1) e) {b : ℝ} (h0 : 0 ≤ b)
    (h1 : b ≤ 1) : IsWindow (U ×ˢ Ioo 0 1) fun q => squeeze b (e q) where
  contDiff := (contDiff_fst.prodMk ((contDiff_snd.add contDiff_const).div_const 2)).comp he.contDiff
  injective := (squeeze b).injective.comp he.injective
  bijective_fderiv q := by
    have hL : HasFDerivAt (squeeze b) ((ContinuousLinearMap.fst ℝ ℂ ℝ).prod
        ((2⁻¹ : ℝ) • ContinuousLinearMap.snd ℝ ℂ ℝ)) (e q) := by
      refine HasFDerivAt.prodMk hasFDerivAt_fst ?_
      simpa [div_eq_inv_mul] using (hasFDerivAt_snd.add_const b).const_mul (2⁻¹ : ℝ)
    have hb : Function.Bijective ((ContinuousLinearMap.fst ℝ ℂ ℝ).prod
        ((2⁻¹ : ℝ) • ContinuousLinearMap.snd ℝ ℂ ℝ)) :=
      ⟨fun v w hvw => by simpa [Prod.ext_iff] using hvw, fun w => ⟨(w.1, 2 * w.2), by simp⟩⟩
    change Function.Bijective (fderiv ℝ (squeeze b ∘ e) q)
    rw [(hL.comp q (he.contDiff.differentiable (by simp) q).hasFDerivAt).fderiv]
    exact hb.comp (he.bijective_fderiv q)
  range_subset := by
    rintro _ ⟨q, rfl⟩
    obtain ⟨h2, h3, h4⟩ := he.range_subset (mem_range_self q)
    exact ⟨h2, by show 0 < ((e q).2 + b) / 2; linarith, by show ((e q).2 + b) / 2 < 1; linarith⟩

/-- In a ball of its lower half a stack is the lower set. -/
theorem preimage_stack_lower {U : Set ℂ} (he : range e ⊆ U ×ˢ Ioo 0 1) {C D : Set (ℂ × ℝ)}
    (hC : ∀ q ∈ C, q.2 ∈ Icc (0 : ℝ) 1) :
    (fun q => squeeze 0 (e q)) ⁻¹' stack C D = e ⁻¹' D := by
  ext q
  have hq := (he (mem_range_self q)).2
  rw [stack_eq_squeeze, mem_preimage, mem_union, (squeeze 0).injective.mem_set_image, mem_preimage]
  refine or_iff_left ?_
  rintro ⟨p, hp, hpq⟩
  have h1 : (p.2 + 1) / 2 = ((e q).2 + 0) / 2 := congrArg Prod.snd hpq
  linarith [(hC p hp).1, hq.2]

/-- In a ball of its upper half a stack is the upper set. -/
theorem preimage_stack_upper {U : Set ℂ} (he : range e ⊆ U ×ˢ Ioo 0 1) {C D : Set (ℂ × ℝ)}
    (hD : ∀ q ∈ D, q.2 ∈ Icc (0 : ℝ) 1) :
    (fun q => squeeze 1 (e q)) ⁻¹' stack C D = e ⁻¹' C := by
  ext q
  have hq := (he (mem_range_self q)).2
  rw [stack_eq_squeeze, mem_preimage, mem_union, (squeeze 1).injective.mem_set_image, mem_preimage]
  refine or_iff_right ?_
  rintro ⟨p, hp, hpq⟩
  have h1 : (p.2 + 0) / 2 = ((e q).2 + 1) / 2 := congrArg Prod.snd hpq
  linarith [(hD p hp).2, hq.1]

/-- Sets that agree outside a ball agree outside it when everything is squeezed. -/
theorem squeeze_image_sdiff {C D : Set (ℂ × ℝ)} (h : C \ range e = D \ range e) (b : ℝ) :
    squeeze b '' C \ range (fun q => squeeze b (e q)) =
      squeeze b '' D \ range fun q => squeeze b (e q) := by
  have : range (fun q => squeeze b (e q)) = squeeze b '' range e := range_comp (squeeze b) e
  rw [this, ← image_sdiff (squeeze b).injective, ← image_sdiff (squeeze b).injective, h]

end Supplements
