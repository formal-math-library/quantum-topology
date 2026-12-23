/-
Level seams of gluings of cylinders.
-/
import Canon.Lemmas.Bordism.GluingMaps
import Canon.Lemmas.FurtherNotions.FlatCrossing.Crossings
import Canon.Lemmas.FurtherNotions.QuantumAction.Squeeze
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Level seams

If two bordisms are glued to a cylinder along a level, then the height is a smooth coordinate
across the seam.

## Main results

* `FurtherNotions.PointAction.exists_seamHeight`
-/

open BordismB Filter Function Manifold Set
open FurtherNotions.QuantumAction (squeeze)
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.PointAction

/-- The height of `9/4` in the cylinder. -/
theorem lt_sigmoid : 9 / 10 < Real.sigmoid (9 / 4) := by
  have h9 : 9 < Real.exp (9 / 4) := by
    have h1 := Real.exp_one_gt_d9
    have h2 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rw [show (9 / 4 : ℝ) = 1 + 1 + 1 / 4 by norm_num, Real.exp_add, Real.exp_add]
    nlinarith
  rw [Real.sigmoid_def, Real.exp_neg, lt_inv_comm₀ (by norm_num) (by positivity)]
  have := (inv_lt_inv₀ (Real.exp_pos (9 / 4)) (show (0 : ℝ) < 9 by norm_num)).2 h9
  norm_num at this ⊢
  linarith

/-- The heights between `-1` and `1` in the cylinder. -/
theorem sigmoid_mem_Icc {y : ℝ} (hy : |y| ≤ 1) : Real.sigmoid y ∈ Icc (1 / 4) (3 / 4) := by
  have h1 : Real.sigmoid 1 ≤ 3 / 4 := by
    rw [Real.sigmoid_def, Real.exp_neg, inv_le_comm₀ (by positivity) (by norm_num)]
    have := inv_anti₀ (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by norm_num : _ ≤ (3 : ℝ)))
    norm_num at this ⊢
    linarith
  have h2 := abs_le.1 hy
  have h3 := Real.sigmoid_le h2.1
  rw [Real.sigmoid_neg] at h3
  exact ⟨by linarith, (Real.sigmoid_le h2.2).trans h1⟩

/-- The coordinates of a point of the thickened surface in the cylinder. -/
theorem cylinderDiffeomorph_squeeze {S : ClosedOrientedManifold 2} (y : S.carrier × ℝ) :
    ((cylinderDiffeomorph S (squeeze S y)).1 : ℝ) = Real.sigmoid y.2 ∧
      (cylinderDiffeomorph S (squeeze S y)).2 = y.1 := by
  rw [squeeze, Diffeomorph.apply_symm_apply]
  exact ⟨congrArg Subtype.val (projIcc_of_mem zero_le_one
    (Ioo_subset_Icc_self (QuantumAction.sigmoid_mem_Ioo y.2))), rfl⟩

/-- **The height is a smooth coordinate across a level seam.**  Let two bordisms be glued to a
cylinder at the height of `τ`, the first one below this height, in such a way that the collars at
the seam keep the points of the surface and that their heights do not depend on these points.  Then
near the seam the height is a smooth function with a positive derivative. -/
theorem exists_seamHeight {M : ClosedOrientedManifold 2} {W₁ W₂ : BordismB M M}
    {j₁ : W₁.carrier → (cylinder M).carrier} {j₂ : W₂.carrier → (cylinder M).carrier}
    (hg : IsGluing W₁ W₂ (cylinder M) j₁ j₂) {τ : ℝ}
    (hle : ∀ w, ((cylinderDiffeomorph M (j₁ w)).1 : ℝ) ≤ Real.sigmoid τ)
    (hτ : ∀ y, ((cylinderDiffeomorph M (j₁ (W₁.outCollar (halfLineMk 0, y)))).1 : ℝ) =
      Real.sigmoid τ) {δ : ℝ} (hδ : 0 < δ) {f₁ f₂ : ℝ → ℝ}
    (h₁ : ∀ x ∈ Ico 0 δ, ∀ y,
      ((cylinderDiffeomorph M (j₁ (W₁.outCollar (halfLineMk x, y)))).1 : ℝ) = f₁ x ∧
        (cylinderDiffeomorph M (j₁ (W₁.outCollar (halfLineMk x, y)))).2 = y)
    (h₂ : ∀ x ∈ Ico 0 δ, ∀ y,
      ((cylinderDiffeomorph M (j₂ (W₂.inCollar (halfLineMk x, y)))).1 : ℝ) = f₂ x ∧
        (cylinderDiffeomorph M (j₂ (W₂.inCollar (halfLineMk x, y)))).2 = y) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ φ 0 = τ ∧ 0 < deriv φ 0 ∧
      ∀ᶠ x in 𝓝 0, ∀ y, bicollar W₁ W₂ j₁ j₂ (x, y) = squeeze M (y, φ x) := by
  rcases isEmpty_or_nonempty M.carrier with hM | ⟨⟨y₀⟩⟩
  · exact ⟨fun x => τ + x, by fun_prop, add_zero τ, by simp, .of_forall fun x y => isEmptyElim y⟩
  let d := cylinderDiffeomorph M
  let B := bicollar W₁ W₂ j₁ j₂
  have hB : ∀ x ≤ 0, ∀ y, B (x, y) = j₁ (W₁.outCollar (halfLineMk (-x), y)) := fun x hx y =>
    IsGluing.bicollar_of_nonpos hx y
  have hy : ∀ᶠ x in 𝓝 (0 : ℝ), ∃ u : ℝ, ∀ y, ((d (B (x, y))).1 : ℝ) = u ∧ (d (B (x, y))).2 = y := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hδ) hδ] with x hx
    rcases le_total x 0 with h | h
    · exact ⟨f₁ (-x), fun y => (hB x h y).symm ▸ h₁ (-x) ⟨neg_nonneg.2 h, by linarith [hx.1]⟩ y⟩
    · exact ⟨f₂ x, fun y => by
        rw [show B (x, y) = _ from hg.bicollar_of_nonneg h y]
        exact h₂ x ⟨h, hx.2⟩ y⟩
  obtain ⟨Φ, h0Φ, hBΦ⟩ := hg.isLocalDiffeomorphAt_bicollar y₀
  have hΦ : ∀ᶠ x in 𝓝 (0 : ℝ), (x, y₀) ∈ Φ.source :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually_mem (Φ.open_source.mem_nhds h0Φ)
  have hσ := QuantumAction.sigmoid_mem_Ioo
  -- the height of the bicollar
  have hf : ∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ (fun x => ((d (B (x, y₀))).1 : ℝ)) x := by
    filter_upwards [hΦ] with x hx
    have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ B (x, y₀) :=
      (Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hx)).congr_of_eventuallyEq
        (eventually_of_mem (Φ.open_source.mem_nhds hx) fun q hq => hBΦ hq)
    exact (contMDiff_subtypeVal_Icc.contMDiffAt.comp x (contMDiffAt_fst.comp x
      (d.contMDiff.contMDiffAt.comp x (h1.comp x
        (contMDiff_id.prodMk contMDiff_const).contMDiffAt)))).contDiffAt
  obtain ⟨f, hf, hfB⟩ := Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt hf
  have hB0 := hB 0 le_rfl y₀
  rw [neg_zero] at hB0
  have hf0 : f 0 = Real.sigmoid τ := hfB.self_of_nhds.trans
    ((congrArg (fun w => ((d w).1 : ℝ)) hB0).trans (hτ y₀))
  have hfd := (hf.differentiable (by simp) 0).hasDerivAt
  -- its derivative is positive
  have hback : ∀ᶠ x in 𝓝 (0 : ℝ), d.symm (projIcc 0 1 zero_le_one (f x), y₀) = B (x, y₀) := by
    filter_upwards [hfB, hy] with x h1 ⟨u, h2⟩
    refine d.symm_apply_eq.2 (Prod.ext ?_ (h2 y₀).2.symm)
    rw [h1]
    exact projIcc_val zero_le_one _
  have hf' : deriv f 0 ≠ 0 := by
    have hG : ContDiffAt ℝ ∞ (fun u => (Φ.symm (d.symm (projIcc 0 1 zero_le_one u, y₀))).1)
        (f 0) := by
      have h1 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ (projIcc (0 : ℝ) 1 zero_le_one) (f 0) :=
        (contMDiffOn_projIcc (x := 0) (y := 1)).contMDiffAt
          (hf0 ▸ Icc_mem_nhds (hσ τ).1 (hσ τ).2)
      have h2 : d.symm (projIcc 0 1 zero_le_one (f 0), y₀) ∈ Φ.target := by
        rw [hback.self_of_nhds, show B (0, y₀) = Φ (0, y₀) from hBΦ h0Φ]
        exact Φ.map_source h0Φ
      exact (contMDiffAt_fst.comp _ ((Φ.symm.contMDiffOn.contMDiffAt
        (Φ.open_target.mem_nhds h2)).comp (f 0) (d.symm.contMDiff.contMDiffAt.comp (f 0)
          (h1.prodMk contMDiffAt_const)))).contDiffAt
    intro h0
    have h1 := (hG.differentiableAt (by simp)).hasDerivAt.comp 0 hfd
    rw [h0, mul_zero] at h1
    refine zero_ne_one (h1.unique ((hasDerivAt_id 0).congr_of_eventuallyEq ?_))
    filter_upwards [hback, hΦ] with x h2 h3
    rw [comp_apply, h2, show B (x, y₀) = Φ (x, y₀) from hBΦ h3]
    exact congrArg Prod.fst (Φ.left_inv h3)
  have hf0' : 0 < deriv f 0 := by
    refine lt_of_le_of_ne ?_ hf'.symm
    have h1 : IsLocalMaxOn f (Iic 0) 0 := by
      filter_upwards [hfB.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x h2 h3
      rw [h2, hf0, hB x h3]
      exact hle _
    have h2 := h1.hasFDerivWithinAt_nonpos hfd.hasFDerivAt.hasFDerivWithinAt (y := -1)
      (mem_posTangentConeAt_of_segment_subset ((convex_Iic (0 : ℝ)).segment_subset (by simp)
        (by simp)))
    simpa using h2
  -- the coordinate
  obtain ⟨s, hs, hsτ, -, hsσ⟩ := FlatCrossing.exists_inverse_near (contDiff_sigmoid.of_le le_top)
    (τ := τ) (QuantumAction.deriv_sigmoid_pos τ).ne'
  have hsf : ∀ᶠ x in 𝓝 0, Real.sigmoid (s (f x)) = f x :=
    (hf.continuous.tendsto' 0 _ hf0).eventually hsσ
  refine ⟨s ∘ f, hs.comp hf, (congrArg s hf0).trans hsτ, ?_, ?_⟩
  · have h1 := (differentiable_sigmoid (s (f 0))).hasDerivAt.comp 0
      ((hs.comp hf).differentiable (by simp) 0).hasDerivAt
    exact pos_of_mul_pos_right (h1.unique (hfd.congr_of_eventuallyEq hsf) ▸ hf0')
      (QuantumAction.deriv_sigmoid_pos _).le
  · filter_upwards [hsf, hfB, hy] with x h1 h2 ⟨u, h3⟩ y
    refine (d.symm_apply_eq.2 (Prod.ext (Subtype.ext ?_) (h3 y).2.symm)).symm
    rw [projIcc_of_mem _ (Ioo_subset_Icc_self (hσ _))]
    exact h1.trans (h2.trans ((h3 y₀).1.trans (h3 y).1.symm))

end FurtherNotions.PointAction

end
