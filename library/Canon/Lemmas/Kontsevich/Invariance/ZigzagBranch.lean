/-
The three branches of the inverse of a zigzag profile.
-/
import Canon.Lemmas.Kontsevich.Invariance.ZigzagPicture
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Order.IntermediateValue

/-!
# The branches of the inverse of a zigzag profile

A zigzag profile `Z` (`Kontsevich.Invariance.ZigzagProfile`) is strictly monotone on each of the
three intervals `Z.dom j` cut out by its two critical points, and maps them onto the intervals
`ZigzagProfile.heights j`.  This file proves that the branches `Z.branch j` of the inverse are
the inverse bijections, that they are smooth, and computes their derivatives.

## Main results

* `ZigzagProfile.branch_mem`, `ZigzagProfile.apply_branch`, `ZigzagProfile.branch_apply`,
  `ZigzagProfile.apply_mem_heights`: the profile and its `j`-th branch are inverse bijections
  between `Z.dom j` and `ZigzagProfile.heights j`.
* `ZigzagProfile.contDiffAt_branch`, `ZigzagProfile.hasDerivAt_branch`: the branches are smooth,
  with the derivative of an inverse function.
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace Kontsevich

namespace Invariance

namespace ZigzagProfile

variable (Z : ZigzagProfile)

/-- A profile has a derivative at every point. -/
theorem hasDerivAt (x : ℝ) : HasDerivAt Z.toFun (deriv Z.toFun x) x :=
  (Z.smooth.differentiable (by simp) x).hasDerivAt

/-- A profile is strictly increasing up to its maximum. -/
theorem strictMonoOn_Iic : StrictMonoOn Z.toFun (Iic Z.xP) :=
  strictMonoOn_of_deriv_pos (convex_Iic _) Z.smooth.continuous.continuousOn fun x hx => by
    rw [interior_Iic] at hx
    exact Z.deriv_pos_of_lt x hx

/-- A profile is strictly decreasing from its maximum to its minimum. -/
theorem strictAntiOn_Icc : StrictAntiOn Z.toFun (Icc Z.xP Z.xQ) :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _) Z.smooth.continuous.continuousOn fun x hx => by
    rw [interior_Icc] at hx
    exact Z.deriv_neg x hx.1 hx.2

/-- A profile is strictly increasing from its minimum on. -/
theorem strictMonoOn_Ici : StrictMonoOn Z.toFun (Ici Z.xQ) :=
  strictMonoOn_of_deriv_pos (convex_Ici _) Z.smooth.continuous.continuousOn fun x hx => by
    rw [interior_Ici] at hx
    exact Z.deriv_pos_of_gt x hx

/-- The intervals of monotonicity of a profile are open. -/
theorem isOpen_dom (j : Fin 3) : IsOpen (Z.dom j) := by
  fin_cases j
  · exact isOpen_Iio
  · exact isOpen_Ioo
  · exact isOpen_Ioi

/-- The domains of the branches are open. -/
theorem isOpen_heights (j : Fin 3) : IsOpen (ZigzagProfile.heights j) := by
  fin_cases j
  · exact isOpen_Iio
  · exact isOpen_Ioo
  · exact isOpen_Ioi

/-- A profile is injective on each of its intervals of monotonicity. -/
theorem injOn_dom (j : Fin 3) : InjOn Z.toFun (Z.dom j) := by
  fin_cases j
  · exact (Z.strictMonoOn_Iic.mono Iio_subset_Iic_self).injOn
  · exact (Z.strictAntiOn_Icc.mono Ioo_subset_Icc_self).injOn
  · exact (Z.strictMonoOn_Ici.mono Ioi_subset_Ici_self).injOn

/-- The derivative of a profile does not vanish on its intervals of monotonicity. -/
theorem deriv_ne_zero_of_mem_dom {j : Fin 3} {x : ℝ} (hx : x ∈ Z.dom j) :
    deriv Z.toFun x ≠ 0 := by
  fin_cases j
  · exact (Z.deriv_pos_of_lt x hx).ne'
  · exact (Z.deriv_neg x hx.1 hx.2).ne
  · exact (Z.deriv_pos_of_gt x hx).ne'

/-- The profile maps its intervals of monotonicity into the domains of the branches. -/
theorem apply_mem_heights {j : Fin 3} {x : ℝ} (hx : x ∈ Z.dom j) :
    Z.toFun x ∈ ZigzagProfile.heights j := by
  fin_cases j
  · have hx' : x < Z.xP := hx
    have h := Z.strictMonoOn_Iic (mem_Iic.2 hx'.le) self_mem_Iic hx'
    rw [Z.apply_xP] at h
    exact h
  · have hx' : Z.xP < x ∧ x < Z.xQ := hx
    have h1 := Z.strictAntiOn_Icc (left_mem_Icc.2 Z.xP_lt_xQ.le) ⟨hx'.1.le, hx'.2.le⟩ hx'.1
    have h2 := Z.strictAntiOn_Icc ⟨hx'.1.le, hx'.2.le⟩ (right_mem_Icc.2 Z.xP_lt_xQ.le) hx'.2
    rw [Z.apply_xP] at h1
    rw [Z.apply_xQ] at h2
    exact ⟨h2, h1⟩
  · have hx' : Z.xQ < x := hx
    have h := Z.strictMonoOn_Ici self_mem_Ici (mem_Ici.2 hx'.le) hx'
    rw [Z.apply_xQ] at h
    exact h

/-- Every height of the domain of a branch is a value of the profile on the corresponding
interval of monotonicity. -/
theorem exists_mem_dom_apply_eq {j : Fin 3} {θ : ℝ} (hθ : θ ∈ ZigzagProfile.heights j) :
    ∃ x ∈ Z.dom j, Z.toFun x = θ := by
  have hc : Continuous Z.toFun := Z.smooth.continuous
  fin_cases j
  · have hθ1 : θ < 1 := hθ
    have ha : min θ (-1) ≤ Z.xP := (min_le_right _ _).trans Z.neg_one_lt_xP.le
    have hpa : Z.toFun (min θ (-1)) = min θ (-1) :=
      Z.eq_self _ (le_abs.2 (Or.inr (by linarith [min_le_right θ (-1)])))
    obtain ⟨x, hx, hxθ⟩ := intermediate_value_Icc ha hc.continuousOn
      (show θ ∈ Icc (Z.toFun (min θ (-1))) (Z.toFun Z.xP) by
        rw [hpa, Z.apply_xP]
        exact ⟨min_le_left _ _, hθ1.le⟩)
    refine ⟨x, lt_of_le_of_ne hx.2 ?_, hxθ⟩
    rintro rfl
    rw [Z.apply_xP] at hxθ
    exact hθ1.ne hxθ.symm
  · have hθ1 : -1 < θ ∧ θ < 1 := hθ
    obtain ⟨x, hx, hxθ⟩ := intermediate_value_Icc' Z.xP_lt_xQ.le hc.continuousOn
      (show θ ∈ Icc (Z.toFun Z.xQ) (Z.toFun Z.xP) by
        rw [Z.apply_xP, Z.apply_xQ]
        exact ⟨hθ1.1.le, hθ1.2.le⟩)
    refine ⟨x, ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩, hxθ⟩
    · rintro rfl
      rw [Z.apply_xP] at hxθ
      exact hθ1.2.ne hxθ.symm
    · rintro rfl
      rw [Z.apply_xQ] at hxθ
      exact hθ1.1.ne hxθ
  · have hθ1 : -1 < θ := hθ
    have hb : Z.xQ ≤ max θ 1 := Z.xQ_lt_one.le.trans (le_max_right _ _)
    have hpb : Z.toFun (max θ 1) = max θ 1 :=
      Z.eq_self _ (le_abs.2 (Or.inl (le_max_right θ 1)))
    obtain ⟨x, hx, hxθ⟩ := intermediate_value_Icc hb hc.continuousOn
      (show θ ∈ Icc (Z.toFun Z.xQ) (Z.toFun (max θ 1)) by
        rw [hpb, Z.apply_xQ]
        exact ⟨hθ1.le, le_max_left _ _⟩)
    refine ⟨x, lt_of_le_of_ne hx.1 ?_, hxθ⟩
    rintro rfl
    rw [Z.apply_xQ] at hxθ
    exact hθ1.ne hxθ

/-- A branch takes its values in its interval of monotonicity. -/
theorem branch_mem {j : Fin 3} {θ : ℝ} (hθ : θ ∈ ZigzagProfile.heights j) :
    Z.branch j θ ∈ Z.dom j :=
  Function.invFunOn_mem (Z.exists_mem_dom_apply_eq hθ)

/-- A branch is a right inverse of the profile. -/
theorem apply_branch {j : Fin 3} {θ : ℝ} (hθ : θ ∈ ZigzagProfile.heights j) :
    Z.toFun (Z.branch j θ) = θ :=
  Function.invFunOn_eq (Z.exists_mem_dom_apply_eq hθ)

/-- A branch is a left inverse of the profile on its interval of monotonicity. -/
theorem branch_apply {j : Fin 3} {x : ℝ} (hx : x ∈ Z.dom j) : Z.branch j (Z.toFun x) = x :=
  (Z.injOn_dom j).leftInvOn_invFunOn hx

/-- The branches are smooth at the points of their domains. -/
theorem contDiffAt_branch {j : Fin 3} {θ : ℝ} (hθ : θ ∈ ZigzagProfile.heights j) :
    ContDiffAt ℝ ∞ (Z.branch j) θ := by
  have hmem : Z.branch j θ ∈ Z.dom j := Z.branch_mem hθ
  have hval : Z.toFun (Z.branch j θ) = θ := Z.apply_branch hθ
  have hg : ContDiffAt ℝ ∞ Z.toFun (Z.branch j θ) := Z.smooth.contDiffAt
  have hge := (Z.hasDerivAt (Z.branch j θ)).hasFDerivAt_equiv (Z.deriv_ne_zero_of_mem_dom hmem)
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  -- the local inverse of the profile at the point of the branch
  have hinv : ContDiffAt ℝ ∞ (hg.localInverse hge hn) θ := by
    have h := hg.to_localInverse hge hn
    rwa [hval] at h
  have hright : ∀ᶠ y in 𝓝 θ, Z.toFun (hg.localInverse hge hn y) = y := by
    have h : ∀ᶠ y in 𝓝 (Z.toFun (Z.branch j θ)), Z.toFun (hg.localInverse hge hn y) = y :=
      (hg.hasStrictFDerivAt' hge hn).eventually_right_inverse
    rwa [hval] at h
  have himg : hg.localInverse hge hn θ = Z.branch j θ := by
    have h := hg.localInverse_apply_image hge hn
    rwa [hval] at h
  have hdom : ∀ᶠ y in 𝓝 θ, hg.localInverse hge hn y ∈ Z.dom j :=
    hinv.continuousAt.eventually_mem (by
      rw [himg]
      exact (Z.isOpen_dom j).mem_nhds hmem)
  refine hinv.congr_of_eventuallyEq ?_
  filter_upwards [hright, hdom] with y hy hyd
  have h := Z.branch_apply hyd
  rwa [hy] at h

/-- The derivative of a branch is the inverse of the derivative of the profile. -/
theorem hasDerivAt_branch {j : Fin 3} {θ : ℝ} (hθ : θ ∈ ZigzagProfile.heights j) :
    HasDerivAt (Z.branch j) (deriv Z.toFun (Z.branch j θ))⁻¹ θ :=
  HasDerivAt.of_local_left_inverse (Z.contDiffAt_branch hθ).continuousAt
    (Z.hasDerivAt (Z.branch j θ)) (Z.deriv_ne_zero_of_mem_dom (Z.branch_mem hθ))
    (eventually_of_mem ((isOpen_heights j).mem_nhds hθ) fun _ hy => Z.apply_branch hy)

end ZigzagProfile

end Invariance

end Kontsevich

end
