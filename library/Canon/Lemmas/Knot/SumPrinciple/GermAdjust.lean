/-
Adjusting the germ of a curve at a point of a hyperplane by a diffeomorphism supported near the
point.
-/
import Canon.Lemmas.Analysis.SmoothPush
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Adjusting the germ of a curve at a point of a hyperplane

Let `F` be a finite-dimensional real normed space and `ℓ` a linear functional on it.  An
*adjustment* of the level `ℓ = a` supported in `K` is a homeomorphism of `F` which is smooth with
smooth inverse, has positive Jacobian determinant, is the identity outside `K` and preserves the
level set `ℓ = a` and the half-space `ℓ > a`.

If two smooth curves `g` and `h` pass through the same point at the parameter `t₀` and cross the
level of `ℓ` through that point in the same direction, then some adjustment supported in any
given ball about the point carries `g t` to `h t` for all `t` near `t₀`
(`GermAdjust.exists_isAdjust_germ`).  Implanted through a chart that flattens a surface `S`,
this gives a map of the space which preserves `S`, is the identity outside a given neighbourhood
of the crossing point and carries one germ to the other
(`GermAdjust.exists_germ_adjustment_of_chart`).

The adjustment is a composite of maps `x ↦ x + G x` with `G` of Lipschitz constant less than
one: the inverse of the map that takes the tangent line of `g` to `g`, a map that is linear near
the point and takes the velocity of `g` to that of `h`, itself a composite of many small ones,
and the map that takes the tangent line of `h` to `h`.
-/

open scoped ContDiff Topology NNReal
open Metric Set Filter

namespace GermAdjust

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The homeomorphism `T` of `F` is an *adjustment* of the level `ℓ = a` supported in `K`: it is
smooth with smooth inverse, its Jacobian determinant is positive, it is the identity outside `K`,
and it preserves the level set `ℓ = a` and the half-space `ℓ > a`. -/
structure IsAdjust (ℓ : F →L[ℝ] ℝ) (a : ℝ) (K : Set F) (T : F ≃ₜ F) : Prop where
  /-- An adjustment is smooth. -/
  contDiff : ContDiff ℝ ∞ T
  /-- The inverse of an adjustment is smooth. -/
  contDiff_symm : ContDiff ℝ ∞ T.symm
  /-- The Jacobian determinant of an adjustment is positive. -/
  det_pos : ∀ y, 0 < (fderiv ℝ T y).det
  /-- An adjustment is the identity outside `K`. -/
  eq_self : ∀ y, y ∉ K → T y = y
  /-- An adjustment preserves the level set. -/
  eq_iff : ∀ y, ℓ (T y) = a ↔ ℓ y = a
  /-- An adjustment preserves the upper half-space. -/
  lt_iff : ∀ y, a < ℓ (T y) ↔ a < ℓ y

namespace IsAdjust

variable {ℓ : F →L[ℝ] ℝ} {a : ℝ} {K K' : Set F} {T T' : F ≃ₜ F}

/-- The identity is an adjustment. -/
theorem refl (ℓ : F →L[ℝ] ℝ) (a : ℝ) (K : Set F) : IsAdjust ℓ a K (Homeomorph.refl F) where
  contDiff := contDiff_id
  contDiff_symm := contDiff_id
  det_pos y := by
    have h : fderiv ℝ (Homeomorph.refl F) y = ContinuousLinearMap.id ℝ F := fderiv_id
    rw [h]
    have h2 : (ContinuousLinearMap.id ℝ F).det = 1 := LinearMap.det_id
    rw [h2]
    exact one_pos
  eq_self _ _ := rfl
  eq_iff _ := Iff.rfl
  lt_iff _ := Iff.rfl

/-- The composite of two adjustments is an adjustment. -/
theorem trans (h : IsAdjust ℓ a K T) (h' : IsAdjust ℓ a K' T') :
    IsAdjust ℓ a (K ∪ K') (T.trans T') where
  contDiff := h'.contDiff.comp h.contDiff
  contDiff_symm := h.contDiff_symm.comp h'.contDiff_symm
  det_pos y := by
    have h1 : fderiv ℝ (T.trans T') y = (fderiv ℝ T' (T y)).comp (fderiv ℝ T y) :=
      fderiv_comp y ((h'.contDiff.differentiable (by simp)) (T y))
        ((h.contDiff.differentiable (by simp)) y)
    rw [h1]
    show 0 < LinearMap.det (((fderiv ℝ T' (T y)).comp (fderiv ℝ T y) : F →L[ℝ] F) : F →ₗ[ℝ] F)
    rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    exact mul_pos (h'.det_pos _) (h.det_pos _)
  eq_self y hy := by
    show T' (T y) = y
    rw [h.eq_self y fun hy' => hy (Or.inl hy'), h'.eq_self y fun hy' => hy (Or.inr hy')]
  eq_iff y := (h'.eq_iff (T y)).trans (h.eq_iff y)
  lt_iff y := (h'.lt_iff (T y)).trans (h.lt_iff y)

/-- The inverse of an adjustment is an adjustment. -/
theorem symm (h : IsAdjust ℓ a K T) : IsAdjust ℓ a K T.symm where
  contDiff := h.contDiff_symm
  contDiff_symm := h.contDiff
  det_pos y := by
    have h1 : HasFDerivAt T (fderiv ℝ T (T.symm y)) (T.symm y) :=
      ((h.contDiff.differentiable (by simp)) _).hasFDerivAt
    have h2 : HasFDerivAt T.symm (fderiv ℝ T.symm y) (T (T.symm y)) := by
      rw [T.apply_symm_apply]
      exact ((h.contDiff_symm.differentiable (by simp)) _).hasFDerivAt
    have h3 : HasFDerivAt (T.symm ∘ T) ((fderiv ℝ T.symm y).comp (fderiv ℝ T (T.symm y)))
        (T.symm y) := h2.comp _ h1
    have h4 : (T.symm ∘ T : F → F) = id := funext T.symm_apply_apply
    rw [h4] at h3
    have h5 : (fderiv ℝ T.symm y).comp (fderiv ℝ T (T.symm y)) = ContinuousLinearMap.id ℝ F :=
      h3.unique (hasFDerivAt_id _)
    have h6 : (fderiv ℝ T.symm y).det * (fderiv ℝ T (T.symm y)).det = 1 := by
      show LinearMap.det ((fderiv ℝ T.symm y : F →L[ℝ] F) : F →ₗ[ℝ] F) *
        LinearMap.det ((fderiv ℝ T (T.symm y) : F →L[ℝ] F) : F →ₗ[ℝ] F) = 1
      rw [← LinearMap.det_comp, ← ContinuousLinearMap.toLinearMap_comp, h5,
        ContinuousLinearMap.coe_id, LinearMap.det_id]
    have h7 := h.det_pos (T.symm y)
    by_contra hneg
    have : (fderiv ℝ T.symm y).det * (fderiv ℝ T (T.symm y)).det ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) h7.le
    linarith
  eq_self y hy := by
    have h1 := h.eq_self y hy
    rw [← h1, T.symm_apply_apply, h1]
  eq_iff y := by
    have h1 := h.eq_iff (T.symm y)
    rw [T.apply_symm_apply] at h1
    exact h1.symm
  lt_iff y := by
    have h1 := h.lt_iff (T.symm y)
    rw [T.apply_symm_apply] at h1
    exact h1.symm

end IsAdjust

variable [FiniteDimensional ℝ F]

/-- A smooth map `G` of Lipschitz constant less than one which vanishes outside `K` and whose
`ℓ`-component is at most half the distance to the level `ℓ = a` gives the adjustment
`y ↦ y + G y`. -/
theorem exists_isAdjust_of_lipschitz {ℓ : F →L[ℝ] ℝ} {a : ℝ} {K : Set F} {G : F → F} {c : ℝ≥0}
    (hL : LipschitzWith c G) (hc : c < 1) (hG : ContDiff ℝ ∞ G) (hK : ∀ y, y ∉ K → G y = 0)
    (hℓ : ∀ y, |ℓ (G y)| ≤ |ℓ y - a| / 2) :
    ∃ T : F ≃ₜ F, IsAdjust ℓ a K T ∧ ∀ y, T y = y + G y := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  refine ⟨LipschitzPerturbation.homeomorph G hL hc, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun y => rfl⟩
  · exact LipschitzPerturbation.contDiff_homeomorph hL hc hG
  · exact LipschitzPerturbation.contDiff_homeomorph_symm hL hc (by simp) hG
  · exact fun y =>
      LipschitzPerturbation.det_fderiv_homeomorph_pos hL hc (hG.differentiable (by simp)) y
  · intro y hy
    rw [LipschitzPerturbation.homeomorph_apply, hK y hy, add_zero]
  · intro y
    rw [LipschitzPerturbation.homeomorph_apply, map_add]
    have h := hℓ y
    constructor
    · intro h1
      have h2 : ℓ (G y) = -(ℓ y - a) := by linarith
      rw [h2, abs_neg] at h
      have h3 : |ℓ y - a| = 0 := le_antisymm (by linarith [abs_nonneg (ℓ y - a)]) (abs_nonneg _)
      linarith [abs_eq_zero.1 h3]
    · intro h1
      rw [h1, sub_self, abs_zero, zero_div] at h
      have h3 : ℓ (G y) = 0 := abs_eq_zero.1 (le_antisymm h (abs_nonneg _))
      rw [h3, add_zero, h1]
  · intro y
    rw [LipschitzPerturbation.homeomorph_apply, map_add]
    obtain ⟨h1, h2⟩ := abs_le.1 (hℓ y)
    constructor
    · intro h3
      by_contra h4
      have h5 : |ℓ y - a| = -(ℓ y - a) := abs_of_nonpos (by linarith)
      rw [h5] at h2
      linarith
    · intro h3
      have h5 : |ℓ y - a| = ℓ y - a := abs_of_pos (by linarith)
      rw [h5] at h1
      linarith

omit [FiniteDimensional ℝ F] in
/-- A curve which is smooth near `t₀` agrees near `t₀` with a curve which is smooth
everywhere. -/
theorem exists_contDiff_eventuallyEq {γ : ℝ → F} {t₀ : ℝ}
    (hγ : ∀ᶠ t in 𝓝 t₀, ContDiffAt ℝ ∞ γ t) :
    ∃ γ' : ℝ → F, ContDiff ℝ ∞ γ' ∧ γ' =ᶠ[𝓝 t₀] γ := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hγ
  let ξ : ContDiffBump t₀ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  refine ⟨fun t => ξ t • γ t, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : dist t t₀ < ε
    · exact ξ.contDiff.contDiffAt.smul (hball ht)
    · have hev : (fun t => ξ t • γ t) =ᶠ[𝓝 t] fun _ => (0 : F) := by
        have hopen : IsOpen {s : ℝ | ε / 2 < dist s t₀} :=
          isOpen_lt continuous_const (continuous_id.dist continuous_const)
        filter_upwards [hopen.mem_nhds
          (show ε / 2 < dist t t₀ by linarith [not_lt.1 ht])] with s hs
        rw [ξ.zero_of_le_dist (le_of_lt hs), zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · filter_upwards [closedBall_mem_nhds t₀ (show (0 : ℝ) < ε / 4 by positivity)] with t ht
    show ξ t • γ t = γ t
    rw [ξ.one_of_mem_closedBall ht, one_smul]

/-- **Small linear adjustments.**  For a point `u`, a vector `w` and a radius `r` there is a
bound `ε₀ > 0` such that for `|ε| ≤ ε₀` some adjustment of the level of `ℓ` through `u`,
supported in the ball of radius `r` about `u`, is `y ↦ y + ε (ℓ y - ℓ u) w` on the ball of radius
`r / 2`. -/
theorem exists_isAdjust_small (ℓ : F →L[ℝ] ℝ) (u w : F) {r : ℝ} (hr : 0 < r) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, |ε| ≤ ε₀ →
      ∃ T : F ≃ₜ F, IsAdjust ℓ (ℓ u) (closedBall u r) T ∧
        ∀ y ∈ closedBall u (r / 2), T y = y + (ε * (ℓ y - ℓ u)) • w := by
  let ρ : ContDiffBump u := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hzero : ∀ y, y ∉ closedBall u r → ρ y = 0 := fun y hy =>
    ρ.zero_of_le_dist (le_of_lt (not_le.1 fun h => hy (mem_closedBall.2 h)))
  set G₁ : F → F := fun y => (ρ y * (ℓ y - ℓ u)) • w with hG₁
  have hG₁s : ContDiff ℝ ∞ G₁ :=
    (ρ.contDiff.mul (ℓ.contDiff.sub contDiff_const)).smul contDiff_const
  have hcs : HasCompactSupport G₁ :=
    HasCompactSupport.intro (isCompact_closedBall u r) fun y hy => by
      simp only [hG₁, hzero y hy, zero_mul, zero_smul]
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) hcs hG₁s (by simp)
  have hC0 : (0 : ℝ) ≤ C := C.coe_nonneg
  have hden : (0 : ℝ) < 2 * ((C : ℝ) + |ℓ w| + 1) := by positivity
  refine ⟨1 / (2 * ((C : ℝ) + |ℓ w| + 1)), by positivity, fun ε hε => ?_⟩
  have hεC : |ε| * C < 1 := by
    have h1 : |ε| * (C : ℝ) ≤ 1 / (2 * ((C : ℝ) + |ℓ w| + 1)) * C :=
      mul_le_mul_of_nonneg_right hε hC0
    have h2 : 1 / (2 * ((C : ℝ) + |ℓ w| + 1)) * C < 1 := by
      rw [one_div, inv_mul_lt_iff₀ hden]
      linarith [abs_nonneg (ℓ w)]
    linarith
  have hεw : |ε| * |ℓ w| ≤ 1 / 2 := by
    have h1 : |ε| * |ℓ w| ≤ 1 / (2 * ((C : ℝ) + |ℓ w| + 1)) * |ℓ w| :=
      mul_le_mul_of_nonneg_right hε (abs_nonneg _)
    have h2 : 1 / (2 * ((C : ℝ) + |ℓ w| + 1)) * |ℓ w| ≤ 1 / 2 := by
      rw [one_div, inv_mul_le_iff₀ hden]
      linarith [abs_nonneg (ℓ w)]
    linarith
  set G : F → F := fun y => ε • G₁ y with hG
  have hGs : ContDiff ℝ ∞ G := contDiff_const.smul hG₁s
  have hGL : LipschitzWith (⟨|ε|, abs_nonneg ε⟩ * C) G := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h1 := hC.dist_le_mul x y
    rw [dist_eq_norm] at h1
    rw [dist_eq_norm]
    simp only [hG]
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    calc |ε| * ‖G₁ x - G₁ y‖ ≤ |ε| * (C * dist x y) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = |ε| * C * dist x y := by ring
  have hc : (⟨|ε|, abs_nonneg ε⟩ * C : ℝ≥0) < 1 := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    exact hεC
  obtain ⟨T, hT, hTe⟩ := exists_isAdjust_of_lipschitz (ℓ := ℓ) (a := ℓ u)
    (K := closedBall u r) hGL hc hGs
    (fun y hy => by simp only [hG, hG₁, hzero y hy, zero_mul, zero_smul, smul_zero])
    (fun y => by
      have h1 : ℓ (G y) = ε * (ρ y * (ℓ y - ℓ u) * ℓ w) := by
        simp only [hG, hG₁, map_smul, smul_eq_mul]
      have h2 : |ρ y| ≤ 1 := abs_le.2 ⟨by linarith [ρ.nonneg (x := y)], ρ.le_one⟩
      rw [h1, abs_mul, abs_mul, abs_mul]
      calc |ε| * (|ρ y| * |ℓ y - ℓ u| * |ℓ w|)
          = (|ε| * |ℓ w|) * (|ρ y| * |ℓ y - ℓ u|) := by ring
        _ ≤ 1 / 2 * (1 * |ℓ y - ℓ u|) := by
            gcongr
        _ = |ℓ y - ℓ u| / 2 := by ring)
  refine ⟨T, hT, fun y hy => ?_⟩
  have h1 : ρ y = 1 := ρ.one_of_mem_closedBall hy
  rw [hTe]
  simp only [hG, hG₁, h1, one_mul, smul_smul]

/-- **Linear adjustments.**  For a point `u`, a vector `w` with `1 + ℓ w > 0` and a radius `r`
some adjustment of the level of `ℓ` through `u`, supported in the ball of radius `r` about `u`,
is the linear map `y ↦ y + (ℓ y - ℓ u) w` about `u` near `u`. -/
theorem exists_isAdjust_linear (ℓ : F →L[ℝ] ℝ) (u : F) {w : F} (hw : 0 < 1 + ℓ w) {r : ℝ}
    (hr : 0 < r) :
    ∃ T : F ≃ₜ F, IsAdjust ℓ (ℓ u) (closedBall u r) T ∧
      ∀ᶠ y in 𝓝 u, T y = y + (ℓ y - ℓ u) • w := by
  obtain ⟨ε₀, hε₀, hsmall⟩ := exists_isAdjust_small ℓ u w hr
  have hμpos : 0 < min 1 (1 + ℓ w) := lt_min one_pos hw
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (ε₀ * min 1 (1 + ℓ w)))
  have hmpos : (0 : ℝ) < m := lt_trans (by positivity) hm
  have key : ∀ j : ℕ, j ≤ m → ∃ T : F ≃ₜ F, IsAdjust ℓ (ℓ u) (closedBall u r) T ∧
      ∀ᶠ y in 𝓝 u, T y = y + ((j : ℝ) / m * (ℓ y - ℓ u)) • w := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨Homeomorph.refl F, IsAdjust.refl _ _ _, Eventually.of_forall fun y => ?_⟩
      simp
    | succ j ih =>
      intro hj
      obtain ⟨T, hT, hTe⟩ := ih (Nat.le_of_succ_le hj)
      have hθ0 : (0 : ℝ) ≤ (j : ℝ) / m := by positivity
      have hθ1 : (j : ℝ) / m ≤ 1 := by
        rw [div_le_one hmpos]
        exact_mod_cast Nat.le_of_succ_le hj
      have hDμ : min 1 (1 + ℓ w) ≤ 1 + (j : ℝ) / m * ℓ w := by
        have h1 : min 1 (1 + ℓ w) ≤ 1 := min_le_left _ _
        have h2 : min 1 (1 + ℓ w) ≤ 1 + ℓ w := min_le_right _ _
        nlinarith
      have hDpos : 0 < 1 + (j : ℝ) / m * ℓ w := lt_of_lt_of_le hμpos hDμ
      have hε : |1 / (m : ℝ) / (1 + (j : ℝ) / m * ℓ w)| ≤ ε₀ := by
        rw [abs_of_pos (by positivity)]
        have h1 : 1 / (m : ℝ) / (1 + (j : ℝ) / m * ℓ w) ≤ 1 / (m : ℝ) / min 1 (1 + ℓ w) :=
          div_le_div_of_nonneg_left (by positivity) hμpos hDμ
        have h2 : 1 / (m : ℝ) / min 1 (1 + ℓ w) ≤ ε₀ := by
          rw [div_div, div_le_iff₀ (by positivity)]
          rw [div_lt_iff₀ (by positivity)] at hm
          nlinarith
        linarith
      obtain ⟨S, hS, hSe⟩ := hsmall _ hε
      refine ⟨T.trans S, ?_, ?_⟩
      · have h := hT.trans hS
        rwa [union_self] at h
      · have hTu : T u = u := by
          have h := hTe.self_of_nhds
          simpa using h
        have hmem : ∀ᶠ y in 𝓝 u, T y ∈ closedBall u (r / 2) := by
          have h1 : closedBall u (r / 2) ∈ 𝓝 (T u) := by
            rw [hTu]
            exact closedBall_mem_nhds u (half_pos hr)
          exact T.continuous.continuousAt h1
        filter_upwards [hTe, hmem] with y hy hy'
        show S (T y) = _
        rw [hSe _ hy', hy, map_add, map_smul, smul_eq_mul, add_assoc, ← add_smul]
        congr 2
        have hD : ℓ y + (j : ℝ) / m * (ℓ y - ℓ u) * ℓ w - ℓ u =
            (ℓ y - ℓ u) * (1 + (j : ℝ) / m * ℓ w) := by ring
        have hE : 1 / (m : ℝ) / (1 + (j : ℝ) / m * ℓ w) *
            ((ℓ y - ℓ u) * (1 + (j : ℝ) / m * ℓ w)) = (ℓ y - ℓ u) / m := by
          rw [mul_comm (ℓ y - ℓ u), ← mul_assoc, div_mul_cancel₀ _ hDpos.ne']
          ring
        rw [hD, hE]
        push_cast
        ring
  obtain ⟨T, hT, hTe⟩ := key m le_rfl
  refine ⟨T, hT, ?_⟩
  filter_upwards [hTe] with y hy
  rw [hy, div_self hmpos.ne', one_mul]

/-- **Straightening a curve.**  For a smooth curve `γ` whose velocity at `t₀` is not in the
kernel of `ℓ` and a radius `r`, some adjustment of the level of `ℓ` through `γ t₀`, supported in
the ball of radius `r` about `γ t₀`, carries the tangent line of `γ` at `t₀` to `γ` near the
point, parameter by parameter: `γ t₀ + s • γ' t₀ ↦ γ (t₀ + s)` for all `s` near `0`. -/
theorem exists_isAdjust_straighten (ℓ : F →L[ℝ] ℝ) {γ : ℝ → F} (hγ : ContDiff ℝ ∞ γ) (t₀ : ℝ)
    (hc : ℓ (deriv γ t₀) ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∃ T : F ≃ₜ F, IsAdjust ℓ (ℓ (γ t₀)) (closedBall (γ t₀) r) T ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), T (γ t₀ + s • deriv γ t₀) = γ (t₀ + s) := by
  -- the remainder of the curve against its tangent line
  set R : ℝ → F := fun s => γ (t₀ + s) - γ t₀ - s • deriv γ t₀ with hR
  have hRs : ContDiff ℝ ∞ R :=
    ((hγ.comp (contDiff_const.add contDiff_id)).sub contDiff_const).sub
      (contDiff_id.smul contDiff_const)
  have hRdiff : Differentiable ℝ R := hRs.differentiable (by simp)
  have hR0 : R 0 = 0 := by simp [hR]
  have hRd : ∀ s, deriv R s = deriv γ (t₀ + s) - deriv γ t₀ := by
    intro s
    have h1 : HasDerivAt (fun s => γ (t₀ + s)) (deriv γ (t₀ + s)) s :=
      HasDerivAt.comp_const_add t₀ s ((hγ.differentiable (by simp)) (t₀ + s)).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => s • deriv γ t₀) (deriv γ t₀) s := by
      simpa using (hasDerivAt_id s).smul_const (deriv γ t₀)
    exact ((h1.sub_const (γ t₀)).sub h2).deriv
  have hRd0 : deriv R 0 = 0 := by rw [hRd, add_zero, sub_self]
  have hRc : Continuous (deriv R) := hRs.continuous_deriv (by simp)
  -- the unit bump and its Lipschitz constant
  let ρ₁ : ContDiffBump (0 : F) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hρ₁ : ContDiff ℝ ∞ (ρ₁ : F → ℝ) := ρ₁.contDiff
  obtain ⟨L₁, hL₁⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ)
    ρ₁.hasCompactSupport hρ₁ (by simp)
  have hL₁0 : (0 : ℝ) ≤ L₁ := L₁.coe_nonneg
  set c : ℝ := ℓ (deriv γ t₀) with hcdef
  have hcpos : 0 < |c| := abs_pos.2 hc
  -- the smallness of the remainder
  set η : ℝ := |c| / (2 * (‖ℓ‖ + 1) * (1 + L₁)) with hη
  have hηpos : 0 < η := by positivity
  have hηb : η * (|c|⁻¹ * ‖ℓ‖) * (1 + L₁) ≤ 1 / 2 := by
    have h1 : η * (|c|⁻¹ * ‖ℓ‖) * (1 + L₁) = ‖ℓ‖ / (2 * (‖ℓ‖ + 1)) := by
      rw [hη]
      field_simp
    rw [h1, div_le_iff₀ (by positivity)]
    linarith [norm_nonneg ℓ]
  have hηb' : η * (|c|⁻¹ * ‖ℓ‖) ≤ 1 / 2 := by
    have h1 : 0 ≤ η * (|c|⁻¹ * ‖ℓ‖) := by positivity
    nlinarith
  obtain ⟨σ', hσ', hσb⟩ := Metric.continuousAt_iff.1 hRc.continuousAt η hηpos
  have hRder : ∀ s : ℝ, |s| ≤ σ' / 2 → ‖deriv R s‖ ≤ η := by
    intro s hs
    have h1 : dist s 0 < σ' := by
      rw [Real.dist_eq, sub_zero]
      linarith
    have h2 := hσb h1
    rw [hRd0, dist_zero_right] at h2
    exact h2.le
  have hRval : ∀ s : ℝ, |s| ≤ σ' / 2 → ‖R s‖ ≤ η * |s| := by
    intro s hs
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := R)
      (s := Icc (-(σ' / 2)) (σ' / 2)) (x := 0) (y := s) (C := η) (fun x _ => hRdiff x)
      (fun x hx => hRder x (abs_le.2 hx)) (convex_Icc _ _) ⟨by linarith, by linarith⟩
      (abs_le.1 hs)
    simpa [hR0] using h
  -- the radius of the support
  set ρ : ℝ := min r (σ' / 2 * |c| / (‖ℓ‖ + 1)) with hρ
  have hρpos : 0 < ρ := lt_min hr (by positivity)
  have hρr : ρ ≤ r := min_le_left _ _
  have hρσ : |c|⁻¹ * (‖ℓ‖ * ρ) ≤ σ' / 2 := by
    have h1 : ρ ≤ σ' / 2 * |c| / (‖ℓ‖ + 1) := min_le_right _ _
    have h2 : ‖ℓ‖ * ρ ≤ σ' / 2 * |c| := by
      rw [le_div_iff₀ (by positivity)] at h1
      have h3 : ρ * (‖ℓ‖ + 1) = ‖ℓ‖ * ρ + ρ := by ring
      linarith
    rw [inv_mul_le_iff₀ hcpos, mul_comm |c|]
    exact h2
  -- the cut-off function
  set f : F → ℝ := fun y => ρ₁ (ρ⁻¹ • (y - γ t₀)) with hf
  have hfs : ContDiff ℝ ∞ f :=
    hρ₁.comp (contDiff_const.smul (contDiff_id.sub contDiff_const))
  have hnorm : ∀ y : F, ‖ρ⁻¹ • (y - γ t₀)‖ = ρ⁻¹ * ‖y - γ t₀‖ := fun y => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρpos)]
  have hf1 : ∀ y, ‖y - γ t₀‖ ≤ ρ / 2 → f y = 1 := by
    intro y hy
    apply ρ₁.one_of_mem_closedBall
    rw [mem_closedBall, dist_zero_right, hnorm, inv_mul_le_iff₀ hρpos]
    show ‖y - γ t₀‖ ≤ ρ * (1 / 2)
    linarith
  have hf0 : ∀ y, ρ ≤ ‖y - γ t₀‖ → f y = 0 := by
    intro y hy
    apply ρ₁.zero_of_le_dist
    rw [dist_zero_right, hnorm, le_inv_mul_iff₀ hρpos]
    show ρ * 1 ≤ ‖y - γ t₀‖
    linarith
  have hfle : ∀ y, |f y| ≤ 1 := fun y =>
    abs_le.2 ⟨by linarith [ρ₁.nonneg (x := ρ⁻¹ • (y - γ t₀))], ρ₁.le_one⟩
  have hfL : LipschitzWith (L₁ * ⟨ρ⁻¹, (inv_pos.2 hρpos).le⟩) f := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h1 := hL₁.dist_le_mul (ρ⁻¹ • (x - γ t₀)) (ρ⁻¹ • (y - γ t₀))
    have h2 : dist (ρ⁻¹ • (x - γ t₀)) (ρ⁻¹ • (y - γ t₀)) = ρ⁻¹ * dist x y := by
      rw [dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hρpos), dist_eq_norm]
    rw [h2] at h1
    calc dist (f x) (f y) ≤ L₁ * (ρ⁻¹ * dist x y) := h1
      _ = L₁ * ρ⁻¹ * dist x y := by ring
  have hfd : ∀ y, ‖fderiv ℝ f y‖ ≤ L₁ * ρ⁻¹ := fun y => by
    have h := norm_fderiv_le_of_lipschitz ℝ hfL (x₀ := y)
    exact_mod_cast h
  -- the parameter along the tangent line
  set A : F → ℝ := fun y => c⁻¹ * ℓ (y - γ t₀) with hA
  have hAs : ContDiff ℝ ∞ A :=
    contDiff_const.mul (ℓ.contDiff.comp (contDiff_id.sub contDiff_const))
  have hℓle : ∀ z : F, |ℓ z| ≤ ‖ℓ‖ * ‖z‖ := fun z => by
    have h := ℓ.le_opNorm z
    rwa [Real.norm_eq_abs] at h
  have hAabs : ∀ y, |A y| ≤ |c|⁻¹ * (‖ℓ‖ * ‖y - γ t₀‖) := by
    intro y
    rw [hA, abs_mul, abs_inv]
    exact mul_le_mul_of_nonneg_left (hℓle _) (inv_nonneg.2 (abs_nonneg c))
  have hAL : LipschitzWith ⟨|c|⁻¹ * ‖ℓ‖, by positivity⟩ A := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, dist_eq_norm]
    have h1 : A x - A y = c⁻¹ * ℓ (x - y) := by
      simp only [hA]
      rw [← mul_sub, ← map_sub, sub_sub_sub_cancel_right]
    rw [h1, abs_mul, abs_inv]
    show |c|⁻¹ * |ℓ (x - y)| ≤ |c|⁻¹ * ‖ℓ‖ * ‖x - y‖
    calc |c|⁻¹ * |ℓ (x - y)| ≤ |c|⁻¹ * (‖ℓ‖ * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (hℓle _) (inv_nonneg.2 (abs_nonneg c))
      _ = |c|⁻¹ * ‖ℓ‖ * ‖x - y‖ := by ring
  have hAd : ∀ y, ‖fderiv ℝ A y‖ ≤ |c|⁻¹ * ‖ℓ‖ := fun y => by
    have h := norm_fderiv_le_of_lipschitz ℝ hAL (x₀ := y)
    exact_mod_cast h
  -- the perturbation
  set G : F → F := fun y => f y • R (A y) with hG
  have hRA : ContDiff ℝ ∞ fun y => R (A y) := hRs.comp hAs
  have hGs : ContDiff ℝ ∞ G := hfs.smul hRA
  have hball : ∀ y, y ∈ closedBall (γ t₀) ρ → |A y| ≤ |c|⁻¹ * (‖ℓ‖ * ρ) := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm] at hy
    refine (hAabs y).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
      (inv_nonneg.2 (abs_nonneg c))
  have hG0 : ∀ y, y ∉ closedBall (γ t₀) ρ → G y = 0 := by
    intro y hy
    have h1 : ρ ≤ ‖y - γ t₀‖ := by
      rw [mem_closedBall, dist_eq_norm, not_le] at hy
      exact hy.le
    simp only [hG, hf0 y h1, zero_smul]
  have hGder : ∀ y, ‖fderiv ℝ G y‖ ≤ 1 / 2 := by
    intro y
    by_cases hy : y ∈ closedBall (γ t₀) ρ
    · have hAy := hball y hy
      have hAy' : |A y| ≤ σ' / 2 := hAy.trans hρσ
      have h1 : fderiv ℝ G y =
          f y • fderiv ℝ (fun y => R (A y)) y + (fderiv ℝ f y).smulRight (R (A y)) :=
        fderiv_fun_smul ((hfs.differentiable (by simp)) y) ((hRA.differentiable (by simp)) y)
      have h2 : fderiv ℝ (fun y => R (A y)) y = (fderiv ℝ R (A y)).comp (fderiv ℝ A y) :=
        fderiv_comp y (hRdiff (A y)) ((hAs.differentiable (by simp)) y)
      have h3 : ‖fderiv ℝ (fun y => R (A y)) y‖ ≤ η * (|c|⁻¹ * ‖ℓ‖) := by
        rw [h2]
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        rw [← norm_deriv_eq_norm_fderiv]
        exact mul_le_mul (hRder _ hAy') (hAd y) (norm_nonneg _) hηpos.le
      have h4 : ‖R (A y)‖ ≤ η * (|c|⁻¹ * (‖ℓ‖ * ρ)) :=
        (hRval _ hAy').trans (mul_le_mul_of_nonneg_left hAy hηpos.le)
      have h5 : ‖f y • fderiv ℝ (fun y => R (A y)) y‖ ≤ 1 * (η * (|c|⁻¹ * ‖ℓ‖)) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hfle y) h3 (norm_nonneg _) zero_le_one
      have h6 : ‖(fderiv ℝ f y).smulRight (R (A y))‖ ≤
          L₁ * ρ⁻¹ * (η * (|c|⁻¹ * (‖ℓ‖ * ρ))) := by
        rw [ContinuousLinearMap.norm_smulRight_apply]
        exact mul_le_mul (hfd y) h4 (norm_nonneg _) (by positivity)
      have h7 : 1 * (η * (|c|⁻¹ * ‖ℓ‖)) + L₁ * ρ⁻¹ * (η * (|c|⁻¹ * (‖ℓ‖ * ρ))) =
          η * (|c|⁻¹ * ‖ℓ‖) * (1 + L₁) := by
        field_simp
      rw [h1]
      calc ‖f y • fderiv ℝ (fun y => R (A y)) y + (fderiv ℝ f y).smulRight (R (A y))‖
          ≤ ‖f y • fderiv ℝ (fun y => R (A y)) y‖ + ‖(fderiv ℝ f y).smulRight (R (A y))‖ :=
            norm_add_le _ _
        _ ≤ 1 * (η * (|c|⁻¹ * ‖ℓ‖)) + L₁ * ρ⁻¹ * (η * (|c|⁻¹ * (‖ℓ‖ * ρ))) := add_le_add h5 h6
        _ = η * (|c|⁻¹ * ‖ℓ‖) * (1 + L₁) := h7
        _ ≤ 1 / 2 := hηb
    · have hev : G =ᶠ[𝓝 y] fun _ => (0 : F) := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy] with z hz using hG0 z hz
      rw [hev.fderiv_eq]
      simp
  have hGL : LipschitzWith (1 / 2 : ℝ≥0) G :=
    lipschitzWith_of_nnnorm_fderiv_le (hGs.differentiable (by simp)) fun y => by
      rw [← NNReal.coe_le_coe]
      simpa using hGder y
  have hhalf : (1 / 2 : ℝ≥0) < 1 := by
    rw [← NNReal.coe_lt_coe]
    norm_num
  obtain ⟨T, hT, hTe⟩ := exists_isAdjust_of_lipschitz (ℓ := ℓ) (a := ℓ (γ t₀))
    (K := closedBall (γ t₀) r) hGL hhalf hGs
    (fun y hy => hG0 y fun h => hy (closedBall_subset_closedBall hρr h))
    (fun y => by
      by_cases hy : y ∈ closedBall (γ t₀) ρ
      · have hAy' : |A y| ≤ σ' / 2 := (hball y hy).trans hρσ
        have h1 : ℓ (G y) = f y * ℓ (R (A y)) := by
          simp only [hG, map_smul, smul_eq_mul]
        have h2 : |ℓ (R (A y))| ≤ ‖ℓ‖ * (η * |A y|) :=
          (hℓle _).trans (mul_le_mul_of_nonneg_left (hRval _ hAy') (norm_nonneg _))
        have h3 : |A y| = |c|⁻¹ * |ℓ y - ℓ (γ t₀)| := by
          rw [hA, abs_mul, abs_inv, map_sub]
        rw [h1, abs_mul]
        calc |f y| * |ℓ (R (A y))| ≤ 1 * (‖ℓ‖ * (η * |A y|)) :=
              mul_le_mul (hfle y) h2 (abs_nonneg _) zero_le_one
          _ = η * (|c|⁻¹ * ‖ℓ‖) * |ℓ y - ℓ (γ t₀)| := by
              rw [h3]
              ring
          _ ≤ 1 / 2 * |ℓ y - ℓ (γ t₀)| := mul_le_mul_of_nonneg_right hηb' (abs_nonneg _)
          _ = |ℓ y - ℓ (γ t₀)| / 2 := by ring
      · rw [hG0 y hy, map_zero, abs_zero]
        positivity)
  refine ⟨T, hT, ?_⟩
  -- on the tangent line near the point
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ‖s • deriv γ t₀‖ < ρ / 2 := by
    have hcont : Continuous fun s : ℝ => ‖s • deriv γ t₀‖ := by fun_prop
    have h0 : ‖(0 : ℝ) • deriv γ t₀‖ < ρ / 2 := by
      rw [zero_smul, norm_zero]
      positivity
    exact (hcont.tendsto 0).eventually (gt_mem_nhds h0)
  filter_upwards [hev] with s hs
  rw [hTe]
  have h1 : f (γ t₀ + s • deriv γ t₀) = 1 := hf1 _ (by rw [add_sub_cancel_left]; exact hs.le)
  have h2 : A (γ t₀ + s • deriv γ t₀) = s := by
    simp only [hA, add_sub_cancel_left, map_smul, smul_eq_mul]
    rw [← hcdef]
    field_simp
  simp only [hG, h1, h2, one_smul, hR]
  abel

/-- **Adjusting a germ.**  Let `g` and `h` be smooth curves with `g t₀ = h t₀` whose velocities
at `t₀` lie on the same side of the kernel of `ℓ`.  For every radius `r` some adjustment of the
level of `ℓ` through the common point, supported in the ball of radius `r` about it, carries
`g t` to `h t` for all `t` near `t₀`. -/
theorem exists_isAdjust_germ (ℓ : F →L[ℝ] ℝ) {g h : ℝ → F} {t₀ : ℝ} (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) (hgh : g t₀ = h t₀)
    (hℓ : 0 < ℓ (deriv g t₀) * ℓ (deriv h t₀)) {r : ℝ} (hr : 0 < r) :
    ∃ T : F ≃ₜ F, IsAdjust ℓ (ℓ (g t₀)) (closedBall (g t₀) r) T ∧
      ∀ᶠ t in 𝓝 t₀, T (g t) = h t := by
  have hcg : ℓ (deriv g t₀) ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hℓ
    exact lt_irrefl _ hℓ
  have hch : ℓ (deriv h t₀) ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hℓ
    exact lt_irrefl _ hℓ
  obtain ⟨Tg, hTg, hTge⟩ := exists_isAdjust_straighten ℓ hg t₀ hcg hr
  obtain ⟨Th, hTh, hThe⟩ := exists_isAdjust_straighten ℓ hh t₀ hch hr
  rw [← hgh] at hTh hThe
  set w : F := (ℓ (deriv g t₀))⁻¹ • (deriv h t₀ - deriv g t₀) with hw
  have hw1 : 0 < 1 + ℓ w := by
    have h1 : 1 + ℓ w = ℓ (deriv g t₀) * ℓ (deriv h t₀) / ℓ (deriv g t₀) ^ 2 := by
      rw [hw, map_smul, map_sub, smul_eq_mul]
      field_simp
      ring
    rw [h1]
    positivity
  obtain ⟨TA, hTA, hTAe⟩ := exists_isAdjust_linear ℓ (g t₀) hw1 hr
  refine ⟨(Tg.symm.trans TA).trans Th, ?_, ?_⟩
  · have h1 := (hTg.symm.trans hTA).trans hTh
    rwa [union_self, union_self] at h1
  · have hline : Tendsto (fun s : ℝ => g t₀ + s • deriv g t₀) (𝓝 0) (𝓝 (g t₀)) := by
      have hc : Continuous fun s : ℝ => g t₀ + s • deriv g t₀ := by fun_prop
      simpa using hc.tendsto 0
    have hev : ∀ᶠ s in 𝓝 (0 : ℝ), Th (TA (Tg.symm (g (t₀ + s)))) = h (t₀ + s) := by
      filter_upwards [hTge, hline.eventually hTAe, hThe] with s h1 h2 h3
      have h5 : ℓ (g t₀ + s • deriv g t₀) - ℓ (g t₀) = s * ℓ (deriv g t₀) := by
        rw [map_add, map_smul, add_sub_cancel_left, smul_eq_mul]
      rw [← h1, Tg.symm_apply_apply, h2, h5]
      have h4 : g t₀ + s • deriv g t₀ + (s * ℓ (deriv g t₀)) • w = g t₀ + s • deriv h t₀ := by
        rw [hw, smul_smul, mul_assoc, mul_inv_cancel₀ hcg, mul_one, smul_sub]
        abel
      rw [h4, h3]
    have hshift : Tendsto (fun t : ℝ => t - t₀) (𝓝 t₀) (𝓝 0) := by
      have hc : Continuous fun t : ℝ => t - t₀ := by fun_prop
      simpa using hc.tendsto t₀
    filter_upwards [hshift.eventually hev] with t ht
    rw [add_sub_cancel] at ht
    exact ht

/-- **Adjusting a germ on a surface.**  Let `κ` be a smooth injective map of `F` with positive
Jacobian determinant which carries the kernel of `ℓ` onto the part of `S` in its image, and let
`g` and `h` be smooth curves through the same point `κ c` of `S` at the parameter `t₀`, whose
velocities there are the images under the differential of `κ` of vectors on the same side of the
kernel of `ℓ`.  Then for every open set `O` containing the point there is a smooth injective map
`Ψ` of `F` with positive Jacobian determinant which preserves `S`, is the identity outside `O`
and outside the image of `κ`, and carries `g t` to `h t` for all `t` near `t₀`. -/
theorem exists_germ_adjustment_of_chart {S : Set F} (ℓ : F →L[ℝ] ℝ) {κ : F → F}
    (hκ : ContDiff ℝ ∞ κ) (hinj : Function.Injective κ) (hdet : ∀ x, 0 < (fderiv ℝ κ x).det)
    (hS : ∀ x, κ x ∈ S ↔ ℓ x = 0) {g h : ℝ → F} {t₀ : ℝ} (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) (hgh : g t₀ = h t₀) {c vg vh : F} (hc : κ c = g t₀) (hc0 : ℓ c = 0)
    (hvg : fderiv ℝ κ c vg = deriv g t₀) (hvh : fderiv ℝ κ c vh = deriv h t₀)
    (hsign : 0 < ℓ vg * ℓ vh) {O : Set F} (hO : IsOpen O) (hcO : g t₀ ∈ O) :
    ∃ Ψ : F → F, ContDiff ℝ ∞ Ψ ∧ Function.Injective Ψ ∧ (∀ y, 0 < (fderiv ℝ Ψ y).det) ∧
      (∀ y, Ψ y ∈ S ↔ y ∈ S) ∧ (∀ y, y ∉ O → Ψ y = y) ∧ (∀ y, y ∉ range κ → Ψ y = y) ∧
      ∀ᶠ t in 𝓝 t₀, Ψ (g t) = h t := by
  have hdet' : ∀ x, (fderiv ℝ κ x).det ≠ 0 := fun x => (hdet x).ne'
  have hopen : IsOpen (range κ) := (SmoothPush.isOpenMap_of_det_ne_zero hκ hdet').isOpen_range
  have hinv : ∀ x, Function.invFun κ (κ x) = x := Function.leftInverse_invFun hinj
  -- the two curves in the chart
  have hgr : ∀ᶠ t in 𝓝 t₀, g t ∈ range κ :=
    hg.continuous.continuousAt (hopen.mem_nhds ⟨c, hc⟩)
  have hhr : ∀ᶠ t in 𝓝 t₀, h t ∈ range κ :=
    hh.continuous.continuousAt (hopen.mem_nhds ⟨c, hc.trans hgh⟩)
  have hsm : ∀ {q : ℝ → F}, ContDiff ℝ ∞ q → (∀ᶠ t in 𝓝 t₀, q t ∈ range κ) →
      ∀ᶠ t in 𝓝 t₀, ContDiffAt ℝ ∞ (fun t => Function.invFun κ (q t)) t := by
    intro q hq hqr
    filter_upwards [hqr] with t ht
    obtain ⟨x, hx⟩ := ht
    have h1 := SmoothPush.contDiffAt_invFun hκ hinj hdet' x
    rw [hx] at h1
    exact h1.comp t hq.contDiffAt
  -- the velocity of a curve in the chart
  have hvel : ∀ {q γ : ℝ → F} {v : F}, ContDiff ℝ ∞ q → ContDiff ℝ ∞ γ →
      (∀ᶠ t in 𝓝 t₀, q t ∈ range κ) → (γ =ᶠ[𝓝 t₀] fun t => Function.invFun κ (q t)) →
      κ c = q t₀ → fderiv ℝ κ c v = deriv q t₀ → γ t₀ = c ∧ deriv γ t₀ = v := by
    intro q γ v hq hγ hqr hγq hcq hv
    have h0 : γ t₀ = c := by
      have h := hγq.self_of_nhds
      simp only at h
      rw [h, ← hcq, hinv]
    refine ⟨h0, ?_⟩
    have h1 : (fun t => κ (γ t)) =ᶠ[𝓝 t₀] q := by
      filter_upwards [hγq, hqr] with t ht ht'
      rw [ht]
      exact Function.invFun_eq ht'
    have h2 : HasDerivAt (fun t => κ (γ t)) (fderiv ℝ κ (γ t₀) (deriv γ t₀)) t₀ :=
      (((hκ.differentiable (by simp)) (γ t₀)).hasFDerivAt).comp_hasDerivAt t₀
        ((hγ.differentiable (by simp)) t₀).hasDerivAt
    have h3 : deriv q t₀ = fderiv ℝ κ c (deriv γ t₀) := by
      rw [← h1.deriv_eq, h2.deriv, h0]
    have h4 : fderiv ℝ κ c (deriv γ t₀) = fderiv ℝ κ c v := by rw [← h3, hv]
    have h5 := ((fderiv ℝ κ c).toContinuousLinearEquivOfDetNeZero (hdet' c)).injective
    apply h5
    simpa [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero] using h4
  obtain ⟨γg, hγg, hγge⟩ := exists_contDiff_eventuallyEq (hsm hg hgr)
  obtain ⟨γh, hγh, hγhe⟩ := exists_contDiff_eventuallyEq (hsm hh hhr)
  obtain ⟨hg0, hgv⟩ := hvel hg hγg hgr hγge hc hvg
  obtain ⟨hh0, hhv⟩ := hvel hh hγh hhr hγhe (hc.trans hgh) hvh
  -- a ball about the point of the chart inside the preimage of `O`
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 (hO.preimage hκ.continuous) c
    (by rw [mem_preimage, hc]; exact hcO)
  have hK : κ '' closedBall c (ε / 2) ⊆ O := by
    rintro _ ⟨x, hx, rfl⟩
    exact hεO (closedBall_subset_ball (half_lt_self hε) hx)
  obtain ⟨T, hT, hTe⟩ := exists_isAdjust_germ ℓ hγg hγh (hg0.trans hh0.symm)
    (by rw [hgv, hhv]; exact hsign) (half_pos hε)
  rw [hg0, hc0] at hT
  refine ⟨SmoothPush.implant κ T, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact SmoothPush.contDiff_implant hκ hinj hdet' hT.contDiff (isCompact_closedBall c (ε / 2))
      hT.eq_self
  · exact SmoothPush.injective_implant hinj T.injective
  · exact SmoothPush.det_fderiv_implant_pos hκ hinj hdet hT.contDiff hT.det_pos
      (isCompact_closedBall c (ε / 2)) hT.eq_self
  · intro y
    by_cases hy : y ∈ range κ
    · obtain ⟨x, rfl⟩ := hy
      rw [SmoothPush.implant_apply hinj]
      exact (hS (T x)).trans ((hT.eq_iff x).trans (hS x).symm)
    · rw [SmoothPush.implant_of_notMem _ hy]
  · intro y hy
    exact SmoothPush.implant_of_notMem_image hinj hT.eq_self fun hy' => hy (hK hy')
  · intro y hy
    exact SmoothPush.implant_of_notMem _ hy
  · filter_upwards [hgr, hhr, hγge, hγhe, hTe] with t ht ht' h1 h2 h3
    obtain ⟨x, hx⟩ := ht
    rw [← hx, SmoothPush.implant_apply hinj]
    have h4 : γg t = x := by rw [h1, ← hx, hinv]
    rw [← h4, h3, h2]
    exact Function.invFun_eq ht'

end GermAdjust

/-- **Adjusting a germ on a surface of `ℝ³`.**  Let `κ` be a smooth injective map of `ℝ³` with
positive Jacobian determinant which carries the plane `x₀ = 0` onto the part of `S` in its image,
and let `g` and `h` be smooth curves through the same point `κ c` of `S` at the parameter `t₀`
which cross `S` there in the same direction: their velocities are the images under the
differential of `κ` of vectors whose first coordinates have the same sign.  Then for every open
set `O` containing the point there is a smooth injective map `Ψ` of `ℝ³` with positive Jacobian
determinant which preserves `S`, is the identity outside `O` and outside the image of `κ`, and
carries `g t` to `h t` for all `t` near `t₀`. -/
theorem Knot.exists_germ_adjustment_of_boxChart {S : Set (EuclideanSpace ℝ (Fin 3))}
    {κ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hκ : ContDiff ℝ ∞ κ)
    (hinj : Function.Injective κ) (hdet : ∀ x, 0 < (fderiv ℝ κ x).det)
    (hS : ∀ x, κ x ∈ S ↔ x 0 = 0) {g h : ℝ → EuclideanSpace ℝ (Fin 3)} {t₀ : ℝ}
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (hgh : g t₀ = h t₀)
    {c vg vh : EuclideanSpace ℝ (Fin 3)} (hc : κ c = g t₀) (hc0 : c 0 = 0)
    (hvg : fderiv ℝ κ c vg = deriv g t₀) (hvh : fderiv ℝ κ c vh = deriv h t₀)
    (hsign : 0 < vg 0 * vh 0) {O : Set (EuclideanSpace ℝ (Fin 3))} (hO : IsOpen O)
    (hcO : g t₀ ∈ O) :
    ∃ Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ Ψ ∧
      Function.Injective Ψ ∧ (∀ y, 0 < (fderiv ℝ Ψ y).det) ∧ (∀ y, Ψ y ∈ S ↔ y ∈ S) ∧
      (∀ y, y ∉ O → Ψ y = y) ∧ (∀ y, y ∉ Set.range κ → Ψ y = y) ∧
      ∀ᶠ t in 𝓝 t₀, Ψ (g t) = h t :=
  GermAdjust.exists_germ_adjustment_of_chart (EuclideanSpace.proj (0 : Fin 3)) hκ hinj hdet hS
    hg hh hgh hc hc0 hvg hvh hsign hO hcO
