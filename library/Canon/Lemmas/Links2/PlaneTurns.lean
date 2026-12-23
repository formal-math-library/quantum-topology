/-
The number of turns of a plane curve around the origin, and bounded perturbations of linear maps.
-/
import Canon.Lemmas.FundamentalGroup.CircleIndex
import Canon.Lemmas.Topology.LocalDegree
import Canon.Lemmas.Topology.PlanarLocalDegree

/-!
# Self-maps of the plane near the origin and near infinity

A continuous self-map of the plane that vanishes only at the origin turns equally often around the
origin on small and on large circles.  If it preserves orientation at the origin and stays at
bounded distance from an invertible linear map, the determinant of the linear map is positive.

## Main result

* `Published2.PlaneTurns.det_pos_of_norm_sub_le`.
-/

open Set Filter Metric Topology
open scoped ComplexConjugate unitInterval

namespace Published2.PlaneTurns

/-- The direction of a nonzero complex number. -/
noncomputable def direction : C({z : ℂ // z ≠ 0}, Circle) :=
  Circle.unitVectorMap (fun z : {z : ℂ // z ≠ 0} => (z : ℂ)) continuous_subtype_val fun z => z.2

/-- The number of turns around the origin of a closed curve of nonzero complex numbers. -/
noncomputable def turns (k : C(Circle, {z : ℂ // z ≠ 0})) : ℤ := Circle.degree (direction.comp k)

theorem turns_eq_of_homotopic {k k' : C(Circle, {z : ℂ // z ≠ 0})} (h : k.Homotopic k') :
    turns k = turns k' :=
  Circle.degree_eq_of_homotopic ((ContinuousMap.Homotopic.refl direction).comp h)

/-- The restriction to the circle of radius `r` of a map that vanishes at most at the origin. -/
noncomputable def onCircle {G : ℂ → ℂ} (hG : Continuous G) (h0 : ∀ z, z ≠ 0 → G z ≠ 0) {r : ℝ}
    (hr : 0 < r) : C(Circle, {z : ℂ // z ≠ 0}) :=
  ⟨fun u => ⟨G (r * u), h0 _ (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') u.coe_ne_zero)⟩,
    (hG.comp (by fun_prop)).subtype_mk _⟩

variable {G : ℂ → ℂ} (hG : Continuous G) (h0 : ∀ z, z ≠ 0 → G z ≠ 0)

theorem turns_onCircle_eq {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') :
    turns (onCircle hG h0 hr) = turns (onCircle hG h0 hr') := by
  have hpos : ∀ t : I, 0 < (1 - (t : ℝ)) * r + t * r' := fun t => by
    rcases t.2.1.eq_or_lt with h | h
    · rw [← h]
      simpa using hr
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 t.2.2) hr.le) (mul_pos h hr')
  refine turns_eq_of_homotopic ⟨⟨⟨fun p => onCircle hG h0 (hpos p.1) p.2, ?_⟩, fun u => ?_,
    fun u => ?_⟩⟩
  · refine Continuous.subtype_mk (hG.comp ?_) _
    fun_prop
  · exact Subtype.ext (by simp [onCircle])
  · exact Subtype.ext (by simp [onCircle])

/-- A map that preserves orientation at the origin turns once. -/
theorem turns_onCircle_eq_one (hG0 : G 0 = 0) (h : IsOrientationPreservingAt G 0) {r : ℝ}
    (hr : 0 < r) : turns (onCircle hG h0 hr) = 1 := by
  obtain ⟨ε, hε, hrε⟩ := h.exists_homotopic_id_circle
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨-, f, hf, hid⟩ := hrε (ε / 2) hε2 (half_lt_self hε)
  rw [turns_onCircle_eq hG h0 hr hε2, turns, ← Circle.degree_id, ← Circle.degree_eq_of_homotopic hid]
  congr 1
  ext1 u
  have hu := hf u
  rw [zero_add, hG0, sub_zero] at hu
  obtain ⟨_, h1⟩ := Circle.eq_unitVector (norm_pos_iff.2 (onCircle hG h0 hε2 u).2) hu
  exact h1.symm

/-- Reflection reverses the turns. -/
theorem turns_conj {k k' : C(Circle, {z : ℂ // z ≠ 0})} (h : ∀ u, (k' u : ℂ) = conj (k u : ℂ)) :
    turns k' = -turns k := by
  have e : direction.comp k' = (⟨fun z : Circle => z ^ (-1 : ℤ), continuous_zpow _⟩ :
      C(Circle, Circle)).comp (direction.comp k) := by
    ext1 u
    refine Circle.ext ?_
    show (k' u : ℂ) / (‖(k' u : ℂ)‖ : ℂ) = ((direction (k u) ^ (-1 : ℤ) : Circle) : ℂ)
    rw [zpow_neg_one, Circle.coe_inv_eq_conj, h, Complex.norm_conj]
    show _ = conj ((k u : ℂ) / (‖(k u : ℂ)‖ : ℂ))
    rw [map_div₀, Complex.conj_ofReal]
  rw [turns, e, Circle.degree_comp, Circle.degree_zpow, neg_one_mul, turns]

include hG h0 in
/-- A map that vanishes only at the origin, preserves orientation there and stays at bounded
distance from an invertible linear map: the determinant of the linear map is positive. -/
theorem det_pos_of_norm_sub_le (hG0 : G 0 = 0) (h : IsOrientationPreservingAt G 0)
    {L : ℂ →L[ℝ] ℂ} (hL : L.det ≠ 0) {C : ℝ} (hC : ∀ z, ‖G z - L z‖ ≤ C) : 0 < L.det := by
  by_contra hneg
  have hL0 : ∀ z, z ≠ 0 → L z ≠ 0 := fun z hz h =>
    hz (ContinuousLinearMap.eq_zero_of_det_ne_zero hL h)
  let Λ := L.toContinuousLinearEquivOfDetNeZero hL
  set K : ℝ := ‖(Λ.symm : ℂ →L[ℝ] ℂ)‖
  have hK : ∀ v, ‖v‖ ≤ K * ‖L v‖ := fun v => by
    calc ‖v‖ = ‖(Λ.symm : ℂ →L[ℝ] ℂ) (Λ v)‖ := by simp
      _ ≤ K * ‖L v‖ := (Λ.symm : ℂ →L[ℝ] ℂ).le_opNorm _
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hr : 0 < K * C + 1 := add_pos_of_nonneg_of_pos (mul_nonneg (norm_nonneg _) hC0) one_pos
  -- on a large circle the map turns as the linear map
  have h1 : turns (onCircle hG h0 hr) = turns (onCircle L.continuous hL0 hr) := by
    refine turns_eq_of_homotopic (NonvanishingHomotopy.homotopic_of_segment fun t ht u h0 => ?_)
    change (1 - t) • G (((K * C + 1 : ℝ) : ℂ) * u) + t • L (((K * C + 1 : ℝ) : ℂ) * u) = 0 at h0
    set y : ℂ := ((K * C + 1 : ℝ) : ℂ) * u
    have hy : ‖y‖ = K * C + 1 := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
    have e : L y = -((1 - t) • (G y - L y)) := by
      refine eq_neg_iff_add_eq_zero.2 (Eq.trans ?_ h0)
      module
    have hLy : ‖L y‖ ≤ C := by
      calc ‖L y‖ = |1 - t| * ‖G y - L y‖ := by
            conv_lhs => rw [e, norm_neg, norm_smul, Real.norm_eq_abs]
        _ ≤ 1 * C := mul_le_mul (abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩) (hC y)
            (norm_nonneg _) zero_le_one
        _ = C := one_mul C
    have := (hK y).trans (mul_le_mul_of_nonneg_left hLy (norm_nonneg _))
    rw [hy] at this
    linarith
  -- the linear map followed by the reflection preserves orientation
  let L' : ℂ →L[ℝ] ℂ := (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp L
  have hdet : L'.det = -L.det := by
    show LinearMap.det ((Complex.conjCLE : ℂ →L[ℝ] ℂ).toLinearMap ∘ₗ (L : ℂ →ₗ[ℝ] ℂ)) = _
    rw [LinearMap.det_comp]
    have : LinearMap.det (Complex.conjCLE : ℂ →L[ℝ] ℂ).toLinearMap = -1 := Complex.det_conjAe
    rw [this, neg_one_mul]
  have hL'0 : ∀ z, z ≠ 0 → L' z ≠ 0 := fun z hz h => hL0 z hz (Complex.conjCLE.map_eq_zero_iff.1 h)
  have h2 := turns_onCircle_eq_one L'.continuous hL'0 (map_zero _)
    (L'.isOrientationPreservingAt_of_det_pos (by
      rw [hdet]
      exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 hneg) hL)) 0) hr
  have h3 : turns (onCircle L'.continuous hL'0 hr) = -turns (onCircle L.continuous hL0 hr) :=
    turns_conj fun u => rfl
  have h4 := turns_onCircle_eq_one hG h0 hG0 h hr
  omega

/-- Two maps that are homotopic near a point, without zeros of the differences from the value at the
point: if one preserves orientation there, so does the other. -/
theorem isOrientationPreservingAt_of_homotopy {F G : ℂ → ℂ} {x : ℂ} (hF : ContinuousAt F x)
    (hG : IsOrientationPreservingAt G x) {ε : ℝ} (hε : 0 < ε) (H : ℝ → ℂ → ℂ)
    (hH : ContinuousOn (fun p : ℝ × ℂ => H p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ (ball x ε \ {x})))
    (h0 : ∀ y ∈ ball x ε \ {x}, H 0 y = F y - F x)
    (h1 : ∀ y ∈ ball x ε \ {x}, H 1 y = G y - G x)
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ ball x ε \ {x}, H t y ≠ 0) :
    IsOrientationPreservingAt F x := by
  obtain ⟨-, δ, hδ, φ, ψ, hφ, hψ, hφψ⟩ := hG
  obtain ⟨φ', ψ', hφ', hψ', h'⟩ :=
    IsOrientationPreservingAt.exists_homotopic_of_le hφ hψ hφψ (min_le_right ε δ)
  have hsub : ball x (min ε δ) \ {x} ⊆ ball x ε \ {x} :=
    sdiff_subset_sdiff_left (ball_subset_ball (min_le_left ε δ))
  obtain ⟨f₀, f₁, hf₀, hf₁, hf⟩ := NonvanishingHomotopy.exists_homotopic
    (S := ball x (min ε δ) \ {x}) H (hH.mono (prod_mono_right hsub)) (fun y hy => h0 y (hsub hy))
    (fun y hy => h1 y (hsub hy)) fun t ht y hy => hne t ht y (hsub hy)
  have e : f₁ = φ' := ContinuousMap.ext fun y => Subtype.ext ((hf₁ y).trans (hφ' y).symm)
  exact ⟨hF, min ε δ, lt_min hε hδ, f₀, ψ', hf₀, hψ', hf.trans (e ▸ h')⟩

end Published2.PlaneTurns
