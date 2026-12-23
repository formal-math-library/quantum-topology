/-
The framed Heegaard diagram of genus one of the 3-sphere with its lower circle run backwards.
-/
import Canon.Lemmas.Kuperberg.FramedCliffordReverse

/-!
# The genus one diagram of the 3-sphere with the lower circle reversed

For the standard diagram of genus one of the 3-sphere on the Clifford torus, framed by the turned
quaternion frame, the code with the lower circle run backwards has the total rotations `-1 / 2`
(lower) and `1 / 2` (upper), and its crossing has `n = -2`, `t = 0`.

## Main results

* `Kuperberg.IsLowerCircle.reverse`: a lower circle run backwards is a lower circle, with the
  opposite total rotation.
* `Kuperberg.isFramedHeegaardCode_clifford_lower_inv`: the code of the genus one diagram of the
  3-sphere with the lower circle reversed.
-/

open scoped Manifold ContDiff Real Topology
open Set Filter Metric Module

namespace Kuperberg

section Reverse

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {h : M → ℝ} {c : Circle → M}
  {θ : ℝ} {ϑ ψ : ℝ → ℝ} {ψ₀ : ℝ}

/-- A lower circle of a framed diagram with the total rotation `θ`, run in the opposite
direction, is a lower circle with the total rotation `-θ` and the same base chart. Its twist
starts at `ψ₀ - θ`, where the twist of the circle ends; this value must not be an integer. -/
theorem IsLowerCircle.reverse [IsManifold I ∞ M] {o : Manifold.Orientation I M}
    (hc : IsLowerCircle o F h c θ ϑ ψ ψ₀) (hψ : ∀ z : ℤ, ψ₀ - θ ≠ z) :
    IsLowerCircle o F h (fun z => c z⁻¹) (-θ)
      (fun s => ϑ (2 * π - s) - θ) (fun s => ψ (2 * π - s)) (ψ₀ - θ) := by
  obtain ⟨hu, ⟨m, hm⟩, χ, hχ, hχ0⟩ := hc
  have e : ψ₀ + -1 * θ = ψ₀ - θ := by ring
  have h1 := hu.reverse (k := m + 1) (by rw [hm]; push_cast; ring)
    (fun z => by rw [e]; exact hψ z)
  rw [e] at h1
  refine ⟨h1, ⟨-m - 1, by rw [hm]; push_cast; ring⟩, χ, hχ, ?_⟩
  change χ 0 = c (1 : Circle)⁻¹
  rw [inv_one, hχ0]

end Reverse

/-! ### The diagram of the 3-sphere -/

/-- The standard Heegaard diagram of genus one of the 3-sphere with its lower circle run
backwards: the lower circle `u ↦ (u⁻¹, -1) / √2` and the upper circle `u ↦ (-1, u) / √2` on the
Clifford torus, framed by the turned quaternion frame. The lower circle has the total rotation
`-1 / 2`, the upper circle has the total rotation `1 / 2`, and the one crossing, now of sign
`-1`, has `n = -2` and `t = 0`. -/
theorem isFramedHeegaardCode_clifford_lower_inv
    {α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hα : ∀ i u, (α i u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -1 / √2, 0])
    (hβ : ∀ j u, (β j u : EuclideanSpace ℝ (Fin 4)) =
      !₂[-1 / √2, 0, (u : ℂ).re / √2, (u : ℂ).im / √2]) {X : Type*} [Unique X] :
    IsFramedHeegaardCode (Manifold.sphereOrientation 3) cliffordFrame
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
      (fun i u => α i u⁻¹) β (fun _ => (-1 / 2, [(default : X)]))
      (fun _ => (1 / 2, [(default : X)])) (fun _ => -2) (fun _ => 0) := by
  have hα' : ∀ i u, (α i u : EuclideanSpace ℝ (Fin 4)) = !₂[(u : ℂ).re / √2, (u : ℂ).im / √2,
      (Circle.exp π : ℂ).re / √2, (Circle.exp π : ℂ).im / √2] := fun i u => by
    rw [hα, Manifold3.circle_exp_pi_re, Manifold3.circle_exp_pi_im, zero_div]
  have hβ' : ∀ j u, (β j u : EuclideanSpace ℝ (Fin 4)) = !₂[(Circle.exp π : ℂ).re / √2,
      (Circle.exp π : ℂ).im / √2, (u : ℂ).re / √2, (u : ℂ).im / √2] := fun j u => by
    rw [hβ, Manifold3.circle_exp_pi_re, Manifold3.circle_exp_pi_im, zero_div]
  have hπ := Real.pi_pos
  have h3 : (√2 : ℝ) ≠ 0 := by positivity
  have hππ : 2 * π - π = π := by ring
  have hinv : (Circle.exp π)⁻¹ = Circle.exp π := by
    rw [← Manifold3.circle_exp_two_pi_sub, hππ]
  obtain ⟨ϑl, ψl, hϑl, hψl, hangl, hl0, hlπ, hl2, hψl0, hψlπ, hψl2⟩ := exists_cliffordLowerAngles
  obtain ⟨ϑu, ψu, hϑu, hψu, hangu, hu0, huπ, hu2, hψu0, hψuπ, hψu2⟩ := exists_cliffordUpperAngles
  -- the crossing point
  have hcross : β 0 (Circle.exp π) = α 0 (Circle.exp π) := by
    apply Subtype.ext
    rw [hα, hβ, Manifold3.circle_exp_pi_re, Manifold3.circle_exp_pi_im, zero_div]
  -- the lower circle, run backwards
  have hlower : ∀ i : Fin 1, IsLowerCircle (Manifold.sphereOrientation 3) cliffordFrame
      cliffordHeight (fun u => α i u⁻¹) (-1 / 2) (fun s => ϑl (2 * π - s) - 1 / 2)
      (fun s => ψl (2 * π - s)) (-1 / 8 - 1 / 2) := fun i => by
    have hl : IsLowerCircle (Manifold.sphereOrientation 3) cliffordFrame cliffordHeight (α i)
        (1 / 2) ϑl ψl (-1 / 8) :=
      ⟨isCircleRotation_cliffordLower (hα i) hϑl hψl hangl hl0 hl2 hψl0 hψl2,
        ⟨0, by norm_num⟩, _, isBaseChart_clifford_lower, by
          apply Subtype.ext
          rw [coe_turnedCliffordChart_zero, hα, Circle.coe_one, Complex.one_re, Complex.one_im,
            zero_div]⟩
    have hr := hl.reverse fun z hz => by
      have h8 : (8 * z : ℤ) = -5 := by
        have h9 : (8 : ℝ) * z = -5 := by linarith
        exact_mod_cast h9
      omega
    rwa [show (-(1 / 2) : ℝ) = -1 / 2 by norm_num] at hr
  refine ⟨isFraming_cliffordFrame,
    (Manifold3.isHeegaardDiagram_clifford_sphere (Circle.exp π) (Circle.exp π) hα'
      hβ').reverse_lower,
    cliffordHeight, contMDiff_cliffordHeight, ?_, ?_, fun p hp => ?_,
    fun _ s => ϑl (2 * π - s) - 1 / 2, fun _ s => ψl (2 * π - s), fun _ => ϑu, fun _ => ψu,
    fun _ => -1 / 8 - 1 / 2, fun _ => 3 / 8,
    hlower,
    fun j => ⟨isCircleRotation_cliffordUpper (hβ j) hϑu hψu hangu hu0 hu2 hψu0 hψu2,
      ⟨0, by norm_num⟩, _, isBaseChart_clifford_upper, ?_⟩,
    ⟨fun _ => -1, fun _ => 0, fun _ => 0, fun _ => π, fun _ => π, fun _ => ⟨?_, ?_, ?_, ?_⟩,
      fun _ _ _ => Subsingleton.elim _ _, fun i₀ j₀ u v huv => ⟨default, ?_⟩,
      fun i₀ => ⟨List.pairwise_singleton _ _, fun x => ?_⟩,
      fun j₀ => ⟨List.pairwise_singleton _ _, fun x => ?_⟩⟩,
    _, isIndexTwoChart_clifford, fun v hv i z => ⟨fun he => ?_, fun he => ?_⟩,
    fun p hp hz => ?_⟩
  · -- the lower handlebody
    ext p
    simp only [mem_ofPred_eq, cliffordHeight]
    constructor <;> intro h <;> linarith
  · -- the upper handlebody
    ext p
    simp only [mem_ofPred_eq, cliffordHeight]
    constructor <;> intro h <;> linarith
  · -- regularity
    by_contra hcon
    have hcon' : ∀ i : Fin 3,
        frameGradient (I := 𝓡 3) cliffordFrame cliffordHeight p i = 0 :=
      fun i => by_contra fun hi => hcon ⟨i, hi⟩
    have hsum := sum_frameGradient_cliffordFrame_sq p hp
    simp [hcon'] at hsum
  · -- the base point of the upper circle
    apply Subtype.ext
    rw [coe_turnedCliffordChart_zero, hβ, Circle.coe_one, Complex.one_re, Complex.one_im,
      zero_div]
  · -- the crossing is a point of both circles
    refine ⟨β 0 (Circle.exp π), ⟨⟨hπ, by linarith⟩, ?_⟩, ⟨hπ, by linarith⟩, rfl⟩
    change α 0 (Circle.exp π)⁻¹ = β 0 (Circle.exp π)
    rw [hinv, hcross]
  · -- the circles cross
    have hc := (Manifold3.isHeegaardCrossing_clifford_of_im_eq_zero _ _
      Manifold3.circle_exp_pi_im Manifold3.circle_exp_pi_im (hα' 0) (hβ' 0)).reverse_lower
    rw [hinv] at hc
    exact hc
  · -- perpendicular
    change inner ℝ (frameVelocity cliffordFrame (fun u => α 0 u⁻¹) π)
      (frameVelocity cliffordFrame (β 0) π) = 0
    rw [frameVelocity_inv ((contMDiff_cliffordLower_exp (hα 0)).mdifferentiableAt (by simp)),
      hππ, inner_neg_left, neg_eq_zero]
    unfold frameVelocity
    rw [inner_cliffordFrame_symm_of_eq hcross.symm, mvfderiv_coe_cliffordLower_exp (hα 0),
      mvfderiv_coe_cliffordUpper_exp (hβ 0)]
    simp [PiLp.inner_apply, Fin.sum_univ_four]
  · -- the integers of the crossing
    beta_reduce
    refine ⟨?_, fun z hz => ?_, ?_⟩
    · rw [hππ, hlπ, huπ]
      norm_num
    · rw [hππ, hψlπ] at hz
      have h8 : (2 * z : ℤ) = -1 := by
        have h9 : (2 : ℝ) * z = -1 := by linarith
        exact_mod_cast h9
      omega
    · rw [hππ, hψlπ, hψuπ]
      have e1 : ⌊-(-1 / 2 : ℝ)⌋ = 0 := by norm_num [Int.floor_eq_iff]
      have e2 : ⌊-(-1 / 8 - 1 / 2 : ℝ)⌋ = 0 := by norm_num [Int.floor_eq_iff]
      have e3 : ⌊-(1 / 2 : ℝ)⌋ = -1 := by norm_num [Int.floor_eq_iff]
      have e4 : ⌊-(3 / 8 : ℝ)⌋ = -1 := by norm_num [Int.floor_eq_iff]
      rw [e1, e2, e3, e4]
      norm_num
  · -- every common point is the crossing
    have huv' := (Manifold3.clifford_sphere_lower_eq_upper_iff (Circle.exp π) (Circle.exp π)
      (hα' i₀) (hβ' j₀) u⁻¹ v).1 huv
    change α 0 (Circle.exp π)⁻¹ = α i₀ u⁻¹
    rw [hinv, huv'.1, Subsingleton.elim i₀ 0]
  · simp [Subsingleton.elim i₀ 0, Subsingleton.elim x default]
  · simp [Subsingleton.elim j₀ 0, Subsingleton.elim x default]
  · -- the disc is off the lower circle
    have h1 := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (x : EuclideanSpace ℝ (Fin 4)) 2) he
    have h2 := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (x : EuclideanSpace ℝ (Fin 4)) 3) he
    simp only [coe_turnedCliffordChart_of_apply_two_eq_zero _ _ _ hv.1, hα] at h1 h2
    have h1' : cliffCos 0 1 (2 / 3) (v 1) = -1 := by
      have := h1
      simp only [Matrix.cons_val] at this
      field_simp at this
      linarith
    have h2' : cliffSin 0 1 (2 / 3) (v 1) = 0 := by
      have := h2
      simp only [Matrix.cons_val] at this
      field_simp at this
      linarith
    have hv1 : v 1 ^ 2 ≤ 1 := by
      nlinarith [sq_add_sq_le_one_of_mem_unitDisc hv, sq_nonneg (v 0)]
    exact (cliff_two_chart_off_circles hv1).1 ⟨h1', h2'⟩
  · -- the disc is off the upper circle
    have h1 := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (x : EuclideanSpace ℝ (Fin 4)) 0) he
    have h2 := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (x : EuclideanSpace ℝ (Fin 4)) 1) he
    simp only [coe_turnedCliffordChart_of_apply_two_eq_zero _ _ _ hv.1, hβ] at h1 h2
    have h1' : cliffCos 0 (-1) (2 / 3) (v 0) = -1 := by
      have := h1
      simp only [Matrix.cons_val] at this
      field_simp at this
      linarith
    have h2' : cliffSin 0 (-1) (2 / 3) (v 0) = 0 := by
      have := h2
      simp only [Matrix.cons_val] at this
      field_simp at this
      linarith
    have hv0 : v 0 ^ 2 ≤ 1 := by
      nlinarith [sq_add_sq_le_one_of_mem_unitDisc hv, sq_nonneg (v 1)]
    exact (cliff_two_chart_off_circles hv0).2 ⟨h1', h2'⟩
  · -- the zeros of the combing
    obtain ⟨cA, sA, cB, sB, hA, hB, hpc⟩ := exists_cliffordTorus_coords p hp
    rw [isCombingZero_cliffordFrame_torus_iff hA hB hpc] at hz
    have hdisc : ∀ a : ℝ, a ^ 2 = 1 / 4 →
        (!₂[a, a, 0] : EuclideanSpace ℝ (Fin 3)) ∈ unitDisc := by
      intro a ha
      refine ⟨rfl, ?_⟩
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      refine Real.sqrt_le_iff.2 ⟨zero_le_one, ?_⟩
      simp only [Matrix.cons_val]
      linarith
    obtain ⟨z1, z2⟩ := cliff_zero_two_chart
    rcases cliff_zero_cases hA hB hz.1 hz.2 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · refine Or.inl ⟨0, Subtype.ext ?_⟩
      change (p : EuclideanSpace ℝ (Fin 4)) = α 0 (1 : Circle)⁻¹
      rw [hpc, inv_one, hα, Circle.coe_one, Complex.one_re, Complex.one_im, zero_div]
    · refine Or.inr (Or.inl ⟨0, Subtype.ext ?_⟩)
      rw [hpc, hβ, Circle.coe_one, Complex.one_re, Complex.one_im, zero_div]
    · refine Or.inr (Or.inr ⟨!₂[1 / 2, 1 / 2, 0], hdisc _ (by norm_num), Subtype.ext ?_⟩)
      rw [hpc, coe_turnedCliffordChart_of_apply_two_eq_zero _ _ _ rfl]
      simp only [Matrix.cons_val]
      rw [z1.1, z1.2.1, z1.2.2.1, z1.2.2.2]
    · refine Or.inr (Or.inr ⟨!₂[-1 / 2, -1 / 2, 0], hdisc _ (by norm_num), Subtype.ext ?_⟩)
      rw [hpc, coe_turnedCliffordChart_of_apply_two_eq_zero _ _ _ rfl]
      simp only [Matrix.cons_val]
      rw [z2.1, z2.2.1, z2.2.2.1, z2.2.2.2]

end Kuperberg
