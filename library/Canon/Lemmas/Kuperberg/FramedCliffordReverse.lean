/-
The framed Heegaard diagram of genus one of the 3-sphere with its upper circle run backwards.
-/
import Canon.Lemmas.Kuperberg.FramedClifford
import Canon.Lemmas.Kuperberg.CircleReverse
import Canon.Lemmas.Kuperberg.FramedParaboloid
import Canon.Lemmas.Manifold3.HeegaardReverse

/-!
# The genus one diagram of the 3-sphere with the upper circle reversed

Running a circle of a framed Heegaard diagram backwards changes its numbers: the total rotation
changes sign, the rotation at a point is measured from the other side of the base point, and the
twist starts where it ended. For the standard diagram of genus one of the 3-sphere on the
Clifford torus, framed by the turned quaternion frame, the code with the upper circle reversed has
the total rotations `1 / 2` (lower) and `-1 / 2` (upper), and its crossing has `n = 0`, `t = 0`.

## Main results

* `Kuperberg.IsCircleRotation.reverse`: rotation and twist along a circle run backwards.
* `Kuperberg.IsUpperCircle.reverse`: an upper circle run backwards is an upper circle, with the
  opposite total rotation.
* `Kuperberg.isFramedHeegaardCode_clifford_upper_inv`: the code of the genus one diagram of the
  3-sphere with the upper circle reversed.
-/

open scoped Manifold ContDiff Real Topology
open Set Filter Metric Module

namespace Kuperberg

section Reverse

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {h : M → ℝ} {c : Circle → M}
  {θ : ℝ} {ϑ ψ : ℝ → ℝ} {ψ₀ : ℝ}

/-- An angle of a plane vector stays an angle of it when an integer is added. -/
theorem IsAngle.add_int {x y a : ℝ} (h : IsAngle x y a) (n : ℤ) : IsAngle x y (a + n) := by
  have e : 2 * π * (a + n) = 2 * π * a + n * (2 * π) := by ring
  unfold IsAngle
  rw [e, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
  exact h

/-- If `ϑ` and `ψ` are the rotation and the twist of the framing along the circle `c`, with the
total rotation `θ`, a half-integer, then along the circle `z ↦ c z⁻¹`, which runs through the
same points in the opposite direction, the rotation is `s ↦ ϑ (2π - s) - θ`, with the total
rotation `-θ`, and the twist is `s ↦ ψ (2π - s)`, which starts where the twist of `c` ends; this
value must not be an integer. -/
theorem IsCircleRotation.reverse {f : M → ℝ} {σ : ℝ} {k : ℤ}
    (hc : IsCircleRotation F f c σ ϑ ψ θ ψ₀) (hk : θ + 1 / 2 = k)
    (hψ : ∀ z : ℤ, ψ₀ + σ * θ ≠ z) :
    IsCircleRotation F f (fun z => c z⁻¹) σ (fun s => ϑ (2 * π - s) - θ)
      (fun s => ψ (2 * π - s)) (-θ) (ψ₀ + σ * θ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -, h10, h11, h12⟩ := hc
  have hmaps : MapsTo (fun s : ℝ => 2 * π - s) (Ioo 0 (2 * π)) (Ioo 0 (2 * π)) := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hsub : Continuous fun s : ℝ => 2 * π - s := by fun_prop
  have t0 : Tendsto (fun s : ℝ => 2 * π - s) (𝓝[>] 0) (𝓝[<] (2 * π)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := (hsub.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : (0 : ℝ) < s := hs
      change 2 * π - s < 2 * π
      linarith
  have t1 : Tendsto (fun s : ℝ => 2 * π - s) (𝓝[<] (2 * π)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := (hsub.tendsto (2 * π)).mono_left (nhdsWithin_le_nhds (s := Iio (2 * π)))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : s < 2 * π := hs
      change 0 < 2 * π - s
      linarith
  have hpt : ∀ τ : ℝ, (fun z : Circle => c z⁻¹) (Circle.exp τ) = c (Circle.exp (2 * π - τ)) :=
    fun τ => by simp only [Manifold3.circle_exp_two_pi_sub]
  refine ⟨?_, ?_, ?_, fun τ hτ => ?_, ?_, ?_, ?_, ?_, hψ, ?_, ?_, ?_⟩
  · have e : (fun s : ℝ => (fun z : Circle => c z⁻¹) (Circle.exp s)) =
        (fun u : ℝ => c (Circle.exp u)) ∘ fun s : ℝ => 2 * π - s := by
      funext s
      simp only [Function.comp_apply, Manifold3.circle_exp_two_pi_sub]
    rw [e]
    exact h1.comp (contMDiff_iff_contDiff.2 (by fun_prop))
  · exact (h2.comp hsub.continuousOn hmaps).sub continuousOn_const
  · exact h3.comp hsub.continuousOn hmaps
  · obtain ⟨a1, a2⟩ := h4 (2 * π - τ) (hmaps hτ)
    rw [frameVelocity_inv (h1.mdifferentiableAt (by simp)), hpt τ]
    refine ⟨?_, a2⟩
    have b := (a1.neg_neg).add_int (-k)
    have e : ϑ (2 * π - τ) + 1 / 2 + ((-k : ℤ) : ℝ) = ϑ (2 * π - τ) - θ := by
      push_cast
      linarith
    rw [e] at b
    convert b using 1
    · simp
    · simp
      ring
  · have := (h6.comp t0).sub_const θ
    simpa using this
  · have := (h5.comp t1).sub_const θ
    simpa using this
  · exact h8.comp t0
  · have e : ψ₀ + σ * θ + σ * -θ = ψ₀ := by ring
    rw [e]
    exact h7.comp t1
  · change frameGradient F f (c (1 : Circle)⁻¹) 1 = 0
    rw [inv_one]
    exact h10
  · change frameGradient F f (c (1 : Circle)⁻¹) 2 = 0
    rw [inv_one]
    exact h11
  · change 0 < σ * frameGradient F f (c (1 : Circle)⁻¹) 0
    rw [inv_one]
    exact h12

/-- An upper circle of a framed diagram with the total rotation `θ`, run in the opposite
direction, is an upper circle with the total rotation `-θ` and the same base chart. Its twist
starts at `ψ₀ + θ`, where the twist of the circle ends; this value must not be an integer. -/
theorem IsUpperCircle.reverse [IsManifold I ∞ M] {o : Manifold.Orientation I M}
    (hc : IsUpperCircle o F h c θ ϑ ψ ψ₀) (hψ : ∀ z : ℤ, ψ₀ + θ ≠ z) :
    IsUpperCircle o F h (fun z => c z⁻¹) (-θ)
      (fun s => ϑ (2 * π - s) - θ) (fun s => ψ (2 * π - s)) (ψ₀ + θ) := by
  obtain ⟨hu, ⟨m, hm⟩, χ, hχ, hχ0⟩ := hc
  have h1 := hu.reverse (k := m + 1) (by rw [hm]; push_cast; ring) (by simpa using hψ)
  rw [one_mul] at h1
  refine ⟨h1, ⟨-m - 1, by rw [hm]; push_cast; ring⟩, χ, hχ, ?_⟩
  change χ 0 = c (1 : Circle)⁻¹
  rw [inv_one, hχ0]

end Reverse

/-! ### The diagram of the 3-sphere -/

/-- The standard Heegaard diagram of genus one of the 3-sphere with its upper circle run
backwards: the lower circle `u ↦ (u, -1) / √2` and the upper circle `u ↦ (-1, u⁻¹) / √2` on the
Clifford torus, framed by the turned quaternion frame. The lower circle has the total rotation
`1 / 2`, the upper circle has the total rotation `-1 / 2`, and the one crossing, now of sign
`-1`, has `n = 0` and `t = 0`. -/
theorem isFramedHeegaardCode_clifford_upper_inv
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
      α (fun j u => β j u⁻¹) (fun _ => (1 / 2, [(default : X)]))
      (fun _ => (-1 / 2, [(default : X)])) (fun _ => 0) (fun _ => 0) := by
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
  -- the upper circle, run backwards
  have hupper : ∀ j : Fin 1, IsUpperCircle (Manifold.sphereOrientation 3) cliffordFrame
      cliffordHeight (fun u => β j u⁻¹) (-1 / 2) (fun s => ϑu (2 * π - s) - 1 / 2)
      (fun s => ψu (2 * π - s)) (3 / 8 + 1 / 2) := fun j => by
    have hu : IsUpperCircle (Manifold.sphereOrientation 3) cliffordFrame cliffordHeight (β j)
        (1 / 2) ϑu ψu (3 / 8) :=
      ⟨isCircleRotation_cliffordUpper (hβ j) hϑu hψu hangu hu0 hu2 hψu0 hψu2,
        ⟨0, by norm_num⟩, _, isBaseChart_clifford_upper, by
          apply Subtype.ext
          rw [coe_turnedCliffordChart_zero, hβ, Circle.coe_one, Complex.one_re, Complex.one_im,
            zero_div]⟩
    have hr := hu.reverse fun z hz => by
      have h8 : (8 * z : ℤ) = 7 := by
        have h9 : (8 : ℝ) * z = 7 := by linarith
        exact_mod_cast h9
      omega
    rwa [show (-(1 / 2) : ℝ) = -1 / 2 by norm_num] at hr
  refine ⟨isFraming_cliffordFrame,
    (Manifold3.isHeegaardDiagram_clifford_sphere (Circle.exp π) (Circle.exp π) hα'
      hβ').symm.reverse_lower.symm,
    cliffordHeight, contMDiff_cliffordHeight, ?_, ?_, fun p hp => ?_,
    fun _ => ϑl, fun _ => ψl, fun _ s => ϑu (2 * π - s) - 1 / 2, fun _ s => ψu (2 * π - s),
    fun _ => -1 / 8, fun _ => 3 / 8 + 1 / 2,
    fun i => ⟨isCircleRotation_cliffordLower (hα i) hϑl hψl hangl hl0 hl2 hψl0 hψl2,
      ⟨0, by norm_num⟩, _, isBaseChart_clifford_lower, ?_⟩,
    hupper,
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
  · -- the base point of the lower circle
    apply Subtype.ext
    rw [coe_turnedCliffordChart_zero, hα, Circle.coe_one, Complex.one_re, Complex.one_im,
      zero_div]
  · -- the crossing is a point of both circles
    refine ⟨α 0 (Circle.exp π), ⟨⟨hπ, by linarith⟩, rfl⟩, ⟨hπ, by linarith⟩, ?_⟩
    change β 0 (Circle.exp π)⁻¹ = α 0 (Circle.exp π)
    rw [hinv, hcross]
  · -- the circles cross
    have hc := (Manifold3.isHeegaardCrossing_clifford_of_im_eq_zero _ _
      Manifold3.circle_exp_pi_im Manifold3.circle_exp_pi_im (hα' 0) (hβ' 0)).reverse_upper
    rw [hinv] at hc
    exact hc
  · -- perpendicular
    change inner ℝ (frameVelocity cliffordFrame (α 0) π)
      (frameVelocity cliffordFrame (fun u => β 0 u⁻¹) π) = 0
    rw [frameVelocity_inv ((contMDiff_cliffordUpper_exp (hβ 0)).mdifferentiableAt (by simp)),
      hππ, inner_neg_right, neg_eq_zero]
    unfold frameVelocity
    rw [inner_cliffordFrame_symm_of_eq hcross.symm, mvfderiv_coe_cliffordLower_exp (hα 0),
      mvfderiv_coe_cliffordUpper_exp (hβ 0)]
    simp [PiLp.inner_apply, Fin.sum_univ_four]
  · -- the integers of the crossing
    beta_reduce
    refine ⟨?_, fun z hz => ?_, ?_⟩
    · rw [hlπ, hππ, huπ]
      norm_num
    · rw [hψlπ] at hz
      have h8 : (2 * z : ℤ) = -1 := by
        have h9 : (2 : ℝ) * z = -1 := by linarith
        exact_mod_cast h9
      omega
    · rw [hψlπ, hππ, hψuπ]
      have e1 : ⌊-(-1 / 2 : ℝ)⌋ = 0 := by norm_num [Int.floor_eq_iff]
      have e2 : ⌊-(-1 / 8 : ℝ)⌋ = 0 := by norm_num [Int.floor_eq_iff]
      have e3 : ⌊-(1 / 2 : ℝ)⌋ = -1 := by norm_num [Int.floor_eq_iff]
      have e4 : ⌊-(3 / 8 + 1 / 2 : ℝ)⌋ = -1 := by norm_num [Int.floor_eq_iff]
      rw [e1, e2, e3, e4]
      norm_num
  · -- every common point is the crossing
    have huv' := (Manifold3.clifford_sphere_lower_eq_upper_iff (Circle.exp π) (Circle.exp π)
      (hα' i₀) (hβ' j₀) u v⁻¹).1 huv
    rw [huv'.1, Subsingleton.elim i₀ 0]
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
      rw [hpc, hα, Circle.coe_one, Complex.one_re, Complex.one_im, zero_div]
    · refine Or.inr (Or.inl ⟨0, Subtype.ext ?_⟩)
      change (p : EuclideanSpace ℝ (Fin 4)) = β 0 (1 : Circle)⁻¹
      rw [hpc, inv_one, hβ, Circle.coe_one, Complex.one_re, Complex.one_im, zero_div]
    · refine Or.inr (Or.inr ⟨!₂[1 / 2, 1 / 2, 0], hdisc _ (by norm_num), Subtype.ext ?_⟩)
      rw [hpc, coe_turnedCliffordChart_of_apply_two_eq_zero _ _ _ rfl]
      simp only [Matrix.cons_val]
      rw [z1.1, z1.2.1, z1.2.2.1, z1.2.2.2]
    · refine Or.inr (Or.inr ⟨!₂[-1 / 2, -1 / 2, 0], hdisc _ (by norm_num), Subtype.ext ?_⟩)
      rw [hpc, coe_turnedCliffordChart_of_apply_two_eq_zero _ _ _ rfl]
      simp only [Matrix.cons_val]
      rw [z2.1, z2.2.1, z2.2.2.1, z2.2.2.2]

end Kuperberg
