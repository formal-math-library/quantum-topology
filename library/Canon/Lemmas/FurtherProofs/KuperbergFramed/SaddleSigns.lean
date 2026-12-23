/-
Signs near the base point of a circle.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.CombingTurn

/-!
# Signs near the base point of a circle

At the base point of a circle on the Heegaard surface the first vector of the frame is normal to the
surface. This file compares directions near this point: the combing, the velocity of the circle, the
normal and the direction in which a function increases which vanishes on the circle.

## Main definitions

* `FurtherProofs.KuperbergFramed.raySlope m g`: the first coordinate vector against `g`, in the
  plane orthogonal to `m`.
* `FurtherProofs.KuperbergFramed.halfArc ρ ε θ`: the points of a half circle about zero.

## Main results

* `FurtherProofs.KuperbergFramed.im_raySlope_ne_zero`: when the slope avoids the positive half
  axis.
* `FurtherProofs.KuperbergFramed.saddle_signs`: the signs at the base point.
-/

open Set Filter Kuperberg Manifold
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- The projection of the first coordinate vector to the plane orthogonal to the unit vector `m`,
seen from the projection of the vector `g`, as a complex number. -/
def raySlope (m g : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ⟨g 0 * (m 1 ^ 2 + m 2 ^ 2) - m 0 * (m 1 * g 1 + m 2 * g 2), m 1 * g 2 - m 2 * g 1⟩

/-- The slope is continuous. -/
theorem continuous_raySlope :
    Continuous fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => raySlope q.1 q.2 :=
  continuous_complex_mk (by fun_prop) (by fun_prop)

/-- The determinant of three vectors. -/
def tripleDet (u v w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) + u 1 * (v 2 * w 0 - v 0 * w 2) + u 2 * (v 0 * w 1 - v 1 * w 0)

/-- The determinant is continuous. -/
theorem continuous_tripleDet : Continuous fun q : EuclideanSpace ℝ (Fin 3) ×
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => tripleDet q.1 q.2.1 q.2.2 := by
  unfold tripleDet
  fun_prop

/-- The slope does not lie on the positive half axis if the first coordinate vector is not in the
angle between `u` and `g`. -/
theorem im_raySlope_ne_zero {σ : ℝ} {u g : EuclideanSpace ℝ (Fin 3)} (hσ : σ = 1 ∨ σ = -1)
    (hu : u ≠ 0) (hD : 0 < σ * ((‖u‖⁻¹ • u) 0 * (g 1 ^ 2 + g 2 ^ 2) -
      g 0 * ((‖u‖⁻¹ • u) 1 * g 1 + (‖u‖⁻¹ • u) 2 * g 2)))
    (hcone : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a * σ) • u + b • g ≠ EuclideanSpace.single 0 1)
    (hre : 0 ≤ (raySlope (‖u‖⁻¹ • u) g).re) : (raySlope (‖u‖⁻¹ • u) g).im ≠ 0 := by
  intro him
  set m := ‖u‖⁻¹ • u with hm
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hu' : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  have hum : ∀ i, u i = ‖u‖ * m i := fun i => by
    rw [hm, PiLp.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hu']
  simp only [raySlope] at hre him
  set D := σ * (m 0 * (g 1 ^ 2 + g 2 ^ 2) - g 0 * (m 1 * g 1 + m 2 * g 2)) with hDdef
  have hq : 0 ≤ -(σ * (m 1 * g 1 + m 2 * g 2)) := by
    refine nonneg_of_mul_nonneg_left (b := D) ?_ hD
    have h1 := mul_nonneg hre (add_nonneg (sq_nonneg (g 1)) (sq_nonneg (g 2)))
    refine h1.trans_eq ?_
    rw [hDdef]
    linear_combination g 0 * (m 1 * g 2 - m 2 * g 1) * him + (m 1 * g 1 + m 2 * g 2) *
      (m 0 * (g 1 ^ 2 + g 2 ^ 2) - g 0 * (m 1 * g 1 + m 2 * g 2)) * hσ2
  refine hcone ((g 1 ^ 2 + g 2 ^ 2) / (D * ‖u‖)) (-(σ * (m 1 * g 1 + m 2 * g 2)) / D)
    (by positivity) (div_nonneg hq hD.le) ?_
  have h1 : ∀ i, ((((g 1 ^ 2 + g 2 ^ 2) / (D * ‖u‖)) * σ) • u +
      (-(σ * (m 1 * g 1 + m 2 * g 2)) / D) • g) i =
        σ * ((g 1 ^ 2 + g 2 ^ 2) * m i - (m 1 * g 1 + m 2 * g 2) * g i) / D := fun i => by
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, hum i]
    field_simp
    ring
  ext i
  rw [h1]
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.single_apply, if_true]
    rw [div_eq_one_iff_eq hD.ne', hDdef]
    ring
  · have h2 : (g 1 ^ 2 + g 2 ^ 2) * m 1 - (m 1 * g 1 + m 2 * g 2) * g 1 = 0 := by
      linear_combination g 2 * him
    simp [h2]
  · have h2 : (g 1 ^ 2 + g 2 ^ 2) * m 2 - (m 1 * g 1 + m 2 * g 2) * g 2 = 0 := by
      linear_combination -g 1 * him
    simp [h2]

/-- The product of the slope with a tangent vector seen from the combing. -/
theorem im_mul_raySlope {V n g : EuclideanSpace ℝ (Fin 3)}
    (hV : V 0 * n 0 + V 1 * n 1 + V 2 * n 2 = 0) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    ((⟨V 0, V 1 * n 2 - V 2 * n 1⟩ : ℂ) * raySlope n g).im =
      (n 1 ^ 2 + n 2 ^ 2) * tripleDet V n g := by
  simp only [Complex.mul_im, raySlope, tripleDet]
  linear_combination -V 0 * (n 1 * g 2 - n 2 * g 1) * hn + n 0 * (n 1 * g 2 - n 2 * g 1) * hV

/-- The slope for a tangent vector which is orthogonal to `g`. -/
theorem im_raySlope_mul {V n g : EuclideanSpace ℝ (Fin 3)}
    (hV : V 0 * n 0 + V 1 * n 1 + V 2 * n 2 = 0) (hg : V 0 * g 0 + V 1 * g 1 + V 2 * g 2 = 0) :
    (raySlope n g).im * (V 0 ^ 2 + V 1 ^ 2 + V 2 ^ 2) = tripleDet V n g * V 0 := by
  simp only [raySlope, tripleDet]
  linear_combination (V 2 * n 1 - V 1 * n 2) * hg + (V 1 * g 2 - V 2 * g 1) * hV

/-- The signs at the base point: `V` and `W` span the surface, `N` is its normal, and the curve
`g = 0` has the direction `V`. -/
theorem saddle_signs {V W N g Y : EuclideanSpace ℝ (Fin 3)} (h1 : N 1 = 0) (h2 : N 2 = 0)
    (hV : ∑ i, V i * N i = 0) (hW : ∑ i, W i * N i = 0) (hY : ∑ i, Y i * N i = 0)
    (hVg : ∑ i, V i * g i = 0) (hYg : ∑ i, Y i * g i ≠ 0)
    (hpos : 0 < N 0 * (V 1 * W 2 - V 2 * W 1)) :
    0 < g 1 ^ 2 + g 2 ^ 2 ∧ ∑ i, W i * g i ≠ 0 ∧ ∀ ε s : ℝ, 0 < ε * s * ∑ i, W i * g i →
      ε * tripleDet V N (s • g) < 0 := by
  have hN : N 0 ≠ 0 := left_ne_zero_of_mul hpos.ne'
  rw [Fin.sum_univ_three] at *
  rw [h1, h2, mul_zero, mul_zero, add_zero, add_zero] at hV hW hY
  have hV0 := (mul_eq_zero.1 hV).resolve_right hN
  have hW0 := (mul_eq_zero.1 hW).resolve_right hN
  have hY0 := (mul_eq_zero.1 hY).resolve_right hN
  rw [hV0, zero_mul, zero_add] at hVg
  rw [hY0, zero_mul, zero_add] at hYg
  rw [hW0, zero_mul, zero_add]
  have hdet : V 1 * W 2 - V 2 * W 1 ≠ 0 := right_ne_zero_of_mul hpos.ne'
  have hVV : 0 < V 1 ^ 2 + V 2 ^ 2 := by
    by_contra! h3
    have h4 : V 1 = 0 := by nlinarith [sq_nonneg (V 1), sq_nonneg (V 2)]
    have h5 : V 2 = 0 := by nlinarith [sq_nonneg (V 1), sq_nonneg (V 2)]
    exact hdet (by rw [h4, h5]; ring)
  have hgg : 0 < g 1 ^ 2 + g 2 ^ 2 := by
    by_contra! h3
    have h4 : g 1 = 0 := by nlinarith [sq_nonneg (g 1), sq_nonneg (g 2)]
    have h5 : g 2 = 0 := by nlinarith [sq_nonneg (g 1), sq_nonneg (g 2)]
    exact hYg (by rw [h4, h5]; ring)
  refine ⟨hgg, fun h3 => ?_, fun ε s hs => ?_⟩
  · have h4 : g 1 = 0 := (mul_eq_zero.1 (show (V 1 * W 2 - V 2 * W 1) * g 1 = 0 by
      linear_combination W 2 * hVg - V 2 * h3)).resolve_left hdet
    have h5 : g 2 = 0 := (mul_eq_zero.1 (show (V 1 * W 2 - V 2 * W 1) * g 2 = 0 by
      linear_combination V 1 * h3 - W 1 * hVg)).resolve_left hdet
    rw [h4, h5] at hgg
    norm_num at hgg
  · refine neg_of_mul_neg_left (b := N 0 * (V 1 * W 2 - V 2 * W 1)) ?_ hpos.le
    have h4 : ε * tripleDet V N (s • g) * (N 0 * (V 1 * W 2 - V 2 * W 1)) =
        -(N 0 ^ 2 * (V 1 ^ 2 + V 2 ^ 2) * (ε * s * (W 1 * g 1 + W 2 * g 2))) := by
      simp only [tripleDet, PiLp.smul_apply, smul_eq_mul, h1, h2, hV0]
      linear_combination ε * s * N 0 ^ 2 * (V 2 * W 2 + V 1 * W 1) * hVg
    rw [h4]
    exact neg_neg_of_pos (mul_pos (mul_pos (by positivity) hVV) hs)

/-- The point at the part `θ` of a half circle of radius `ρ` about zero, from the right to the left,
through the upper or the lower half plane. -/
def halfArc (ρ ε θ : ℝ) : ℂ := ρ * Complex.exp ((ε * π * θ : ℝ) * Complex.I)

/-- The half circles depend continuously on the radius. -/
theorem continuous_halfArc (ε : ℝ) : Continuous fun q : ℝ × ℝ => halfArc q.1 ε q.2 := by
  unfold halfArc
  fun_prop

/-- A half circle starts on the right. -/
theorem halfArc_zero (ρ ε : ℝ) : halfArc ρ ε 0 = ρ := by simp [halfArc]

/-- A half circle ends on the left. -/
theorem halfArc_one {ρ ε : ℝ} (hε : ε = 1 ∨ ε = -1) : halfArc ρ ε 1 = (-ρ : ℝ) := by
  rcases hε with rfl | rfl
  · simp [halfArc, Complex.exp_pi_mul_I]
  · have h1 : Complex.exp (-(π * Complex.I)) = -1 := by
      rw [Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    simp [halfArc, h1]

/-- The points of a half circle have the distance `ρ` from zero. -/
theorem norm_halfArc (ρ ε θ : ℝ) : ‖halfArc ρ ε θ‖ = |ρ| := by
  rw [halfArc, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

/-- The half circle lies in its half plane. -/
theorem mul_im_halfArc_nonneg {ρ ε θ : ℝ} (hε : ε = 1 ∨ ε = -1) (hρ : 0 ≤ ρ)
    (hθ : θ ∈ Icc (0 : ℝ) 1) : 0 ≤ ε * (halfArc ρ ε θ).im := by
  have h1 : 0 ≤ Real.sin (π * θ) := Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le hθ.1) (mul_le_of_le_one_right Real.pi_pos.le hθ.2)
  rw [halfArc, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  rcases hε with rfl | rfl
  · rw [one_mul, one_mul]
    exact mul_nonneg hρ h1
  · rw [show -1 * π * θ = -(π * θ) by ring, Real.sin_neg]
    nlinarith

/-- What holds near zero holds on small half circles. -/
theorem eventually_halfArc {A : ℂ → Prop} (hA : ∀ᶠ z in 𝓝 0, A z) (ε : ℝ) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ θ, A (halfArc ρ ε θ) := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 hA
  filter_upwards [Ioo_mem_nhdsGT hr] with ρ hρ θ
  refine h ?_
  rw [dist_zero_right, norm_halfArc, abs_of_pos hρ.1]
  exact hρ.2

/-- What holds near zero holds on small half circles, in a product with short intervals. -/
theorem eventually_halfArc_prod {A : ℂ × ℝ → Prop} (hA : ∀ᶠ q in 𝓝 0, A q) (ε : ℝ) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ θ l, |l| ≤ ρ → A (halfArc ρ ε θ, l) := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 hA
  filter_upwards [Ioo_mem_nhdsGT hr] with ρ hρ θ l hl
  refine h ?_
  rw [dist_zero_right, Prod.norm_def, norm_halfArc, abs_of_pos hρ.1, Real.norm_eq_abs]
  exact max_lt hρ.2 (hl.trans_lt hρ.2)

/-- A function of the plane which vanishes on the real axis has one sign on either side near zero.
-/
theorem eventually_nonneg_of_forall_real {f : ℂ → ℝ} {L : ℂ →L[ℝ] ℝ} (hf : HasStrictFDerivAt f L 0)
    (h0 : ∀ᶠ x : ℝ in 𝓝 0, f x = 0) {ε s : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hs : 0 < ε * s * L Complex.I) : ∀ᶠ z : ℂ in 𝓝 0, 0 ≤ ε * z.im → 0 ≤ s * f z := by
  have hL : L Complex.I ≠ 0 := right_ne_zero_of_mul hs.ne'
  have hre : Tendsto (fun z : ℂ => (z, ((z.re : ℝ) : ℂ))) (𝓝 0) (𝓝 (0, 0)) := by
    have h1 : Continuous fun z : ℂ => (z, ((z.re : ℝ) : ℂ)) := by fun_prop
    simpa using h1.tendsto 0
  filter_upwards [hre.eventually (hf.isLittleO.def (half_pos (abs_pos.2 hL))),
    (Complex.continuous_re.tendsto 0).eventually h0] with z hz hz0 hzε
  have h1 : z - z.re = z.im • Complex.I := by
    apply Complex.ext <;> simp
  have h2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  rw [hz0, sub_zero, h1, map_smul, norm_smul, Complex.norm_I, mul_one, smul_eq_mul,
    Real.norm_eq_abs, Real.norm_eq_abs] at hz
  have h3 : |s * (f z - z.im * L Complex.I)| ≤ |s * (z.im * L Complex.I)| / 2 := by
    rw [abs_mul, abs_mul, abs_mul]
    nlinarith [abs_nonneg s]
  have h4 : 0 ≤ s * (z.im * L Complex.I) := by
    have h5 : s * (z.im * L Complex.I) = ε * s * L Complex.I * (ε * z.im) := by
      linear_combination -s * z.im * L Complex.I * h2
    rw [h5]
    exact mul_nonneg hs.le hzε
  rw [abs_of_nonneg h4] at h3
  linarith [neg_le_of_abs_le h3]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- The chain rule in a frame. -/
theorem fderiv_comp_eq_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : E → M}
    {k : M → ℝ} {z : E} (hk : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) k (G z))
    (hG : MDifferentiableAt 𝓘(ℝ, E) (𝓡 3) G z) (w : E) :
    fderiv ℝ (k ∘ G) z w = ∑ i, frameImage F G w z i * frameGradient F k (G z) i := by
  have h1 := mfderiv_comp z hk hG
  rw [mfderiv_eq_fderiv] at h1
  exact (congrArg (fun L : E →L[ℝ] ℝ => L w) h1).trans (mfderiv_eq_sum_frameGradient F k (G z) _)

end FurtherProofs.KuperbergFramed

end
