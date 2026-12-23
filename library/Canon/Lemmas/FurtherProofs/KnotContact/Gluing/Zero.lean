/-
The small solution of a quasilinear equation with added equations.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.QuasilinearMap
import Canon.Lemmas.FloerAnalysis.GLUB.SplicedSolution

/-!
# The small solution of a quasilinear equation

The equation is quasilinear and its values lie in a space `Y` onto which `π` projects, for instance
because finitely many unknowns are added as further components that have no equation of their own.
When the linearisation at zero, completed by the linear equations `ℓ`, is invertible and the defect
of zero is small, then for every small `y` there is exactly one solution with small values and with
`ℓ η = y`.  The size of the solutions is asked in the supremum alone.

## Main results

* `KnotContact.Gluing.approximatesLinearOn_op`: the equation is near its linearisation.
* `KnotContact.Gluing.exists_small_solution`: the small solution.
-/

open Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology

namespace KnotContact.Gluing

open FloerAnalysis

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- The equation, completed by linear ones, is near its linearisation at zero. -/
theorem approximatesLinearOn_op (J : GLUB.Jets μ p V W) (c : GLUB.Coefficients μ p V)
    (π : Lp V p μ →L[ℝ] Y) (hπ : ‖π‖ ≤ 1) (ℓ : W →L[ℝ] K) {C L m : ℝ} (hm : 0 < m)
    (hmr : m ≤ c.radius) (hC : c.bound ≤ C) (hL : ‖J.dt‖ ≤ L ∧ ‖J.val‖ ≤ L ∧ J.supConst ≤ L)
    (h0 : c.InBall J 0) (e : W ≃L[ℝ] Y × K) (he : ∀ w, e w = (π (c.deriv J h0 w), ℓ w)) :
    ApproximatesLinearOn (fun w => (π (c.op J w), ℓ w)) (e : W →L[ℝ] Y × K)
      (closedBall 0 (m / (1 + L))) (4 * C * (1 + L) * m).toNNReal := by
  obtain ⟨hL₁, hL₂, hL₃⟩ := hL
  have hS₀ := J.supConst_nonneg
  have hC₀ : 0 ≤ C := c.bound_nonneg.trans hC
  have hL₀ : 0 ≤ L := hS₀.trans hL₃
  set ρ : ℝ := m / (1 + L) with hρ
  have hρm : ρ * (1 + L) = m := div_mul_cancel₀ m (by positivity)
  have hv : ∀ x : W, ‖x‖ ≤ ρ → (∀ᵐ ω ∂μ, ‖J.val x ω‖ ≤ m) ∧ c.InBall J (0 + x) := fun x hx => by
    have h1 : ∀ᵐ ω ∂μ, ‖J.val x ω‖ ≤ m := by
      filter_upwards [J.ae_norm_val_le x] with ω hω
      refine hω.trans ((mul_le_mul (by linarith : J.supConst ≤ 1 + L) hx (norm_nonneg x)
        (by positivity)).trans ?_)
      rw [mul_comm, hρm]
    rw [zero_add]
    exact ⟨h1, h1.mono fun ω h => mem_closedBall_zero_iff.2 (h.trans hmr)⟩
  intro x hx x' hx'
  rw [mem_closedBall_zero_iff] at hx hx'
  rw [Real.coe_toNNReal _ (by positivity), ContinuousLinearEquiv.coe_coe, he]
  have h1 : (π (c.op J x), ℓ x) - (π (c.op J x'), ℓ x') - (π (c.deriv J h0 (x - x')), ℓ (x - x')) =
      (π (c.op J x - c.op J x' - c.deriv J h0 (x - x')), 0) := by
    simp only [Prod.mk_sub_mk, map_sub, sub_self]
  rw [h1, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
  refine ((π.le_of_opNorm_le hπ _).trans_eq (one_mul _)).trans ?_
  have h2 := c.norm_op_sub_sub_deriv_le J hm.le h0 (hv x hx).2 (hv x' hx').2 (hv x hx).1
    (hv x' hx').1
  rw [zero_add, zero_add, map_zero, norm_zero, mul_zero, zero_add] at h2
  refine h2.trans ?_
  gcongr ?_ * _
  have h₁ : J.supConst * ‖J.dt x'‖ ≤ m * ‖J.dt‖ :=
    calc J.supConst * ‖J.dt x'‖ ≤ (1 + L) * (‖J.dt‖ * ρ) := by
          gcongr
          · linarith
          · exact (J.dt.le_opNorm x').trans (mul_le_mul_of_nonneg_left hx' (norm_nonneg _))
      _ = m * ‖J.dt‖ := by rw [← hρm]; ring
  calc c.bound * (m * ‖J.dt‖ + m * ‖J.val‖ + J.supConst * ‖J.dt x'‖) ≤
        C * (4 * (1 + L) * m) := by
        gcongr
        nlinarith [mul_le_mul_of_nonneg_left hL₁ hm.le, mul_le_mul_of_nonneg_left hL₂ hm.le]
    _ = 4 * C * (1 + L) * m := by ring

/-- **The small solution.** -/
theorem exists_small_solution [CompleteSpace W] (J : GLUB.Jets μ p V W)
    (c : GLUB.Coefficients μ p V) (π : Lp V p μ →L[ℝ] Y) (hπ : ‖π‖ ≤ 1)
    (hker : ∀ w, c.InBall J w → π (c.op J w) = 0 → c.op J w = 0)
    (ℓ : W →L[ℝ] K) {C M L m : ℝ} (hm : 0 < m) (hmr : m ≤ c.radius) (hC : c.bound ≤ C)
    (hL : ‖J.dt‖ ≤ L ∧ ‖J.val‖ ≤ L ∧ J.supConst ≤ L) (h0 : c.InBall J 0)
    (e : W ≃L[ℝ] Y × K) (he : ∀ w, e w = (π (c.deriv J h0 w), ℓ w))
    (hM : ‖(e.symm : Y × K →L[ℝ] W)‖ ≤ M) (hsmall : 8 * M * C * (1 + L) * m ≤ 1) {y : K} {s : ℝ}
    (hop : ‖c.op J 0‖ ≤ s) (hy : ‖y‖ ≤ s) (hs : 2 * M * s * (1 + L) ≤ m) :
    ∃ η : W, ‖η‖ ≤ 2 * M * s ∧ (c.op J η = 0 ∧ ℓ η = y ∧ ∀ᵐ ω ∂μ, ‖J.val η ω‖ ≤ m) ∧
      ∀ ζ, c.op J ζ = 0 → ℓ ζ = y → (∀ᵐ ω ∂μ, ‖J.val ζ ω‖ ≤ m) → ζ = η := by
  obtain ⟨hL₁, hL₂, hL₃⟩ := hL
  have hS₀ := J.supConst_nonneg
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans hM
  have hC₀ : 0 ≤ C := c.bound_nonneg.trans hC
  have hL₀ : 0 ≤ L := hS₀.trans hL₃
  have hs₀ : 0 ≤ s := (norm_nonneg _).trans hy
  set B : ℝ := 2 * (1 + L) with hBd
  set ρ : ℝ := m / (1 + L) with hρ
  have hρm : ρ * (1 + L) = m := div_mul_cancel₀ m (by positivity)
  have hsρ : 2 * M * s ≤ ρ := (le_div_iff₀ (by positivity)).2 hs
  have hv : ∀ x : W, ‖x‖ ≤ ρ → ∀ᵐ ω ∂μ, ‖J.val x ω‖ ≤ m := fun x hx => by
    filter_upwards [J.ae_norm_val_le x] with ω hω
    refine hω.trans ((mul_le_mul (by linarith : J.supConst ≤ 1 + L) hx (norm_nonneg x)
      (by positivity)).trans ?_)
    rw [mul_comm, hρm]
  have hin : ∀ x : W, (∀ᵐ ω ∂μ, ‖J.val x ω‖ ≤ m) → c.InBall J x := fun x hx =>
    hx.mono fun ω h => mem_closedBall_zero_iff.2 (h.trans hmr)
  have hin' : ∀ x : W, (∀ᵐ ω ∂μ, ‖J.val x ω‖ ≤ m) → c.InBall J (0 + x) := fun x hx => by
    rw [zero_add]
    exact hin x hx
  have hπle : ∀ f, ‖π f‖ ≤ ‖f‖ := fun f =>
    (π.le_of_opNorm_le hπ f).trans_eq (one_mul _)
  have hlin : ‖J.dt‖ + (J.supConst * ‖J.dt 0‖ + ‖J.val‖) ≤ B := by
    rw [map_zero, norm_zero, mul_zero, zero_add]
    linarith
  set N : W → Y × K := fun w => (π (c.op J w), ℓ w - y) with hN
  have hapx : ApproximatesLinearOn N (e : W →L[ℝ] Y × K) (closedBall 0 ρ)
      (4 * C * (1 + L) * m).toNNReal := fun x hx x' hx' => by
    have h1 := approximatesLinearOn_op J c π hπ ℓ hm hmr hC ⟨hL₁, hL₂, hL₃⟩ h0 e he x hx x' hx'
    simpa only [hN, Prod.mk_sub_mk, sub_sub_sub_cancel_right] using h1
  have hMc : M * ((4 * C * (1 + L) * m).toNNReal : ℝ) ≤ 1 / 2 := by
    rw [Real.coe_toNNReal _ (by positivity)]
    linarith
  have hN0 : ‖N 0‖ ≤ s := by
    simp only [hN, map_zero, zero_sub, Prod.norm_mk, norm_neg]
    exact max_le ((hπle _).trans hop) hy
  have hsN : 2 * M * ‖N 0‖ ≤ 2 * M * s := mul_le_mul_of_nonneg_left hN0 (by positivity)
  obtain ⟨η, hη, hzero, huniq⟩ := GLUB.existsUnique_zero hapx hM hMc (hsN.trans hsρ)
  obtain ⟨hz₁, hz₂⟩ := Prod.mk_eq_zero.1 hzero
  have hηm := hv η (hη.trans (hsN.trans hsρ))
  refine ⟨η, hη.trans hsN, ⟨hker η (hin η hηm) hz₁, sub_eq_zero.1 hz₂, hηm⟩, fun ζ hζ hℓ hζm => ?_⟩
  have hNζ : N ζ = 0 := by simp [hN, hζ, hℓ]
  refine huniq ζ ((GLUB.norm_le_of_absorption (N := N) (δ := C * B * m) hM hNζ ?_ ?_).trans
    (hsN.trans hsρ)) hNζ
  · have h1 : N ζ - N 0 - e ζ = (π (c.op J ζ - c.op J 0 - c.deriv J h0 ζ), 0) := by
      rw [he]
      simp only [hN, Prod.mk_sub_mk, map_sub, map_zero, Prod.mk.injEq, true_and]
      abel
    rw [h1, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
    refine (hπle _).trans ?_
    have h2 := c.norm_op_add_sub_deriv_le J hm.le h0 (hin' ζ hζm) hζm
    rw [zero_add] at h2
    refine h2.trans ?_
    gcongr ?_ * _
    calc c.bound * (m * ‖J.dt‖ + m * (J.supConst * ‖J.dt 0‖ + ‖J.val‖)) ≤ C * (B * m) := by
          gcongr
          nlinarith [mul_le_mul_of_nonneg_left hlin hm.le]
      _ = C * B * m := by ring
  · rw [hBd]
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hM₀ hC₀) (by positivity : (0 : ℝ) ≤ 1 + L)) hm.le]

end KnotContact.Gluing
