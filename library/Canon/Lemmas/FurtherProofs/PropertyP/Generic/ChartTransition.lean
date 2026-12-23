/-
Regular zeros of a family of equations, seen in different local coordinates.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Changes of local coordinates of the zeros

Let the zeros of a map `F` near a regular one be carried to zeros of a map `F'` near the origin, so
that the parameter does not change and the distances grow at most by a factor.  Then the zero of
`F'` at the origin is regular as well.  Nothing is known about the change of coordinates beyond
this, so it can be given by a choice of gauge transformations.

## Main results

* `FurtherProofs.PropertyP.exists_zeros_near`: zeros for all parameters near a regular one.
* `FurtherProofs.PropertyP.surjective_of_transition`: the theorem.
-/

open Set Filter Topology Function Metric

namespace FurtherProofs.PropertyP

variable {X P Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [CompleteSpace Z]

/-- **Zeros for the parameters near a regular zero**, at a distance at most proportional to that of
the parameters. -/
theorem exists_zeros_near {F : X × P → Z} {D : X × P →L[ℝ] Z} {x : X} {p : P}
    (hF : HasStrictFDerivAt F D (x, p)) (h0 : F (x, p) = 0) (hD : Surjective (D ∘L .inl ℝ X P)) :
    ∃ C, ∀ᶠ p' in 𝓝 p, ∃ x', F (x', p') = 0 ∧ ‖x' - x‖ ≤ C * ‖p' - p‖ := by
  set R := (D ∘L .inl ℝ X P).nonlinearRightInverseOfSurjective (LinearMap.range_eq_top.2 hD)
  have hR : 0 < R.nnnorm := ContinuousLinearMap.nonlinearRightInverseOfSurjective_nnnorm_pos _ _
  set c := R.nnnorm⁻¹ / 2 with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨s, hs, hsF⟩ := hF.approximates_deriv_on_nhds (.inr hc0)
  obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.1 hs
  have hmem : ∀ {u p'}, u ∈ ball x δ → p' ∈ ball p δ → (u, p') ∈ s := fun hu hp =>
    hδs ((ball_prod_same x p δ).subset ⟨hu, hp⟩)
  have hx := mem_ball_self (x := x) hδ
  have hp := mem_ball_self (x := p) hδ
  set C : ℝ := (c : ℝ)⁻¹ * (c + ‖D‖)
  have hC : Tendsto (fun p' => C * ‖p' - p‖) (𝓝 p) (𝓝 0) := by
    have h1 : Continuous fun p' => C * ‖p' - p‖ := by fun_prop
    simpa using h1.tendsto p
  refine ⟨C, ?_⟩
  filter_upwards [ball_mem_nhds p hδ, hC.eventually_lt_const hδ] with p' hp' hε
  have h1 : ApproximatesLinearOn (fun u => F (u, p')) (D ∘L .inl ℝ X P) (ball x δ) c :=
    fun u hu v hv => by simpa using hsF _ (hmem hu hp') _ (hmem hv hp')
  have h2 : ‖F (x, p')‖ ≤ (c + ‖D‖) * ‖p' - p‖ := by
    have h3 := hsF _ (hmem hx hp') _ (hmem hx hp)
    simp only [h0, sub_zero, Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, norm_nonneg,
      sup_of_le_right] at h3
    have h4 : ‖D (0, p' - p)‖ ≤ ‖D‖ * ‖p' - p‖ := (D.le_opNorm _).trans_eq (by simp)
    linarith [norm_le_norm_sub_add (F (x, p')) (D (0, p' - p))]
  obtain ⟨x', hx', h3⟩ := h1.surjOn_closedBall_of_nonlinearRightInverse R (b := x)
    (ε := C * ‖p' - p‖) (by positivity) ((closedBall_subset_ball hε)) (a := 0) (by
      have h4 : ((R.nnnorm : ℝ)⁻¹ - c) * (C * ‖p' - p‖) = (c + ‖D‖) * ‖p' - p‖ := by
        have h5 : (R.nnnorm : ℝ)⁻¹ = 2 * c := by rw [hc]; push_cast; ring
        have h6 : (c : ℝ) ≠ 0 := by positivity
        rw [h5]
        simp only [C]
        field_simp
        ring
      rwa [h4, mem_closedBall, dist_zero_left])
  exact ⟨x', h3, by rwa [← dist_eq_norm]⟩

/-- **Regular zeros in other coordinates.**  Zeros `y` of `F` near the regular zero `(x, p)` are
carried to zeros `(x', y.2 - p)` of `F'`, where `x'` is at most proportional to the distance from
`(x, p)`. -/
theorem surjective_of_transition {F : X × P → Z} {D : X × P →L[ℝ] Z} {x : X} {p : P}
    (hF : HasStrictFDerivAt F D (x, p)) (h0 : F (x, p) = 0) (hD : Surjective (D ∘L .inl ℝ X P))
    {X' Z' : Type*} [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Z']
    [NormedSpace ℝ Z'] {F' : X' × P → Z'} {L : X' × P →L[ℝ] Z'} (hF' : HasFDerivAt F' L 0)
    (h0' : F' 0 = 0) (hL : Surjective L) (hcl : IsClosed (range (L ∘L .inl ℝ X' P))) {C : ℝ}
    (h : ∀ᶠ y in 𝓝 (x, p), F y = 0 → ∃ x', F' (x', y.2 - p) = 0 ∧ ‖x'‖ ≤ C * ‖y - (x, p)‖) :
    Surjective (L ∘L .inl ℝ X' P) := by
  obtain ⟨C₁, hC₁⟩ := exists_zeros_near hF h0 hD
  -- the derivative in the parameter lies in the closure of the range
  have key : ∀ v : P, ∀ ε > 0, ∃ x', ‖L (x', v)‖ ≤ ε := fun v ε hε => by
    set K := (|C| + 1) * (|C₁| + 1) * ‖v‖
    have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    have hsmall : ∀ c : ℝ, ∀ a > 0, ∀ᶠ t : ℝ in 𝓝[>] 0, t * c < a := fun c a ha => by
      have h2 : Continuous fun t : ℝ => t * c := by fun_prop
      exact ((h2.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_lt_const (by simpa)
    obtain ⟨η, hη, hηε⟩ := (hpos.and (hsmall K ε hε)).exists
    obtain ⟨δ', hδ', h1⟩ := Metric.eventually_nhds_iff_ball.1 (hF'.isLittleO.def hη)
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 h
    have h3 : Tendsto (fun t : ℝ => p + t • v) (𝓝[>] 0) (𝓝 p) := by
      have h4 : Continuous fun t : ℝ => p + t • v := by fun_prop
      simpa using (h4.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht, ⟨u, hu, hut⟩, htK, htK'⟩ := (hpos.and ((h3.eventually hC₁).and
      ((hsmall K δ hδ).and (hsmall K δ' hδ')))).exists
    have h4 : ‖t • v‖ = t * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg ht.le]
    have htv : 0 ≤ t * ‖v‖ := by positivity
    rw [add_sub_cancel_left, h4] at hut
    have hy : ‖(u, p + t • v) - (x, p)‖ ≤ (|C₁| + 1) * (t * ‖v‖) := by
      rw [Prod.mk_sub_mk, add_sub_cancel_left, Prod.norm_mk, h4]
      refine max_le (hut.trans ?_) ?_
      · nlinarith [le_abs_self C₁]
      · nlinarith [abs_nonneg C₁]
    have hyK : (|C₁| + 1) * (t * ‖v‖) ≤ t * K := by
      simp only [K]
      nlinarith [mul_nonneg (abs_nonneg C) (mul_nonneg (abs_nonneg C₁) htv),
        mul_nonneg (abs_nonneg C) htv]
    obtain ⟨x', h0x, hx'⟩ := h2 (u, p + t • v) (by
      rw [mem_ball, dist_eq_norm]
      exact (hy.trans hyK).trans_lt htK) hu
    rw [add_sub_cancel_left] at h0x
    have h5 : ‖(x', t • v)‖ ≤ t * K := by
      rw [Prod.norm_mk, h4]
      refine max_le (hx'.trans ?_) (le_trans ?_ hyK)
      · have h6 := mul_le_mul_of_nonneg_left hy (abs_nonneg C)
        have h7 := mul_le_mul_of_nonneg_right (le_abs_self C)
          (norm_nonneg ((u, p + t • v) - (x, p)))
        simp only [K]
        nlinarith [mul_nonneg (abs_nonneg C₁) htv]
      · nlinarith [mul_nonneg (abs_nonneg C₁) htv]
    have h6 := h1 (x', t • v) (by
      rw [mem_ball_zero_iff]
      exact h5.trans_lt htK')
    rw [h0x, h0', sub_zero, zero_sub, norm_neg, sub_zero] at h6
    refine ⟨t⁻¹ • x', ?_⟩
    have h9 : L (t⁻¹ • x', v) = t⁻¹ • L (x', t • v) := by
      rw [← map_smul, Prod.smul_mk, inv_smul_smul₀ ht.ne']
    rw [h9, norm_smul, norm_inv, Real.norm_of_nonneg ht.le, inv_mul_le_iff₀ ht]
    nlinarith [mul_le_mul_of_nonneg_left h5 hη.le]
  have hrange : ∀ v : P, ∃ x', L (x', 0) = L (0, v) := fun v => by
    have h1 : L (0, v) ∈ closure (range (L ∘L .inl ℝ X' P)) :=
      Metric.mem_closure_iff.2 fun ε hε => by
        obtain ⟨x', hx'⟩ := key v (ε / 2) (half_pos hε)
        refine ⟨L (-x', 0), ⟨-x', rfl⟩, ?_⟩
        have h2 : L (0, v) - L (-x', 0) = L (x', v) := by rw [← map_sub]; simp
        rw [dist_eq_norm, h2]
        linarith
    rw [hcl.closure_eq] at h1
    exact h1
  intro z
  obtain ⟨⟨x', v⟩, rfl⟩ := hL z
  obtain ⟨x'', hx''⟩ := hrange v
  refine ⟨x' + x'', ?_⟩
  have h1 : L (x' + x'', 0) = L (x', 0) + L (x'', 0) := by rw [← map_add]; simp
  have h2 : L (x', v) = L (x', 0) + L (0, v) := by rw [← map_add]; simp
  rw [h2, ← hx'', ← h1]
  rfl

end FurtherProofs.PropertyP
