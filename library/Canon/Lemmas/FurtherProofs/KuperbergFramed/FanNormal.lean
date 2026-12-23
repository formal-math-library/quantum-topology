/-
The direction of a fan near the Heegaard surface.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.FanTurn
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LooseFan
import Canon.Lemmas.FurtherProofs.KuperbergFramed.NormalTurnChart

/-!
# The direction of a fan near the surface

The lines of a fan arrive at the Heegaard surface along the normal.  So the direction of the fan is
close to the normal near every point of the surface off the base points and the singular point of
the combing.

## Main results

* `FurtherProofs.KuperbergFramed.tendsto_fanVelocity`: the limit along the lines.
* `FurtherProofs.KuperbergFramed.eventually_fanVelocity`: the direction near a point of the
  surface.
-/

open Set Filter Kuperberg Manifold Manifold3.KKT TranslationFilling
open IsPresentedFraming (IsFan fanVelocity fanInversion)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- A unit vector orthogonal to a plane is its unit normal on the same side. -/
theorem eq_of_orthogonal {E E' D u v : VecThree} (hu : inner ℝ u E = 0) (hu' : inner ℝ u E' = 0)
    (hv : inner ℝ v E = 0) (hv' : inner ℝ v E' = 0)
    (hD : E 0 * (E' 1 * D 2 - E' 2 * D 1) - E' 0 * (E 1 * D 2 - E 2 * D 1) +
      D 0 * (E 1 * E' 2 - E 2 * E' 1) ≠ 0)
    (h1 : ‖u‖ = 1) (h2 : ‖v‖ = 1) (h3 : 0 ≤ inner ℝ u v) : u = v := by
  have hin : ∀ a b : VecThree, inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := fun a b => by
    simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
  have hs : ∀ {a b : VecThree}, inner ℝ a b = 0 → ∑ i, b i * a i = 0 := fun {a b} h => by
    rw [← h, hin, Fin.sum_univ_three]
    ring
  obtain ⟨e1, e2, e3⟩ := mul_eq_mul_of_orthogonal (D := D) (hs hu) (hs hu') (hs hv) (hs hv') hD
  have n1 := norm_sq_three u
  have n2 := norm_sq_three v
  rw [h1] at n1
  rw [h2] at n2
  have h4 : inner ℝ u v ^ 2 = 1 := by
    rw [hin]
    linear_combination -(u 0 * v 1 - u 1 * v 0) * e1 - (u 0 * v 2 - u 2 * v 0) * e2 -
      (u 1 * v 2 - u 2 * v 1) * e3 - n1 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) - n2
  have h5 : inner ℝ u v = 1 := by nlinarith
  exact (inner_eq_one_iff_of_norm_eq_one h1 h2).1 h5

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
  {h : M → ℝ} {σ : ℝ} {g : ℕ} {γ : Fin g → Circle → M} {χ e Θ : EuclideanSpace ℝ (Fin 3) → M}

/-- **A fan arrives at the surface along the normal.** -/
theorem tendsto_fanVelocity (hF : IsFraming o F) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (hσ : σ = 1 ∨ σ = -1) (hχ : IsSurfaceChart o h χ)
    (hΘ : IsFan F {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ e Θ) {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y 2 = 0) (hγ : ∀ j, χ y ≠ γ j 1) (hN : gradVec F h (χ y) ≠ 0)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x 2 = 0) (hxy : Θ x = χ y) :
    Tendsto (fun v => ‖fanVelocity F Θ v‖⁻¹ • fanVelocity F Θ v) (𝓝[{v | 0 < σ * v 2}] x)
      (𝓝 (unitNormal F h (χ y))) := by
  obtain ⟨hc, hsm, -, hbij, ⟨d, -, -, hop, -⟩, -, -, harr, -⟩ := hΘ
  obtain ⟨ν, hν, -, hcurve, -⟩ := harr x hx (hxy ▸ hγ)
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hx0 : 0 ≤ σ * x 2 := by rw [hx, mul_zero]
  have := neBot_nhdsWithin_half hσ0 hx0
  have hν1 : ‖ν‖ = 1 := by
    refine tendsto_nhds_unique hν.norm (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with v hv
    rw [norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (fanVelocity_ne_zero (hbij v hv).1))]
  have h0 : ∀ v : EuclideanSpace ℝ (Fin 3), v 2 = 0 → h (χ v) = 0 := fun v hv =>
    apply_eq_zero_of_mem hχ hv
  have hF' : ∀ {p p' : M}, p = p' → ∀ w : EuclideanSpace ℝ (Fin 3),
      (F p).symm w = (F p').symm w := by
    rintro p _ rfl w
    rfl
  let T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun y w => (F (χ y)).symm (mfderiv (𝓡 3) I χ y w)
  have hcol : ∀ k : Fin 3, k ≠ 2 → inner ℝ ν (frameColumn F χ k y) = 0 := fun k hk => by
    have hg : HasDerivAt (fun s : ℝ => y + s • EuclideanSpace.single k (1 : ℝ))
        (EuclideanSpace.single k 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single k (1 : ℝ))).const_add y
    have hd := (hχ.1.mdifferentiableAt (by simp)).hasMFDerivAt.comp 0 hg.hasFDerivAt.hasMFDerivAt
    have h1 := hcurve (χ ∘ fun s : ℝ => y + s • EuclideanSpace.single k (1 : ℝ))
      (hχ.1.comp (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff)
      (fun s => by simp [h0 (y + s • EuclideanSpace.single k (1 : ℝ)) (by simp [hy, hk.symm])])
      (by simp [hxy])
    rw [hd.mfderiv] at h1
    have h2 : frameColumn F χ k y = T (y + (0 : ℝ) • EuclideanSpace.single k (1 : ℝ))
        ((1 : ℝ) • EuclideanSpace.single k 1) := by
      rw [one_smul, zero_smul, add_zero]
      rfl
    rw [h2]
    refine Eq.trans ?_ h1
    exact congrArg (inner ℝ ν) (hF' (by simp [hxy]) _)
  have hpos : 0 ≤ inner ℝ ν (unitNormal F h (χ y)) := by
    by_contra! hneg
    have hlim : Tendsto (fun v => inner ℝ (‖fanVelocity F Θ v‖⁻¹ • fanVelocity F Θ v)
        (gradVec F h (Θ v))) (𝓝[{v | 0 < σ * v 2}] x) (𝓝 (inner ℝ ν (gradVec F h (χ y)))) := by
      have h1 : Tendsto Θ (𝓝[{v | 0 < σ * v 2}] x) (𝓝 (χ y)) := hxy ▸ (hc x hx0).mono_left
        (nhdsWithin_mono x fun v (hv : 0 < σ * v 2) => hv.le)
      exact hν.inner (((continuous_gradVec hF hh).tendsto _).comp h1)
    have hneg' : inner ℝ ν (gradVec F h (χ y)) < 0 := by
      rw [← norm_smul_unitNormal hN, real_inner_smul_right]
      exact mul_neg_of_pos_of_neg (norm_pos_iff.2 hN) hneg
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hlim.eventually (gt_mem_nhds hneg'))
    let c : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => x + s • EuclideanSpace.single 2 σ
    have hcs : ∀ s, σ * c s 2 = s := fun s => by
      simp only [c, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, hx, if_true, smul_eq_mul]
      linear_combination s * hσ2
    have hcd : ∀ s, HasDerivAt c (EuclideanSpace.single 2 σ) s := fun s => by
      have h1 := ((hasDerivAt_id s).smul_const (EuclideanSpace.single 2 σ)).const_add x
      rwa [one_smul] at h1
    have hopen : IsOpen {v : EuclideanSpace ℝ (Fin 3) | 0 < σ * v 2} := isOpen_lt continuous_const
      (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
    have hin : ∀ s, 0 < s → Θ (c s) ∈ {p | 0 ≤ σ * h p} \ {p | σ * h p ≤ 0} := fun s hs =>
      (hop.subset (mem_image_of_mem Θ (show 0 < σ * c s 2 by rwa [hcs]))).1
    have hder : ∀ s ∈ Ioo 0 (ρ / 2), HasDerivAt (fun s => σ * h (Θ (c s)))
        (inner ℝ (fanVelocity F Θ (c s)) (gradVec F h (Θ (c s)))) s := fun s hs => by
      have hs0 : 0 < σ * c s 2 := by rw [hcs]; exact hs.1
      have h1 := ((hsm _ hs0).contMDiffAt (hopen.mem_nhds hs0)).mdifferentiableAt (by simp)
      have h2 : MDifferentiableAt I 𝓘(ℝ, ℝ) h (Θ (c s)) := hh.mdifferentiableAt (by simp)
      have h3 : ∀ w, fderiv ℝ (h ∘ Θ) (c s) w =
          mfderiv I 𝓘(ℝ, ℝ) h (Θ (c s)) (mfderiv (𝓡 3) I Θ (c s) w) := fun w =>
        congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L w)
          (mfderiv_eq_fderiv.symm.trans (mfderiv_comp (c s) h2 h1))
      have h4 := ((mdifferentiableAt_iff_differentiableAt.1
        (h2.comp (c s) h1)).hasFDerivAt.comp_hasDerivAt s (hcd s)).const_mul σ
      refine h4.congr_deriv ?_
      have h5 : EuclideanSpace.single 2 σ = σ • (EuclideanSpace.single 2 1 : VecThree) := by
        ext i
        fin_cases i <;> simp
      rw [h5, map_smul, smul_eq_mul, ← mul_assoc, hσ2, one_mul, h3, mfderiv_eq_sum_frameGradient F]
      simp [PiLp.inner_apply, fanVelocity, gradVec_apply, mul_comm]
    have hcont : ContinuousOn (fun s => σ * h (Θ (c s))) (Icc 0 (ρ / 2)) := by
      refine continuousOn_const.mul (hh.continuous.comp_continuousOn (hc.comp
        (fun s _ => (hcd s).continuousAt.continuousWithinAt) fun s hs => ?_))
      change 0 ≤ σ * c s 2
      rw [hcs]
      exact hs.1
    obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope _ _ (half_pos hρ) hcont hder
    have h1 : 0 < σ * h (Θ (c (ρ / 2))) := not_le.1 (hin _ (half_pos hρ)).2
    have h2 : σ * h (Θ (c 0)) = 0 := by
      have h3 : c 0 = x := by simp [c]
      rw [h3, hxy, h0 y hy, mul_zero]
    have h3 : inner ℝ (‖fanVelocity F Θ (c s)‖⁻¹ • fanVelocity F Θ (c s))
        (gradVec F h (Θ (c s))) < 0 := by
      refine hball ⟨?_, ?_⟩
      · have h4 : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          PiLp.norm_single, Real.norm_eq_abs, Real.norm_eq_abs, h4, mul_one,
          abs_of_pos hs.1]
        linarith [hs.2]
      · change 0 < σ * c s 2
        rw [hcs]
        exact hs.1
    rw [real_inner_smul_left, hslope, h2, sub_zero, sub_zero] at h3
    exact h3.not_ge (mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (div_nonneg h1.le (half_pos hρ).le))
  have heq : ν = unitNormal F h (χ y) := eq_of_orthogonal (hcol 0 (by decide)) (hcol 1 (by decide))
    (inner_unitNormal_frameColumn hh hχ hy (by decide))
    (inner_unitNormal_frameColumn hh hχ hy (by decide)) (det_frameColumn_pos hF hχ y).ne' hν1
    (norm_unitNormal hN) hpos
  rwa [← heq]

/-- **Near a point of the surface the direction of a fan is close to the normal**, unless the point
is a base point or in the ball around the singular point of the combing. -/
theorem eventually_fanVelocity [T2Space M] {χ' : EuclideanSpace ℝ (Fin 3) → M} (hF : IsFraming o F)
    (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (hσ : σ = 1 ∨ σ = -1) (hχ : IsSurfaceChart o h χ)
    (hχ' : Continuous χ')
    (hΘ : IsFan F {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ (fun q => χ' (!₂[0, σ / 2, 0] + q)) Θ)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y 2 = 0) (hγ : ∀ j, χ y ≠ γ j 1)
    (hball : χ y ∉ χ' '' Metric.closedBall 0 1) (hN : gradVec F h (χ y) ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ p in 𝓝 (χ y), ∀ v, 0 < σ * v 2 → Θ v = p →
      ‖‖fanVelocity F Θ v‖⁻¹ • fanVelocity F Θ v - unitNormal F h (χ y)‖ < η := by
  have hlim : Tendsto (fun v => ‖fanVelocity F Θ v‖⁻¹ • fanVelocity F Θ v)
      (comap Θ (𝓝 (χ y)) ⊓ 𝓟 {v | 0 < σ * v 2}) (𝓝 (unitNormal F h (χ y))) := by
    refine tendsto_iff_ultrafilter _ _ _ |>.2 fun u hu => ?_
    have hopen : ∀ᶠ v in (u : Filter (EuclideanSpace ℝ (Fin 3))), 0 < σ * v 2 :=
      le_principal_iff.1 (hu.trans inf_le_right)
    have hlim : Tendsto Θ u (𝓝 (χ y)) := tendsto_iff_comap.2 (hu.trans inf_le_left)
    obtain ⟨hc, -, -, -, ⟨d, -, -, hop, -⟩, hfar, -⟩ := id hΘ
    have hbd : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 ∈ u := by
      by_contra hout
      have h1 : ∀ᶠ v in (u : Filter (EuclideanSpace ℝ (Fin 3))), Θ v ∈
          χ' '' Metric.closedBall 0 1 := by
        filter_upwards [hopen, Ultrafilter.compl_mem_iff_notMem.2 hout] with v hv hv2
        have hv2' : 2 ≤ ‖v‖ := by
          by_contra! h2
          exact hv2 (mem_closedBall_zero_iff.2 h2.le)
        exact ⟨_, mem_closedBall_zero_iff.2 (norm_le_one_of_mem_startBall hσ
          (add_fanInversion_mem_startBall hv2')),
          (hfar v hv.le hv2').symm⟩
      exact hball (((isCompact_closedBall _ _).image hχ').isClosed.mem_of_tendsto hlim h1)
    obtain ⟨x, -, hx⟩ := isCompact_iff_ultrafilter_le_nhds.1
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2) u (le_principal_iff.2 hbd)
    have hx' : (u : Filter (EuclideanSpace ℝ (Fin 3))) ≤ 𝓝[{v | 0 < σ * v 2}] x :=
      le_inf hx (le_principal_iff.2 hopen)
    have hx0 : 0 ≤ σ * x 2 := ge_of_tendsto (((continuous_const.mul
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).tendsto x).mono_left hx)
      (hopen.mono fun v hv => hv.le)
    have hΘx : Θ x = χ y := tendsto_nhds_unique
      (((hc x hx0).mono_left (nhdsWithin_mono x fun v (hv : 0 < σ * v 2) => hv.le)).mono_left hx')
      hlim
    have hx2 : x 2 = 0 := by
      by_contra hx2
      have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
      have h1 := (hop.subset (mem_image_of_mem Θ
        (show 0 < σ * x 2 from hx0.lt_of_ne' (mul_ne_zero hσ0 hx2)))).1.2
      rw [hΘx] at h1
      exact h1 (by simp [apply_eq_zero_of_mem hχ hy])
    exact (tendsto_fanVelocity hF hh hσ hχ hΘ hy hγ hN hx2 hΘx).mono_left hx'
  filter_upwards [eventually_comap.1 (eventually_inf_principal.1 (Metric.tendsto_nhds.1 hlim η hη))]
    with p hp v hv hvp
  rw [← dist_eq_norm]
  exact hp v hvp hv

end FurtherProofs.KuperbergFramed

end
