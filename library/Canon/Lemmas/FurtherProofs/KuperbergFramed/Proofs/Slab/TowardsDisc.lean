/-
A fan does not run outwards and towards its discs.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Chords.FanLines
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Slab.Derivative

/-!
# The direction of a fan near its discs

Upwards a fan runs away from its discs and into the handlebody. So near a disc it never has the
direction which points outwards and towards the disc.

## Main definitions

* `FurtherProofs.KuperbergFramed.towardsDisc`: this direction, in a frame.

## Main results

* `FurtherProofs.KuperbergFramed.eventually_fan_ne`: the fan has another direction.
-/

open Set Metric Filter Function Topology Kuperberg Manifold Manifold3.KKT Canon.Chartwise
open IsPresentedFraming (IsFan fanVelocity frameGradient_sq)
open scoped Manifold ContDiff

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {σ : ℝ} {g : ℕ} {γ : Fin g → Circle → M} {χ Θ : VecThree → M}
  {F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h f k : M → ℝ} {c : VecThree}
  {e : OpenPartialHomeomorph (ℂ × ℝ) M} {z : ℂ × ℝ}

/-- The derivative of a function in a meridian chart. -/
theorem fderiv_comp_meridian (he : IsMeridianChart k e) (hz : z ∈ e.source)
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f (e z)) (u : ℂ × ℝ) :
    fderiv ℝ (f ∘ e) z u =
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (e z) (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) e z u) := by
  have he1 : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) e z :=
    (he.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hz)).mdifferentiableAt (by simp)
  rw [← mfderiv_eq_fderiv]
  exact mfderiv_comp_apply z hf he1 u

/-- The derivative of a function along a vector of a meridian chart, in the coordinates of a
frame. -/
theorem inner_gradVec_meridian (he : IsMeridianChart k e) (hz : z ∈ e.source)
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f (e z)) (u : ℂ × ℝ) :
    inner ℝ (gradVec F f (e z)) ((F (e z)).symm (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) e z u)) =
      fderiv ℝ (f ∘ e) z u := by
  rw [fderiv_comp_meridian he hz hf, real_inner_comm]
  exact (mfderiv_eq_inner_gradVec F f (e z) _).symm

/-- Its differential does not vanish if that of the function does not. -/
theorem fderiv_comp_meridian_ne_zero (he : IsMeridianChart k e) (hz : z ∈ e.source)
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f (e z)) (hf0 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (e z) ≠ 0) :
    fderiv ℝ (f ∘ e) z ≠ 0 := fun h0 => hf0 <| ContinuousLinearMap.ext fun w => by
  have hed : e.MDifferentiable 𝓘(ℝ, ℂ × ℝ) (𝓡 3) :=
    ⟨he.contMDiffOn.mdifferentiableOn (by simp), he.contMDiffOn_symm.mdifferentiableOn (by simp)⟩
  obtain ⟨u, rfl⟩ := hed.mfderiv_surjective hz w
  exact (fderiv_comp_meridian he hz hf u).symm.trans (congrArg (fun L : ℂ × ℝ →L[ℝ] ℝ => L u) h0)

/-- The function is smooth in the chart. -/
theorem contDiffAt_comp_meridian (he : IsMeridianChart k e) (hz : z ∈ e.source)
    (hf : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) 1 f (e z)) : ContDiffAt ℝ 1 (f ∘ e) z :=
  contMDiffAt_iff_contDiffAt.1 (hf.comp z
    ((he.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hz)).of_le (by simp)))

/-- The direction outwards and towards the middle disc of a meridian chart, in the coordinates of a
frame. -/
noncomputable def towardsDisc (F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
    (e : OpenPartialHomeomorph (ℂ × ℝ) M) (z : ℂ × ℝ) : VecThree :=
  (F (e z)).symm (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) e z ((z.1, -SignType.sign z.2) : ℂ × ℝ))

/-- It does not vanish. -/
theorem towardsDisc_ne_zero (he : IsMeridianChart k e) (hz : z ∈ e.source) (hz2 : z.2 ≠ 0) :
    towardsDisc F e z ≠ 0 := fun h0 => by
  have hed : e.MDifferentiable 𝓘(ℝ, ℂ × ℝ) (𝓡 3) :=
    ⟨he.contMDiffOn.mdifferentiableOn (by simp), he.contMDiffOn_symm.mdifferentiableOn (by simp)⟩
  have h1 := hed.mfderiv_injective hz (((F (e z)).symm.map_eq_zero_iff.1 h0).trans
    (map_zero (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) e z)).symm)
  have h2 : -(SignType.sign z.2 : ℝ) = 0 := congrArg Prod.snd h1
  rcases hz2.lt_or_gt with h | h <;> simp [h] at h2

/-- **Near the rim** the function of the surface decreases outwards, also on the way to the disc. -/
theorem eventually_fderiv_neg_rim (hσ : σ ≠ 0) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (he : IsMeridianChart (fun p => σ * h p) e) {w₀ : ℂ} (hw₀ : ‖w₀‖ = 1)
    (hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (e (w₀, 0)) ≠ 0) :
    ∀ᶠ z in 𝓝 (w₀, (0 : ℝ)), ∀ s ∈ Icc (-1 : ℝ) 1, σ * fderiv ℝ (h ∘ e) z (z.1, s) < 0 := by
  have hz : (w₀, (0 : ℝ)) ∈ e.source := he.disc_subset ⟨mem_closedBall_zero_iff.2 hw₀.le, rfl⟩
  have hs := e.open_source.mem_nhds hz
  have hd : ∀ z ∈ e.source, ContDiffAt ℝ 1 (h ∘ e) z := fun z hz =>
    contDiffAt_comp_meridian he hz (hh.contMDiffAt.of_le (by simp))
  have hf : ∀ z ∈ e.source, fderiv ℝ (fun z => σ * (h ∘ e) z) z = σ • fderiv ℝ (h ∘ e) z :=
    fun z hz => fderiv_const_mul ((hd z hz).differentiableAt one_ne_zero) σ
  filter_upwards [hs, eventually_fderiv_neg_of_cylinder hw₀ (contDiffAt_const.mul (hd _ hz)) (by
      rw [hf _ hz]
      exact smul_ne_zero hσ (fderiv_comp_meridian_ne_zero he hz (hh.mdifferentiableAt (by simp))
        hreg)) (by
      filter_upwards [hs] with q hq hq1
      rcases hq1.lt_or_eq with h | h
      · exact ((he.pos_iff q hq).2 h).le
      · exact ((he.eq_zero_iff q hq).2 h).ge) (by
      filter_upwards [hs] with q hq hq1 using (he.eq_zero_iff q hq).2 hq1)] with z hz h1 s hs
  have h2 := h1 s hs
  rwa [hf z hz] at h2

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- It is continuous off the disc. -/
theorem continuousAt_towardsDisc (hF : IsFraming o F) (he : IsMeridianChart k e) (hz : z ∈ e.source)
    (hz2 : z.2 ≠ 0) : ContinuousAt (towardsDisc F e) z := by
  have h1 := continuousAt_tangentMap (I := 𝓘(ℝ, ℂ × ℝ)) (I' := 𝓡 3) (f := e)
    (p := ⟨z, ((z.1, -SignType.sign z.2) : ℂ × ℝ)⟩)
    ((he.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hz)).of_le (by simp))
  have h2 : ContinuousAt (fun z : ℂ × ℝ => (z.1, -(SignType.sign z.2 : ℝ))) z :=
    continuousAt_fst.prodMk ((continuous_of_discreteTopology (f := fun s : SignType => -(s : ℝ))
      ).continuousAt.comp ((continuousAt_sign_of_ne_zero hz2).comp continuousAt_snd))
  have h3 : ContinuousAt (fun z : ℂ × ℝ => (⟨z, ((z.1, -SignType.sign z.2) : ℂ × ℝ)⟩ :
      TangentBundle 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ))) z :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ × ℝ)).symm.continuous.continuousAt.comp
      (f := fun z : ℂ × ℝ => (z, ((z.1, -SignType.sign z.2) : ℂ × ℝ))) (continuousAt_id.prodMk h2)
  exact hF.continuous_symm.continuousAt.comp (h1.comp (f := fun z : ℂ × ℝ =>
    (⟨z, ((z.1, -SignType.sign z.2) : ℂ × ℝ)⟩ : TangentBundle 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ))) h3)

variable [T2Space M]

/-- **Near a disc of a fan** the fan does not run outwards and towards the disc. -/
theorem eventually_fan_ne (hσ : σ = 1 ∨ σ = -1) (hF : IsFraming o F)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0)
    (hχ : ContinuousAt χ c)
    (hΘ : IsFan F {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ (fun q => χ (c + q)) Θ)
    (he : IsMeridianChart (fun p => σ * h p) e) {w₀ : ℂ} (hw₀ : ‖w₀‖ ≤ 1)
    (hD : ∀ᶠ q in 𝓝 (e (w₀, 0)),
      q ∈ Θ '' {v | 0 < σ * v 2} ↔ 0 < σ * h q ∧ q ∉ meridianDisc e)
    (hc : e (w₀, 0) ≠ χ c) :
    ∀ᶠ z in 𝓝 (w₀, (0 : ℝ)), ‖z.1‖ < 1 → z.2 ≠ 0 → ∀ v, 0 < σ * v 2 → Θ v = e z → ∀ r : ℝ, 0 < r →
      σ • fanVelocity F Θ v ≠ r • towardsDisc F e z := by
  have hz₀ : (w₀, (0 : ℝ)) ∈ e.source := he.disc_subset ⟨mem_closedBall_zero_iff.2 hw₀, rfl⟩
  have hs := e.open_source.mem_nhds hz₀
  have hec : ContinuousAt e (w₀, 0) := e.continuousAt hz₀
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hpD : e (w₀, 0) ∈ meridianDisc e :=
    ⟨(w₀, 0), ⟨mem_closedBall_zero_iff.2 hw₀, rfl⟩, rfl⟩
  have hpΘ : e (w₀, 0) ∉ Θ '' {v | 0 < σ * v 2} := fun h => (hD.self_of_nhds.1 h).2 hpD
  -- the derivative of a function along the direction towards the disc
  have key : ∀ f : M → ℝ, ∀ z ∈ e.source, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f (e z) →
      inner ℝ (gradVec F f (e z)) (towardsDisc F e z) =
        fderiv ℝ (f ∘ e) z (z.1, -SignType.sign z.2) := fun f z hz hf =>
    inner_gradVec_meridian he hz hf _
  by_cases hb : ∃ j, e (w₀, 0) = γ j 1
  · -- near a base point
    obtain ⟨j, hj⟩ := hb
    obtain ⟨f, hf, hf0, hfD, hfan⟩ := hΘ.2.2.2.2.2.2.2.2 j
    rw [← hj] at hf hf0 hfD hfan
    have hfd : ∀ᶠ q in 𝓝 (e (w₀, 0)), MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f q := by
      obtain ⟨O, hO, hfO⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).1
        (hf.of_le (m := 1) (by simp))
      filter_upwards [interior_mem_nhds.2 hO] with q hq
      exact (hfO.contMDiffAt (mem_interior_iff_mem_nhds.1 hq)).mdifferentiableAt (by simp)
    have h1 := eventually_mul_fderiv_neg_of_disc hw₀
      (contDiffAt_comp_meridian he hz₀ (hf.of_le (by simp)))
      (fderiv_comp_meridian_ne_zero he hz₀ hfd.self_of_nhds hf0) (by
        filter_upwards [hs, hec.eventually (hfD.and hD)] with q hq hq1 hq2 hq3
        have h2 := (he.pos_iff q hq).2 hq2
        refine hq1.1 ⟨h2.le, h2.not_ge⟩ fun h3 => (hq1.2.1 h3).2 ⟨q, ⟨?_, hq3⟩, rfl⟩
        exact mem_closedBall_zero_iff.2 hq2.le)
    have h2 := eventually_of_notMem_fan hσ0 hχ hΘ hpΘ hc (P := fun v =>
      0 ≤ σ * inner ℝ (gradVec F (f ^ 2) (Θ v)) (fanVelocity F Θ v)) fun x hx hxp =>
        (hfan x hx hxp).mono fun v hv => hv.1
    filter_upwards [hs, h1, hec.eventually (h2.and hfd)] with z hz h1 h2 hz1 hz2 v hv hvz r hr heq
    have h3 := h2.1 v hv hvz
    have h4 : gradVec F (f ^ 2) (e z) = (2 * f (e z)) • gradVec F f (e z) := by
      ext i
      simp [gradVec_apply, frameGradient_sq F h2.2]
    rw [hvz, ← real_inner_smul_right, heq, real_inner_smul_right, h4, real_inner_smul_left,
      key f z hz h2.2] at h3
    have h5 := h1 hz1 hz2
    rw [comp_apply] at h5
    nlinarith
  have hγ : ∀ j, e (w₀, 0) ≠ γ j 1 := fun j hj => hb ⟨j, hj⟩
  rcases hw₀.lt_or_eq with hw | hw
  · -- near an inner point of the disc
    let K : M → ℝ := fun q => (e.symm q).2
    have hK : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ K e.target :=
      contDiff_snd.contMDiff.comp_contMDiffOn he.contMDiffOn_symm
    have hKe : ∀ z ∈ e.source, K (e z) = z.2 := fun z hz => congrArg Prod.snd (e.left_inv hz)
    have hKd : ∀ z ∈ e.source, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) K (e z) := fun z hz =>
      (hK.contMDiffAt (e.open_target.mem_nhds (e.map_source hz))).mdifferentiableAt (by simp)
    have hKf : ∀ z ∈ e.source, ∀ u, fderiv ℝ (K ∘ e) z u = u.2 := fun z hz u => by
      have h1 : K ∘ e =ᶠ[𝓝 z] Prod.snd := by
        filter_upwards [e.open_source.mem_nhds hz] with x hx using hKe x hx
      rw [h1.fderiv_eq]
      exact congrArg (fun L : ℂ × ℝ →L[ℝ] ℝ => L u) (hasFDerivAt_snd (𝕜 := ℝ)).fderiv
    have hpos : 0 < σ * h (e (w₀, 0)) := (he.pos_iff _ hz₀).2 hw
    obtain ⟨m, hm, h1⟩ := exists_le_mul_inner_disc hσ hF hF hχ hΘ hpos.not_ge hc hγ hpΘ
      ((hK.contMDiffAt (e.open_target.mem_nhds (e.map_source hz₀))).of_le (by simp))
      (fun h0 => by
        have h2 := (hKf _ hz₀ (0, 1)).symm.trans (fderiv_comp_meridian he hz₀ (hKd _ hz₀) _)
        rw [h0] at h2
        exact one_ne_zero (α := ℝ) h2) (by
        filter_upwards [hD, e.open_target.mem_nhds (e.map_source hz₀),
          (hh.continuous.const_smul σ).continuousAt.eventually (lt_mem_nhds hpos)] with q hq hqt hq1
        rw [hq, not_and, not_not]
        refine ⟨fun h3 _ => ⟨e.symm q, ⟨?_, h3⟩, e.right_inv hqt⟩, fun h3 => ?_⟩
        · have h4 := he.pos_iff _ (e.map_target hqt)
          rw [e.right_inv hqt] at h4
          exact mem_closedBall_zero_iff.2 (h4.1 hq1).le
        · obtain ⟨x, hx, rfl⟩ := h3 hq1
          exact (hKe x (he.disc_subset hx)).trans hx.2)
    filter_upwards [hs, hec.eventually h1] with z hz h1 hz1 hz2 v hv hvz r hr heq
    have h3 := h1 v hv hvz
    rw [← real_inner_smul_right, heq, real_inner_smul_right, key K z hz (hKd z hz), hKf z hz,
      hKe z hz] at h3
    have h4 : 0 ≤ m * |z.2| * ‖fanVelocity F Θ v‖ := by positivity
    have h5 : z.2 * SignType.sign z.2 = |z.2| := self_mul_sign _
    have h6 := mul_pos hr (abs_pos.2 hz2)
    have h7 : z.2 * (r * -SignType.sign z.2) = -(r * |z.2|) := by
      rw [← h5]
      ring
    linarith
  · -- near the rim
    have hp0 : h (e (w₀, 0)) = 0 :=
      (mul_eq_zero.1 ((he.eq_zero_iff _ hz₀).2 hw)).resolve_left hσ0
    obtain ⟨m, hm, h1⟩ := exists_le_inner_surface hσ hF hF hh hχ hΘ hp0 (hreg _ hp0) hc hγ
    filter_upwards [hs, hec.eventually h1, eventually_fderiv_neg_rim hσ0 hh he hw (hreg _ hp0)]
      with z hz h1 h2 hz1 hz2 v hv hvz r hr heq
    have h3 := (mul_nonneg hm.le (norm_nonneg _)).trans (h1 v hv hvz)
    have h4 := mul_neg_of_pos_of_neg hr (h2 (-SignType.sign z.2) (by
      rcases lt_trichotomy z.2 0 with h | h | h <;> simp [h]))
    have h5 : σ * inner ℝ (gradVec F h (e z)) (fanVelocity F Θ v) =
        r * fderiv ℝ (h ∘ e) z (z.1, -SignType.sign z.2) := by
      rw [← real_inner_smul_right, heq, real_inner_smul_right,
        key h z hz (hh.mdifferentiableAt (by simp))]
    have h6 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    rw [mul_left_comm, ← h5, ← mul_assoc, h6, one_mul] at h4
    exact h4.not_ge h3

end FurtherProofs.KuperbergFramed
