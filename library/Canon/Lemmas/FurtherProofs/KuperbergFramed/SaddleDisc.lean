/-
The disc of a fan near the base point of its rim.
-/
import Canon.Lemmas.Manifold.InverseFunction
import Canon.Lemmas.FurtherProofs.KuperbergFramed.FanNormal

/-!
# The disc of a fan near the base point of its rim

A fan of a handlebody arrives near the base point of a circle of the diagram at the disc of this
circle. The disc lies there on the surface `f = 0` of the condition on the fan. This surface passes
through the circle and is transverse to the Heegaard surface.

## Main results

* `FurtherProofs.KuperbergFramed.exists_discFunction`: the function `f`.
* `FurtherProofs.KuperbergFramed.exists_pushOff`: a piece of the Heegaard surface is pushed into
  the handlebody, away from the disc.
-/

open Set Filter Kuperberg Manifold
open IsPresentedFraming (IsFan fanVelocity)
open scoped Manifold ContDiff Topology

namespace FurtherProofs.KuperbergFramed

/-- Let the function `F` vanish on one side of a hyperplane where `F'` does. If `F'` has a non-zero
derivative along a vector `T` of the hyperplane and `F` has not, then the differential of `F`
vanishes. -/
theorem apply_eq_zero_of_forall_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F F' : E → ℝ} {D D' ℓ : E →L[ℝ] ℝ} (hF : HasFDerivAt F D 0) (hF' : HasFDerivAt F' D' 0)
    (hc : ∀ᶠ y in 𝓝 (0 : E), ContinuousAt F' y) (hF0 : F 0 = 0) (hF'0 : F' 0 = 0) {e T : E}
    (he : 0 < ℓ e) (hT : ℓ T = 0) (hD'T : D' T ≠ 0) (hDT : D T = 0)
    (hzero : ∀ᶠ y in 𝓝 (0 : E), 0 < ℓ y → F' y = 0 → F y = 0) : D e = 0 := by
  -- the direction in which `F'` increases
  wlog hpos : 0 < D' T generalizing T
  · exact this (T := -T) (by simp [hT]) (by simpa using hD'T) (by simp [hDT])
      (by rw [map_neg]; exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 hpos) hD'T))
  obtain ⟨C, hC0, hC1, hC2⟩ : ∃ C : ℝ, 0 < C ∧ 0 < D' (e + C • T) ∧ D' (e + (-C) • T) < 0 := by
    refine ⟨(|D' e| + 1) / D' T, by positivity, ?_, ?_⟩
    · rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne']
      linarith [neg_abs_le (D' e)]
    · rw [map_add, map_smul, smul_eq_mul, neg_mul, div_mul_cancel₀ _ hpos.ne']
      linarith [le_abs_self (D' e)]
  have hline : ∀ w : E, Tendsto (fun t : ℝ => t⁻¹ * F' (t • w)) (𝓝[>] 0) (𝓝 (D' w)) := fun w => by
    have h1 : HasDerivAt (fun t : ℝ => F' (t • w)) (D' w) 0 := by
      have h2 : HasDerivAt (fun t : ℝ => t • w) w 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
      have h3 : HasFDerivAt F' D' ((0 : ℝ) • w) := by rwa [zero_smul]
      exact h3.comp_hasDerivAt 0 h2
    have h4 := h1.tendsto_slope_zero_right
    simpa [hF'0] using h4
  set R := ‖e‖ + C * ‖T‖ + 1 with hR
  have hR0 : 0 < R := by positivity
  refine norm_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun η hη => ?_) (norm_nonneg _))
  rw [zero_add]
  have hsmall : ∀ᶠ y in 𝓝 (0 : E), ‖F y - D y‖ ≤ η / R * ‖y‖ := by
    have h1 := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hF).def (div_pos hη hR0)
    simpa [hF0] using h1
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 ((hc.and hzero).and hsmall)
  have hsmallt : ∀ᶠ t : ℝ in 𝓝[>] 0, t * R < δ := by
    have h1 : Tendsto (fun t : ℝ => t * R) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Continuous fun t : ℝ => t * R := by fun_prop
      simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
    exact h1.eventually (gt_mem_nhds hδ)
  obtain ⟨t, ⟨⟨ht, h1⟩, h2⟩, ht0⟩ := (((hsmallt.and ((hline _).eventually (lt_mem_nhds hC1))).and
    ((hline _).eventually (gt_mem_nhds hC2))).and self_mem_nhdsWithin).exists
  have ht0 : 0 < t := ht0
  have hnorm : ∀ ρ ∈ Icc (-C) C, ‖t • (e + ρ • T)‖ ≤ t * R := fun ρ hρ => by
    rw [norm_smul, Real.norm_of_nonneg ht0.le]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) ht0.le
    rw [norm_smul, Real.norm_eq_abs]
    nlinarith [abs_le.2 hρ, norm_nonneg T]
  have hin : ∀ ρ ∈ Icc (-C) C, dist (t • (e + ρ • T)) 0 < δ := fun ρ hρ => by
    rw [dist_zero_right]
    exact (hnorm ρ hρ).trans_lt ht
  have hcont : ContinuousOn (fun ρ : ℝ => F' (t • (e + ρ • T))) (Icc (-C) C) := fun ρ hρ => by
    refine ContinuousAt.continuousWithinAt (ContinuousAt.comp (f := fun ρ : ℝ => t • (e + ρ • T))
      (hball (hin ρ hρ)).1.1 (by fun_prop))
  obtain ⟨ρ, hρ, hρ0⟩ := intermediate_value_Icc (by linarith) hcont
    ⟨(neg_of_mul_neg_right h2 (inv_nonneg.2 ht0.le)).le,
      (pos_of_mul_pos_right h1 (inv_nonneg.2 ht0.le)).le⟩
  obtain ⟨⟨-, h3⟩, h4⟩ := hball (hin ρ hρ)
  have h5 : F (t • (e + ρ • T)) = 0 := h3 (by simp [hT, ht0, he]) hρ0
  have h6 : D (t • (e + ρ • T)) = t * D e := by simp [hDT]
  rw [h5, zero_sub, norm_neg, h6, norm_mul, Real.norm_of_nonneg ht0.le] at h4
  have h7 : t * ‖D e‖ ≤ t * η := by
    refine h4.trans ((mul_le_mul_of_nonneg_left (hnorm ρ hρ) (by positivity)).trans_eq ?_)
    field_simp
  exact le_of_mul_le_mul_left h7 ht0

/-- A function which vanishes at the inner points of a disc near a point of its rim vanishes on the
rim there. -/
theorem eventually_apply_rim_eq_zero {M : Type*} [TopologicalSpace M]
    {d : Metric.closedBall (0 : ℂ) 1 → M} {c : Circle → M} (hd : Continuous d)
    (hdc : ∀ (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → d z = c u) {f : M → ℝ}
    (hf : ∀ᶠ p in 𝓝 (c 1), ContinuousAt f p)
    (h0 : ∀ᶠ p in 𝓝 (c 1), ∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 → d z = p → f p = 0) :
    ∀ᶠ u in 𝓝 (1 : Circle), f (c u) = 0 := by
  let e : Circle → Metric.closedBall (0 : ℂ) 1 := fun u => ⟨u, by simp [Circle.norm_coe]⟩
  have he : Continuous e := continuous_subtype_val.subtype_mk _
  have hde : ∀ u, d (e u) = c u := fun u => hdc _ u rfl
  have hdense : Dense {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ < 1} := by
    refine Subtype.dense_iff.2 ((closure_ball (0 : ℂ) one_ne_zero).ge.trans (closure_mono ?_))
    exact fun z hz => ⟨⟨z, Metric.ball_subset_closedBall hz⟩, mem_ball_zero_iff.1 hz, rfl⟩
  have h1 : Tendsto (fun u => d (e u)) (𝓝 1) (𝓝 (c 1)) := by
    have := (hd.comp he).tendsto 1
    rwa [Function.comp_apply, hde] at this
  filter_upwards [h1.eventually (eventually_eventually_nhds.2 (hf.and h0))] with u hu
  have h2 : Tendsto (fun z => f (d z)) (𝓝 (e u)) (𝓝 (f (c u))) := by
    have h3 := hu.self_of_nhds.1
    rw [← hde]
    exact h3.tendsto.comp (hd.tendsto _)
  have h4 : ∃ᶠ z : Metric.closedBall (0 : ℂ) 1 in 𝓝 (e u), ‖(z : ℂ)‖ < 1 :=
    mem_closure_iff_frequently.1 (hdense (e u))
  have h5 : ∃ᶠ z in 𝓝 (e u), f (d z) ∈ ({0} : Set ℝ) :=
    (h4.and_eventually ((hd.tendsto (e u)).eventually hu)).mono fun z hz => hz.2.2 z hz.1 rfl
  exact isClosed_singleton.mem_of_frequently_of_tendsto h5 h2

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ} {σ : ℝ} {g : ℕ}
  {γ : Fin g → Circle → M} {χ e Θ : EuclideanSpace ℝ (Fin 3) → M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- In a surface chart the differential of `h` vanishes on the plane. -/
theorem fderiv_comp_eq_zero_of_isSurfaceChart (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hχ : IsSurfaceChart o h χ) {y : EuclideanSpace ℝ (Fin 3)} (hy : y 2 = 0) :
    fderiv ℝ (h ∘ χ) 0 y = 0 := by
  have hd : DifferentiableAt ℝ (h ∘ χ) 0 :=
    mdifferentiableAt_iff_differentiableAt.1 ((hh.comp hχ.1).mdifferentiableAt (by simp))
  have h1 : HasDerivAt (fun t : ℝ => t • y) y 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const y
  have h2 : HasFDerivAt (h ∘ χ) (fderiv ℝ (h ∘ χ) 0) ((0 : ℝ) • y) := by
    rw [zero_smul]
    exact hd.hasFDerivAt
  refine (h2.comp_hasDerivAt 0 h1).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
    (.of_forall fun t => ?_))
  exact apply_eq_zero_of_mem hχ (by simp [hy])

/-- At a regular point of the surface it vanishes on the plane only. -/
theorem apply_two_eq_zero_of_isSurfaceChart (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hχ : IsSurfaceChart o h χ) (hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (χ 0) ≠ 0)
    {T : EuclideanSpace ℝ (Fin 3)} (hT : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (χ 0)
      (mfderiv (𝓡 3) (𝓡 3) χ 0 T) = 0) : T 2 = 0 := by
  obtain ⟨A, hA, -⟩ := hχ.2.2.1 0
  have hL : ∀ y, fderiv ℝ (h ∘ χ) 0 y =
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (χ 0) (mfderiv (𝓡 3) (𝓡 3) χ 0 y) := fun y =>
    congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L y) (mfderiv_eq_fderiv.symm.trans
      (mfderiv_comp 0 (hh.mdifferentiableAt (by simp)) (hχ.1.mdifferentiableAt (by simp))))
  by_contra hT2
  refine hreg (ContinuousLinearMap.ext fun w => ?_)
  let y : EuclideanSpace ℝ (Fin 3) := A.symm w
  have h1 := fderiv_comp_eq_zero_of_isSurfaceChart hh hχ (y := y - (y 2 / T 2) • T)
    (by simp [div_mul_cancel₀ _ hT2])
  have hLT : fderiv ℝ (h ∘ χ) 0 T = 0 := (hL T).trans hT
  rw [map_sub, map_smul, hLT, smul_zero, sub_zero, hL y] at h1
  have h2 : mfderiv (𝓡 3) (𝓡 3) χ 0 y = w := (hA _).symm.trans (A.apply_symm_apply w)
  rwa [h2] at h1

/-- A surface chart keeps the sides. -/
theorem pos_iff_of_isSurfaceChart (hχ : IsSurfaceChart o h χ) {y : EuclideanSpace ℝ (Fin 3)} :
    0 < σ * h (χ y) ↔ 0 < σ * y 2 := by
  rw [← sign_eq_one_iff, ← sign_eq_one_iff, sign_mul, sign_mul, hχ.2.2.2]

/-- **The function of the disc** near the base point of its rim. -/
theorem exists_discFunction (hσ : σ = 1 ∨ σ = -1) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hΘ : IsFan F {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ e Θ) (hχ : IsSurfaceChart o h χ)
    {j : Fin g} (hj : χ 0 = γ j 1) (hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (χ 0) ≠ 0) :
    ∃ f : M → ℝ, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ f (γ j 1) ∧
      (∀ᶠ u in 𝓝 (1 : Circle), f (γ j u) = 0) ∧ (∃ y, y 2 = 0 ∧ fderiv ℝ (f ∘ χ) 0 y ≠ 0) ∧
      (∀ᶠ p in 𝓝 (γ j 1), 0 < σ * h p → f p ≠ 0 → p ∈ Θ '' {v | 0 < σ * v 2}) ∧
      ∀ x, x 2 = 0 → Θ x = γ j 1 → ∀ᶠ v in 𝓝[{v | 0 < σ * v 2}] x, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
        (a * σ) • fanVelocity F Θ v + b • WithLp.toLp 2 (frameGradient F (f ^ 2) (Θ v)) ≠
          EuclideanSpace.single 0 1 := by
  obtain ⟨-, -, -, -, ⟨d, hd, -, hop, -⟩, -, -, -, hnear⟩ := hΘ
  obtain ⟨f, hf, hf', hfd, hfan⟩ := hnear j
  obtain ⟨hde, hdB, hdS, hdc, hneat⟩ := hd j
  have hcont : ∀ {k : M → ℝ} {p : M}, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ k p →
      ∀ᶠ q in 𝓝 p, ContinuousAt k q := fun hk =>
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 (hk.of_le (by simp))).mono
      fun q hq => hq.continuousAt
  have hrim : ∀ᶠ u in 𝓝 (1 : Circle), f (γ j u) = 0 := by
    refine eventually_apply_rim_eq_zero hde.continuous hdc (hcont hf) ?_
    filter_upwards [hfd] with p hp z hz hzp
    subst hzp
    refine hp ⟨hdB (mem_range_self z), fun hS => hz.ne ((hdS z).1 hS)⟩ fun hmem => ?_
    exact (hop.subset hmem).2 (mem_iUnion.2 ⟨j, mem_range_self z⟩)
  refine ⟨f, hf, hrim, ?_, ?_, fun x hx hxb => (hfan x hx hxb).mono fun v hv => hv.2⟩
  · obtain ⟨f', hf1, -, hfD, hcurve⟩ := hneat ⟨1, by simp⟩
    have hd1 : d j ⟨1, by simp⟩ = χ 0 := (hdc _ 1 (by simp)).trans hj.symm
    rw [hd1] at hf1 hfD hcurve
    rw [← hj] at hf hf' hfd
    have h0 : h (χ 0) = 0 := apply_eq_zero_of_mem hχ rfl
    obtain ⟨c, hc, hcS, hc0, hcd⟩ := hcurve (by simp [h0])
    obtain ⟨A, hA, -⟩ := hχ.2.2.1 0
    let T : EuclideanSpace ℝ (Fin 3) := A.symm (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c 0 (1 : ℝ))
    have hcomp : ∀ {k : M → ℝ}, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) k (χ 0) → ∀ y,
        HasFDerivAt (k ∘ χ) (fderiv ℝ (k ∘ χ) 0) 0 ∧ fderiv ℝ (k ∘ χ) 0 y =
          mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k (χ 0) (mfderiv (𝓡 3) (𝓡 3) χ 0 y) := fun {k} hk y =>
      ⟨(mdifferentiableAt_iff_differentiableAt.1
        (hk.comp 0 (hχ.1.mdifferentiableAt (by simp)))).hasFDerivAt,
        congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L y) (mfderiv_eq_fderiv.symm.trans
          (mfderiv_comp 0 hk (hχ.1.mdifferentiableAt (by simp))))⟩
    have hAT : ∀ w : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡 3) (𝓡 3) χ 0 (A.symm w) = w := fun w =>
      (hA _).symm.trans (A.apply_symm_apply w)
    have hT : ∀ {k : M → ℝ}, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) k (χ 0) →
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k (χ 0) (mfderiv (𝓡 3) (𝓡 3) χ 0 T) =
          deriv (k ∘ c) 0 := fun {k} hk => by
      have h1 : ∀ {p : M}, p = χ 0 → ∀ w : EuclideanSpace ℝ (Fin 3),
          (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k (χ 0) w : ℝ) = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k p w := by
        rintro p rfl w
        rfl
      have h2 := mfderiv_comp (0 : ℝ) (g := k) (f := c) (hc0.symm ▸ hk)
        (hc.mdifferentiableAt (by simp))
      rw [mfderiv_eq_fderiv] at h2
      refine (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k (χ 0)) (hAT _)).trans ((h1 hc0 _).trans ?_)
      exact (congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h2).symm
    have hTh : T 2 = 0 := by
      refine apply_two_eq_zero_of_isSurfaceChart hh hχ hreg
        ((hT (hh.mdifferentiableAt (by simp))).trans ?_)
      have h1 : h ∘ c = fun _ => 0 := funext fun t => by
        have h2 := hcS t
        have h3 : σ * h (c t) = 0 := le_antisymm h2.2 h2.1
        exact (mul_eq_zero.1 h3).resolve_left (by rcases hσ with rfl | rfl <;> norm_num)
      rw [h1, deriv_const]
      rfl
    have hfm : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f (χ 0) := hf.mdifferentiableAt (by simp)
    have hfm' : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f' (χ 0) := hf1.mdifferentiableAt (by simp)
    by_contra! hall
    have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hχt := hχ.1.continuous.tendsto 0
    have he := apply_eq_zero_of_forall_eq_zero (hcomp hfm 0).1 (hcomp hfm' 0).1
      (ℓ := σ • EuclideanSpace.proj (2 : Fin 3)) (e := EuclideanSpace.single 2 σ) (T := T)
      ((hχt.eventually (hcont hf1)).mono fun y hy => hy.comp hχ.1.continuous.continuousAt)
      (by rw [Function.comp_apply, hj]; exact hrim.self_of_nhds)
      ((hfD.self_of_nhds (by simp [h0])).1 (hd1 ▸ mem_range_self _)) (by simp [hσ2])
      (by simp [hTh]) (by rw [(hcomp hfm' T).2, hT hfm']; exact hcd) (hall T hTh) (by
        filter_upwards [hχt.eventually hfD, hχt.eventually hfd] with y hy1 hy2 hpos hy0
        have h1 : 0 < σ * h (χ y) := (pos_iff_of_isSurfaceChart hχ).2 (by simpa using hpos)
        refine hy2 ⟨h1.le, h1.not_ge⟩ fun hmem => ?_
        exact (hop.subset hmem).2 (mem_iUnion.2 ⟨j, (hy1 h1.le).2 hy0⟩))
    refine hf' (ContinuousLinearMap.ext fun w => ?_)
    let y : EuclideanSpace ℝ (Fin 3) := A.symm w
    have h1 := hall (y - (σ * y 2) • EuclideanSpace.single 2 σ) (by
      simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, if_true, smul_eq_mul]
      linear_combination -y 2 * hσ2)
    rw [map_sub, map_smul, he, smul_zero, sub_zero, (hcomp hfm y).2] at h1
    exact (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (χ 0)) (hAT w)).symm.trans h1
  · filter_upwards [hfd] with p hp hp0 hfp
    by_contra hmem
    exact hfp (hp ⟨hp0.le, fun hS => hp0.not_ge hS⟩ hmem)

/-- A surface chart is an open embedding. -/
theorem isOpenEmbedding_of_isSurfaceChart (hχ : IsSurfaceChart o h χ) :
    Topology.IsOpenEmbedding χ := by
  refine .of_continuous_injective_isOpenMap hχ.1.continuous hχ.2.1
    (isOpenMap_of_bijective_mfderiv (hχ.1.of_le (by simp)) fun v => ?_)
  obtain ⟨A, hA, -⟩ := hχ.2.2.1 v
  have h1 : ⇑(mfderiv (𝓡 3) (𝓡 3) χ v) = A := funext fun w => (hA w).symm
  rw [h1]
  exact A.bijective

/-- A piece of the surface is pushed off to one side, in a direction in which a given function
increases. -/
theorem exists_pushOff (hσ : σ = 1 ∨ σ = -1) (hχ : IsSurfaceChart o h χ) {κ : ℂ → M}
    (hκ : ∀ᶠ z in 𝓝 0, ContinuousAt κ z) (hκ0 : κ 0 = χ 0) (hκh : ∀ᶠ z in 𝓝 0, h (κ z) = 0)
    {f : M → ℝ} (hf : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ f (χ 0)) {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y 2 = 0) (hfy : fderiv ℝ (f ∘ χ) 0 y ≠ 0) {s : ℝ} (hs : s ≠ 0) :
    ∃ P : ℂ × ℝ → M, (∀ᶠ q in 𝓝 0, ContinuousAt P q) ∧ (∀ᶠ z in 𝓝 0, P (z, 0) = κ z) ∧
      ∀ᶠ q in 𝓝 0, 0 < q.2 → 0 < σ * h (P q) ∧ s * f (κ q.1) < s * f (P q) := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hχo := isOpenEmbedding_of_isSurfaceChart hχ
  let E := hχo.toOpenPartialHomeomorph χ
  have hE : ∀ v, E.symm (χ v) = v := fun v => E.left_inv (mem_univ v)
  have hE' : ∀ p ∈ range χ, χ (E.symm p) = p := fun p hp => by
    obtain ⟨v, rfl⟩ := hp
    rw [hE]
  have hEc : ∀ p ∈ range χ, ContinuousAt E.symm p := fun p hp =>
    E.symm.continuousAt (by simpa [E] using hp)
  have hκr : ∀ᶠ z in 𝓝 (0 : ℂ), κ z ∈ range χ :=
    hκ.self_of_nhds.eventually_mem (hκ0 ▸ hχo.isOpen_range.mem_nhds (mem_range_self 0))
  set D := fderiv ℝ (f ∘ χ) 0 with hD
  let n : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 σ +
    ((s⁻¹ - D (EuclideanSpace.single 2 σ)) / D y) • y
  have hn2 : n 2 = σ := by simp [n, hy]
  have hDn : s * D n = 1 := by
    simp only [n, map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hfy]
    rw [add_sub_cancel, mul_inv_cancel₀ hs]
  refine ⟨fun q => χ (E.symm (κ q.1) + q.2 • n), ?_, ?_, ?_⟩
  · filter_upwards [(continuous_fst.tendsto (0 : ℂ × ℝ)).eventually hκ,
      (continuous_fst.tendsto (0 : ℂ × ℝ)).eventually hκr] with q hq hqr
    have h1 : ContinuousAt (fun q : ℂ × ℝ => E.symm (κ q.1)) q :=
      (hEc _ hqr).comp (f := fun q : ℂ × ℝ => κ q.1) (hq.comp continuousAt_fst)
    exact hχ.1.continuous.continuousAt.comp (h1.add (continuousAt_snd.smul continuousAt_const))
  · filter_upwards [hκr] with z hz
    simp [hE' _ hz]
  · have hc : ContinuousAt (fun q : ℂ × ℝ => E.symm (κ q.1)) 0 :=
      (hEc _ hκr.self_of_nhds).comp (f := fun q : ℂ × ℝ => κ q.1)
        (ContinuousAt.comp (f := Prod.fst) (x := (0 : ℂ × ℝ)) hκ.self_of_nhds continuousAt_fst)
    have hc0 : E.symm (κ 0) = 0 := by rw [hκ0, hE]
    have hlim : Tendsto (fun q : ℂ × ℝ => (E.symm (κ q.1) + q.2 • n, E.symm (κ q.1))) (𝓝 0)
        (𝓝 (0, 0)) := by
      have h1 := (hc.add (continuousAt_snd.smul (continuousAt_const (y := n)))).prodMk hc
      simpa [ContinuousAt, hc0] using h1
    have hstrict : HasStrictFDerivAt (f ∘ χ) D 0 :=
      (contMDiffAt_iff_contDiffAt.1 (hf.comp 0 hχ.1.contMDiffAt)).hasStrictFDerivAt (by simp)
    have hsmall := hlim.eventually (hstrict.isLittleO.def
      (inv_pos.2 (mul_pos (abs_pos.2 hs) (add_pos_of_nonneg_of_pos (norm_nonneg n) one_pos))))
    filter_upwards [hsmall, (continuous_fst.tendsto (0 : ℂ × ℝ)).eventually hκr,
      (continuous_fst.tendsto (0 : ℂ × ℝ)).eventually hκh] with q hq hqr hqh hpos
    have h2 : E.symm (κ q.1) 2 = 0 := by
      rw [← sign_eq_zero_iff, ← hχ.2.2.2, hE' _ hqr, hqh, sign_zero]
    refine ⟨(pos_iff_of_isSurfaceChart hχ).2 ?_, ?_⟩
    · rw [PiLp.add_apply, PiLp.smul_apply, h2, hn2, zero_add, smul_eq_mul, mul_left_comm, hσ2,
        mul_one]
      exact hpos
    · have h3 : s * (f (χ (E.symm (κ q.1) + q.2 • n)) - f (κ q.1) - q.2 * D n) + q.2 =
          s * (f (χ (E.symm (κ q.1) + q.2 • n)) - f (κ q.1)) := by
        linear_combination -q.2 * hDn
      have h4 : |s * (f (χ (E.symm (κ q.1) + q.2 • n)) - f (κ q.1) - q.2 * D n)| < q.2 := by
        rw [add_sub_cancel_left, map_smul, norm_smul, Real.norm_of_nonneg hpos.le, smul_eq_mul,
          Function.comp_apply, Function.comp_apply, hE' _ hqr, Real.norm_eq_abs,
          ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at hq
        rw [abs_mul]
        nlinarith [norm_nonneg n]
      have h5 := neg_lt_of_abs_lt h4
      linarith

end FurtherProofs.KuperbergFramed
