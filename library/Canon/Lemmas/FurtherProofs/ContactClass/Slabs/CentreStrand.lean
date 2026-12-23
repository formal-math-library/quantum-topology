/-
Legendrian curves through the centre of the disc with bands.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Slabs.Strand

/-!
# Strands at the centre

An immersed Legendrian curve that passes through the centre of the disc with bands, where its height
has an isolated critical point, consists of two strands near the centre: its angle has a limit
there.

## Main results

* `FurtherProofs.ContactClass.exists_isStrand_centre`: the two strands.
-/

open Set Function Filter Complex Topology FarFloer.Contact.BandedDisc ContactClass
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

/-- A plane curve that leaves the origin has an angle with a limit there. -/
theorem exists_angle {c : ℝ → ℂ} {u : ℝ} (hc : ContDiffAt ℝ ∞ c u) (h0 : c u = 0)
    (h1 : deriv c u ≠ 0) : ∃ (y : ℝ → ℝ) (ε : ℝ), 0 < ε ∧ ContinuousOn y (Icc u (u + ε)) ∧
      ∀ r ∈ Ioo u (u + ε), DifferentiableAt ℝ y r ∧ c r = ‖c r‖ * exp (y r * I) ∧ c r ≠ 0 := by
  let g : ℝ → ℂ := fun r => c r / deriv c u
  have hslope : Tendsto (fun r : ℝ => ((r - u)⁻¹ : ℝ) * g r) (𝓝[>] u) (𝓝 1) := by
    have h2 := ((hc.differentiableAt (by simp)).hasDerivAt.tendsto_slope.mono_left
      (nhdsWithin_mono u fun r (hr : u < r) => hr.ne')).div_const (deriv c u)
    rw [div_self h1] at h2
    refine h2.congr fun r => ?_
    rw [slope_def_module, h0, sub_zero, real_smul, mul_div_assoc]
  have hre : ∀ᶠ r in 𝓝[>] u, 0 < (g r).re := by
    filter_upwards [hslope.eventually ((isOpen_lt continuous_const continuous_re).mem_nhds
      (show (0 : ℝ) < (1 : ℂ).re by simp)), self_mem_nhdsWithin] with r hr hur
    rw [re_ofReal_mul] at hr
    exact (mul_pos_iff_of_pos_left (inv_pos.2 (sub_pos.2 hur))).1 hr
  obtain ⟨ε, hε, h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (hre.and (nhdsWithin_le_nhds
    ((hc.of_le (m := 1) (by simp)).eventually (by simp))))
  have hd : ∀ r ∈ Ioc u ε, DifferentiableAt ℝ (fun r => arg (deriv c u) + arg (g r)) r :=
    fun r hr => by
      have h2 : DifferentiableAt ℝ g r := ((h hr).2.differentiableAt (by simp)).div_const _
      have h3 := (h2.hasDerivAt.clog_real (Or.inl (h hr).1))
      have h4 := (imCLM.hasFDerivAt.comp_hasDerivAt r h3).differentiableAt
      exact (differentiableAt_const _).add (h4.congr_of_eventuallyEq
        (Eventually.of_forall fun r => (log_im (g r)).symm))
  refine ⟨fun r => arg (deriv c u) + arg (g r), ε - u, sub_pos.2 hε, fun r hr => ?_, fun r hr => ?_⟩
  · rw [add_sub_cancel] at hr ⊢
    rcases hr.1.eq_or_lt with rfl | hur
    · refine (continuousWithinAt_const.add ?_).mono Icc_subset_Ici_self
      rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, show g u = 0 by simp [g, h0],
        arg_zero, ← arg_one]
      refine ((continuousAt_arg one_mem_slitPlane).tendsto.comp hslope).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
        using arg_real_mul _ (inv_pos.2 (sub_pos.2 hr))
    · exact (hd r ⟨hur, hr.2⟩).continuousAt.continuousWithinAt
  · rw [add_sub_cancel] at hr
    have h2 : c r = deriv c u * g r := (mul_div_cancel₀ _ h1).symm
    refine ⟨hd r (Ioo_subset_Ioc_self hr), ?_, fun h3 => ?_⟩
    · conv_lhs => rw [h2, ← norm_mul_exp_arg_mul_I (deriv c u), ← norm_mul_exp_arg_mul_I (g r)]
      rw [h2, norm_mul, ofReal_mul, ofReal_add, add_mul, exp_add]
      ring
    · have h4 := (h (Ioo_subset_Ioc_self hr)).1
      simp [g, h3] at h4

variable {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] {B : BandedPlane e Y} [IsManifold (𝓡 2) ∞ Y]
  {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} {C : ℝ} {p : ℝ → Y} {t : ℝ → ℝ}

/-- A curve in the disc is a strand with its angle. -/
theorem isStrand_of_angle (hB : B.IsLiouville lam) {a b : ℝ} {c : ℝ → ℂ} {y : ℝ → ℝ}
    (hy : ContinuousOn y (Icc a b))
    (hc : ∀ r ∈ Ioo a b, DifferentiableAt ℝ y r ∧ c r = ‖c r‖ * exp (y r * I) ∧ c r ≠ 0)
    (hcd : ∀ r ∈ Ioo a b, DifferentiableAt ℝ c r ∧ normSq (c r) < 9 / 2)
    (hp : ∀ r ∈ Ioo a b, p r = B.disc (c r))
    (hleg : ∀ r ∈ Ioo a b, C * deriv t r = -lam (p r) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 2) p r (1 : ℝ)])
    (h0 : ∀ r ∈ Ioo a b, 0 ≤ B.height (p r)) (ht : ∀ r ∈ Ioo a b, deriv t r ≠ 0) :
    IsStrand B C p t a b y fun r => exitSize (5 - normSq (c r)) := by
  let z : ℝ → ℂ := fun r => y r + (5 - normSq (c r) : ℝ) * I
  have him : ∀ r, (z r).im = 5 - normSq (c r) := fun r => by simp [z]
  have hre : ∀ r, (z r).re = y r := fun r => by simp [z]
  have hpos : ∀ r ∈ Ioo a b, 0 < normSq (c r) := fun r hr => normSq_pos.2 (hc r hr).2.2
  have hzc : ∀ r ∈ Ioo a b, endMap d 0 (z r) = c r := fun r hr => by
    conv_rhs => rw [(hc r hr).2.1]
    rw [endMap, him, hre, sub_sub_cancel, exp_add, normSq_eq_norm_sq, Real.log_pow, Nat.cast_two,
      mul_div_cancel_left₀ _ two_ne_zero, ← ofReal_exp, Real.exp_log (norm_pos_iff.2 (hc r hr).2.2)]
    simp
  have hn : ∀ r ∈ Ioo a b, DifferentiableAt ℝ (fun r => normSq (c r)) r := fun r hr => by
    simp only [normSq_eq_norm_sq]
    exact (hcd r hr).1.norm_sq ℝ
  have hzd : ∀ r ∈ Ioo a b, DifferentiableAt ℝ z r := fun r hr =>
    (ofRealCLM.differentiableAt.comp r (hc r hr).1).add
      ((ofRealCLM.differentiableAt.comp r ((hn r hr).const_sub 5)).mul_const I)
  have hcon : ∀ r ∈ Ioo a b, π * (0 : ℕ) / d + contraction (z r).im * (z r).re = y r :=
    fun r hr => by
      rw [him, hre, contraction_of_le (by linarith [(hcd r hr).2]) (by linarith [hpos r hr])]
      simp
  refine ⟨hy, fun r hr => ?_, fun r hr => ?_⟩
  · exact ((hasDerivAt_exitSize (by linarith [(hcd r hr).2]) (by linarith [hpos r hr])).continuousAt
      |>.comp (f := fun r => 5 - normSq (c r))
        ((hn r hr).const_sub 5).continuousAt).continuousWithinAt
  · have h1 : (z r).im ∈ Ioo 0 5 := by
      rw [him]
      constructor <;> linarith [hpos r hr, (hcd r hr).2]
    have h2 : (z r).im < 1 / 2 → |(z r).re| < π / (2 * d) := fun h => by
      rw [him] at h
      linarith [(hcd r hr).2]
    refine ⟨⟨0, z r, h1, h2, by rw [hzc r hr, hp r hr], (hcon r hr).symm, by rw [him]⟩, ht r hr, ?_⟩
    have h3 := hasDerivAt_direction (j := 0) hB (hzd r hr).hasDerivAt
      (eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun x hx => by rw [hzc x hx, hp x hx]) h1 h2
      (h0 r hr)
    rw [him] at h3
    rw [hleg r hr, neg_neg]
    exact h3.congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun x hx => (hcon x hx).symm)

/-- **Strands at the centre.**  An immersed Legendrian curve through the centre of the disc consists
of two strands near the centre. -/
theorem exists_isStrand_centre (hB : B.IsLiouville lam) {u : ℝ}
    (hp : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ p u)
    (hleg : ∀ᶠ r in 𝓝 u, C * deriv t r = -lam (p r) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 2) p r (1 : ℝ)])
    (h0 : ∀ᶠ r in 𝓝 u, 0 ≤ B.height (p r)) (ht : ∀ᶠ r in 𝓝[≠] u, deriv t r ≠ 0)
    (hpu : p u = B.disc 0) (hpu' : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) p u (1 : ℝ) ≠ 0) :
    ∃ ε > 0, (∃ y v, IsStrand B C p t u (u + ε) y v) ∧ ∃ y v, IsStrand B C p t (u - ε) u y v := by
  have hd := B.isLocalDiffeomorphAt_disc 0 (by simp)
  obtain ⟨c, hc, hcu, hpc⟩ := exists_lift hd hp hpu
  have hc' : deriv c u ≠ 0 := fun h => hpu' (by
    rw [mfderiv_curve (hc.differentiableAt (by simp)).hasDerivAt (by rwa [hcu]) hpc, h]
    exact map_zero _)
  obtain ⟨y, ε₁, hε₁, hy, hyc⟩ := exists_angle hc hcu hc'
  -- the other side
  have h2u : 2 * u - u = u := by ring
  obtain ⟨x, ε₂, hε₂, hx, hxc⟩ := exists_angle (c := fun r => c (2 * u - r)) (u := u)
    (ContDiffAt.comp u (by rwa [h2u]) (by fun_prop)) (by rwa [h2u]) (by
      rw [deriv_comp_const_sub, h2u]
      exact neg_ne_zero.2 hc')
  have hev := ((((hc.of_le (m := 1) (by simp)).eventually (by simp)).and hleg).and (h0.and hpc)).and
    ((hc.continuousAt.eventually ((isOpen_lt continuous_normSq continuous_const).mem_nhds
      (show normSq (c u) < 9 / 2 by rw [hcu]; norm_num))).and (eventually_nhdsWithin_iff.1 ht))
  obtain ⟨ε₀, hε₀, h⟩ := (nhds_basis_Icc_pos u).eventually_iff.1 hev
  set ε := min ε₀ (min ε₁ ε₂) with hε
  have h3 : ε ≤ ε₀ := min_le_left _ _
  have h4 : ε ≤ ε₁ := (min_le_right _ _).trans (min_le_left _ _)
  have h5 : ε ≤ ε₂ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, by positivity, ⟨y, _, isStrand_of_angle hB (c := c) (hy.mono (Icc_subset_Icc le_rfl
    (by linarith))) (fun r hr => hyc r ⟨hr.1, by linarith [hr.2]⟩) ?_ ?_ ?_ ?_ ?_⟩,
    fun r => x (2 * u - r), _, isStrand_of_angle hB (c := c) (hx.comp (by fun_prop)
      fun r hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩) (fun r hr => by
        have h6 := hxc (2 * u - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
        rw [sub_sub_cancel] at h6
        exact ⟨h6.1.comp r (by fun_prop), h6.2⟩) ?_ ?_ ?_ ?_ ?_⟩
  all_goals
    intro r hr
    obtain ⟨⟨⟨h6, h7⟩, h8, h9⟩, h10, h11⟩ :=
      h (show r ∈ Icc (u - ε₀) (u + ε₀) from ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    first
      | exact ⟨h6.differentiableAt (by simp), h10⟩
      | exact h9
      | exact h7
      | exact h8
      | exact h11 hr.1.ne'
      | exact h11 hr.2.ne

end FurtherProofs.ContactClass
