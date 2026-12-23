/-
Automorphisms of the Riemann sphere with three fixed points.
-/
import Canon.Lemmas.RiemannSurface.SphereCharts
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Automorphisms of the Riemann sphere with three fixed points

An automorphism of the Riemann sphere that fixes `0` and `∞` is a multiplication by a number.

## Main result

* `Published2.LinkFloer.Moves.eq_self_of_fixed`: an automorphism that fixes `0`, `∞` and a further
  point is the identity.
-/

open Canon.Models.RiemannSphereOnePoint Filter Topology
open scoped Manifold ContDiff

namespace Published2.LinkFloer.Moves

attribute [local instance] sphereChartedSpace sphere_isManifold

/-- An automorphism of the sphere that fixes `∞` is given by an entire function. -/
theorem exists_entire (e : OnePoint ℂ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ)
    (h : e OnePoint.infty = OnePoint.infty) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ z : ℂ, e z = (f z : OnePoint ℂ) := by
  have hne : ∀ z : ℂ, e z ≠ OnePoint.infty := fun z hz =>
    OnePoint.coe_ne_infty z (e.injective (hz.trans h.symm))
  have hf : ∀ z : ℂ, ((chartZero (e z) : ℂ) : OnePoint ℂ) = e z := fun z => by
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hne z)
    rw [← hw, chartZero_coe]
  refine ⟨fun z => chartZero (e z), fun z => ?_, fun z => (hf z).symm⟩
  have hd := (e.contMDiff.mdifferentiable (by simp) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e) (z : OnePoint ℂ)
  rw [mdifferentiableAt_iff] at hd
  have h2 := hd.2
  simp only [mfld_simps] at h2
  have hc : chartAt ℂ (e (z : OnePoint ℂ)) = chartZero := by rw [← hf z]; rfl
  rw [hc] at h2
  change DifferentiableWithinAt ℂ (fun w : ℂ => chartZero (e w)) Set.univ
    (chartZero (z : OnePoint ℂ)) at h2
  rwa [chartZero_coe, differentiableWithinAt_univ] at h2

/-- Near `∞` such an automorphism is Lipschitz in the coordinate `1 / z`. -/
theorem exists_le_norm (e : OnePoint ℂ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ)
    (h : e OnePoint.infty = OnePoint.infty) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ w : ℂ in 𝓝 0, ‖chartInfty (e (chartInfty.symm w))‖ ≤ C * ‖w‖ := by
  have hd := (e.contMDiff.mdifferentiable (by simp) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e)
    (OnePoint.infty : OnePoint ℂ)
  rw [mdifferentiableAt_iff] at hd
  have h2 := hd.2
  simp only [mfld_simps] at h2
  rw [h] at h2
  change DifferentiableWithinAt ℂ (fun w : ℂ => chartInfty (e (chartInfty.symm w))) Set.univ
    (chartInfty (OnePoint.infty : OnePoint ℂ)) at h2
  have h0 : chartInfty (OnePoint.infty : OnePoint ℂ) = 0 := by
    rw [chartInfty_apply, sphereInv_infty, chartZero_coe]
  have h1 : chartInfty (e (chartInfty.symm 0)) = 0 := by
    rw [chartInfty_symm_apply, sphereInv_zero, h, h0]
  rw [h0, differentiableWithinAt_univ] at h2
  obtain ⟨C, hC, hC'⟩ := h2.isBigO_sub.exists_pos
  refine ⟨C, hC, ?_⟩
  simpa [h1] using hC'.bound

/-- An automorphism of the sphere that fixes `0`, `∞` and a further point is the identity. -/
theorem eq_self_of_fixed (e : OnePoint ℂ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ)
    (h : e OnePoint.infty = OnePoint.infty) (h0 : e ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ))
    {a : ℂ} (ha : a ≠ 0) (h1 : e (a : OnePoint ℂ) = (a : OnePoint ℂ)) (x : OnePoint ℂ) :
    e x = x := by
  obtain ⟨f, hf, hfe⟩ := exists_entire e h
  have hf0 : f 0 = 0 := OnePoint.coe_injective ((hfe 0).symm.trans h0)
  have hfa : f a = a := OnePoint.coe_injective ((hfe a).symm.trans h1)
  obtain ⟨C, hC, hb⟩ := exists_le_norm e.symm (by rw [← h, e.symm_apply_apply, h])
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hb
  have hgrow : ∀ z, ‖f z‖ ≤ C * ‖z‖ + ε⁻¹ := by
    intro z
    by_cases hz : ‖f z‖ ≤ ε⁻¹
    · exact hz.trans (le_add_of_nonneg_left (by positivity))
    have hfz : 0 < ‖f z‖ := (inv_pos.2 hε).trans (not_le.1 hz)
    have hz0 : z ≠ 0 := fun h => by simp [h, hf0] at hfz
    have hz1 := hb (y := (f z)⁻¹) (by
      rw [dist_zero_right, norm_inv]
      exact inv_lt_of_inv_lt₀ hε (not_le.1 hz))
    rw [chartInfty_symm_apply, sphereInv_coe_of_ne (inv_ne_zero (norm_pos_iff.1 hfz)), inv_inv,
      ← hfe, e.symm_apply_apply, chartInfty_apply, sphereInv_coe_of_ne hz0, chartZero_coe, norm_inv,
      norm_inv, ← div_eq_mul_inv, inv_le_iff_one_le_mul₀ (norm_pos_iff.2 hz0), div_mul_eq_mul_div,
      one_le_div₀ hfz] at hz1
    exact hz1.trans (le_add_of_nonneg_right (inv_pos.2 hε).le)
  have hd : Differentiable ℂ (dslope f 0) := fun z =>
    ((Complex.differentiableOn_dslope univ_mem).2 hf.differentiableOn).differentiableAt univ_mem
  have hbd : Bornology.IsBounded (Set.range (dslope f 0)) := by
    obtain ⟨B, hB⟩ :=
      ((isCompact_closedBall (0 : ℂ) 1).image hd.continuous).isBounded.exists_norm_le
    refine isBounded_iff_forall_norm_le.2 ⟨max B (C + ε⁻¹), ?_⟩
    rintro _ ⟨z, rfl⟩
    by_cases hz : ‖z‖ ≤ 1
    · exact (hB _ ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩).trans (le_max_left _ _)
    have hz0 : z ≠ 0 := fun h => hz (by simp [h])
    refine le_trans ?_ (le_max_right _ _)
    rw [dslope_of_ne _ hz0, slope_def_field, hf0, sub_zero, sub_zero, norm_div,
      div_le_iff₀ (norm_pos_iff.2 hz0)]
    have h3 : ε⁻¹ ≤ ε⁻¹ * ‖z‖ := le_mul_of_one_le_right (inv_pos.2 hε).le (not_le.1 hz).le
    linarith [hgrow z]
  have hconst : ∀ z, z ≠ 0 → f z = z := fun z hz => by
    have := hd.apply_eq_apply_of_bounded hbd z a
    rw [dslope_of_ne _ hz, dslope_of_ne _ ha, slope_def_field, slope_def_field, hf0, hfa, sub_zero,
      sub_zero, sub_zero, div_self ha, div_eq_one_iff_eq hz] at this
    exact this
  induction x using OnePoint.rec with
  | infty => exact h
  | coe z =>
    rcases eq_or_ne z 0 with rfl | hz
    · exact h0
    · rw [hfe, hconst z hz]

end Published2.LinkFloer.Moves
