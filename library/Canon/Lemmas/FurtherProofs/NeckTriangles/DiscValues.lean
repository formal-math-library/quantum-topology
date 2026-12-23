/-
Functions on a disc with small boundary values that are holomorphic off a closed set.
-/
import Canon.FloerAnalysis.Triangle
import Canon.Lemmas.FloerAnalysis.TRI.Positivity
import Canon.Lemmas.HeegaardFloer.CurveFamily
import Canon.Lemmas.HeegaardFloer.Degree
import Canon.Lemmas.HeegaardFloer.ModuliTransport
import Canon.Lemmas.FurtherProofs.LightFloer.FloerAnalysis.Triangle.TorusClass
import Canon.Lemmas.FurtherProofs.LightFloer.FloerAnalysis.Triangle.TorusTripleCurves
import Canon.Lemmas.RiemannSurface.AngleTorusSurface
import Canon.Surface.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Functions with small boundary values

A continuous function on a closed disc does not take a value away from which its boundary values
stay in a disc, when it is holomorphic near the points where it takes it: it does not wind about the
value.  So a map of the disc to the torus with boundary values near a point that is off the closed
set `N`, holomorphic where its values are off `N`, has no value in `N`.

## Main results

* `FurtherProofs.NeckTriangles.apply_ne_of_sphere`: the missing value.
* `FurtherProofs.NeckTriangles.proj_notMem_of_sphere`: the missing set.
-/

open Set Metric Topology Filter HeegaardFloer HeegaardFloer.ModelDisk FloerAnalysis

noncomputable section

namespace FurtherProofs.NeckTriangles

variable {F : ℂ → ℂ} {a w : ℂ} {ρ η : ℝ}

/-- **A missing value.**  A function on a closed disc with boundary values within `η` of `w`, which
is holomorphic where its value is `p`, farther than `η` from `w`, does not take this value. -/
theorem apply_ne_of_sphere (hρ : 0 < ρ) (hF : ContinuousOn F (closedBall a ρ))
    (hbd : ∀ z ∈ sphere a ρ, dist (F z) w ≤ η) {p : ℂ} (hp : η < dist p w)
    (hhol : ∀ z ∈ ball a ρ, F z = p → AnalyticAt ℂ F z) {z : ℂ} (hz : z ∈ closedBall a ρ) :
    F z ≠ p := by
  intro hzp
  -- the function on the unit disc
  set g : ℂ → ℂ := fun y => F (a + ρ * y) - p with hg
  have hdist : ∀ y : ℂ, dist (a + ρ * y) a = ρ * ‖y‖ := fun y => by
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have hmap : ∀ y ∈ closedBall (0 : ℂ) 1, a + ρ * y ∈ closedBall a ρ := fun y hy => by
    rw [mem_closedBall, hdist]
    exact mul_le_of_le_one_right hρ.le (mem_closedBall_zero_iff.1 hy)
  have hgc : ContinuousOn g (closedBall 0 1) :=
    (hF.comp (by fun_prop) hmap).sub continuousOn_const
  have hwp : w - p ≠ 0 := sub_ne_zero.2 fun h => by
    rw [h, dist_self] at hp
    obtain ⟨y, hy⟩ := (NormedSpace.sphere_nonempty (E := ℂ) (x := a)).2 hρ.le
    linarith [(hbd y hy).trans' dist_nonneg]
  have hone : ∀ y : ℂ, ‖y‖ = 1 → ‖g y / (w - p) - 1‖ < 1 := fun y hy => by
    have h : g y / (w - p) - 1 = (F (a + ρ * y) - w) / (w - p) := by
      rw [hg]
      field_simp
      ring
    rw [h, norm_div, div_lt_one (norm_pos_iff.2 hwp), ← dist_eq_norm, ← dist_eq_norm, dist_comm w]
    exact (hbd _ (by rw [mem_sphere, hdist, hy, mul_one])).trans_lt hp
  have hre : ∀ y : ℂ, ‖y‖ = 1 → 0 < (g y / (w - p)).re := fun y hy => by
    have h := (abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt (hone y hy))).1
    rw [Complex.sub_re, Complex.one_re] at h
    linarith
  have hgbd : ∀ y : ℂ, ‖y‖ = 1 → g y ≠ 0 := fun y hy h => by
    have := hre y hy
    rw [h, zero_div, Complex.zero_re] at this
    exact this.false
  -- it does not wind
  have hwind : HasWinding g 0 := by
    have h := (hasWinding_const hwp).mul (hasWinding_of_re_pos (u := fun y => g y / (w - p))
      ((hgc.mono sphere_subset_closedBall).div_const _) hre)
    exact (add_zero (0 : ℤ)) ▸ h.congr fun y _ => mul_div_cancel₀ _ hwp
  -- its zeros are isolated
  have han : ∀ y ∈ ball (0 : ℂ) 1, g y = 0 → AnalyticAt ℂ g y := fun y hy h => by
    have hb : a + ρ * y ∈ ball a ρ := by
      rw [mem_ball, hdist]
      exact mul_lt_of_lt_one_right hρ (mem_ball_zero_iff.1 hy)
    exact ((hhol _ hb (sub_eq_zero.1 h)).comp_of_eq (f := fun y : ℂ => a + ρ * y)
      (analyticAt_const.add (analyticAt_const.mul analyticAt_id)) rfl).sub analyticAt_const
  have hisol : ∀ y ∈ closedBall (0 : ℂ) 1, g y = 0 → ∀ᶠ x in 𝓝[≠] y, g x ≠ 0 := fun y hy h =>
    Polygon.eventually_ne_zero_of_dichotomy hgc hgbd
      (fun x hx hx0 => (han x hx hx0).eventually_eq_zero_or_eventually_ne_zero) hy h
  have hfin : {y ∈ closedBall (0 : ℂ) 1 | g y = 0}.Finite := by
    refine ((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      (hgc.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton)
      inter_subset_left).finite ?_
    rw [isDiscrete_iff_discreteTopology, discreteTopology_subtype_iff]
    rintro y ⟨hyc, hy⟩
    rw [inf_principal_eq_bot]
    filter_upwards [hisol y hyc hy] with x hx hmem
    exact hx hmem.2
  have hcard : (hfin.toFinset.card : ℤ) ≤ 0 := by
    refine card_le_of_hasWinding hgc (fun y hy => by simp [mem_closedBall_zero_iff.1 hy])
      (fun y hy => ?_) hwind
    obtain ⟨hyc, hy0⟩ := hfin.mem_toFinset.1 hy
    have hlt : ‖y‖ < 1 := (mem_closedBall_zero_iff.1 hyc).lt_of_ne fun e => hgbd y e hy0
    have hany := han y (mem_ball_zero_iff.2 hlt) hy0
    obtain ⟨k, c, hc, hc0, hpow⟩ := hany.exists_eventuallyEq_pow_smul_nonzero_iff.2 fun h => by
      obtain ⟨x, hx, hx'⟩ := ((h.filter_mono (nhdsWithin_le_nhds (s := {y}ᶜ))).and
        (hisol y hyc hy0)).exists
      exact hx' hx
    refine ⟨hlt, k, c, Nat.pos_of_ne_zero fun hk => hc0 ?_, hc.continuousAt, hc0, hpow⟩
    simpa [hk, hy0] using hpow.self_of_nhds.symm
  have hmem : (z - a) / ρ ∈ hfin.toFinset := by
    have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    refine hfin.mem_toFinset.2 ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le,
        div_le_one hρ]
      exact mem_closedBall_iff_norm.1 hz
    · rw [hg]
      simp only
      rw [mul_div_cancel₀ _ hρ', add_sub_cancel, hzp, sub_self]
  have := Finset.card_pos.2 ⟨_, hmem⟩
  omega

/-- **A missing set.**  Let a map to the torus of a closed disc have a lift `F` and boundary values
over the disc of radius `η` about `w`, which is off the closed set `N`.  If it is holomorphic where
its values are off `N`, it has no value in `N`. -/
theorem proj_notMem_of_sphere (hρ : 0 < ρ) (hη : η ≤ 1) {N : Set AngleTorus} (hN : IsClosed N)
    (hwN : ∀ y ∈ closedBall w η, AngleTorus.proj y ∉ N) (hF : ContinuousOn F (closedBall a ρ))
    (hbd : ∀ z ∈ sphere a ρ, AngleTorus.proj (F z) ∈ AngleTorus.proj '' closedBall w η)
    (hhol : ∀ z ∈ ball a ρ, AngleTorus.proj (F z) ∉ N → AnalyticAt ℂ F z) {z : ℂ}
    (hz : z ∈ closedBall a ρ) : AngleTorus.proj (F z) ∉ N := by
  have hπ := Real.pi_gt_three
  -- the point over which the boundary values are
  obtain ⟨z₀, hz₀⟩ := (NormedSpace.sphere_nonempty (E := ℂ) (x := a)).2 hρ.le
  obtain ⟨w₀, hw₀, hw₀'⟩ := hbd z₀ hz₀
  set b : ℂ := F z₀ - w₀ with hb
  have hshift : ∀ y, AngleTorus.proj (y + b) = AngleTorus.proj y := fun y => by
    have := TorusTriple.proj_add_eq' hw₀' (y - w₀)
    rw [add_sub_cancel] at this
    rw [this, hb]
    ring_nf
  have hnear : ∀ z ∈ sphere a ρ, dist (F z) (w + b) ≤ 3 / 2 → dist (F z) (w + b) ≤ η := by
    intro z hz hzw
    obtain ⟨w₁, hw₁, hw₁'⟩ := hbd z hz
    have hlt : ‖w₁ + b - F z‖ < 2 * Real.pi := by
      have h1 : dist (w₁ + b) (w + b) ≤ η := (dist_add_right _ _ _).trans_le hw₁
      rw [← dist_eq_norm]
      linarith [dist_triangle_right (w₁ + b) (F z) (w + b)]
    rw [← TorusTriangle.eq_of_proj_eq' (a := w₁ + b) (b := F z)
      ((Complex.abs_re_le_norm (w₁ + b - F z)).trans_lt hlt)
      ((Complex.abs_im_le_norm (w₁ + b - F z)).trans_lt hlt) ((hshift w₁).trans hw₁')]
    exact (dist_add_right _ _ _).trans_le hw₁
  have hsph : ∀ z ∈ sphere a ρ, dist (F z) (w + b) ≤ η := by
    have hpre : IsPreconnected (F '' sphere a ρ) :=
      (isPreconnected_sphere (by simp) a ρ).image _ (hF.mono sphere_subset_closedBall)
    have h := hpre.subset_left_of_subset_union (u := ball (w + b) (3 / 2))
      (v := (closedBall (w + b) (3 / 2))ᶜ) isOpen_ball isClosed_closedBall.isOpen_compl
      (disjoint_compl_right.mono_left ball_subset_closedBall) ?_ ?_
    · exact fun z hz => hnear z hz (mem_ball.1 (h (mem_image_of_mem F hz))).le
    · rintro _ ⟨z, hz, rfl⟩
      by_cases hzw : dist (F z) (w + b) ≤ 3 / 2
      · exact Or.inl (mem_ball.2 ((hnear z hz hzw).trans_lt (by linarith)))
      · exact Or.inr fun h => hzw (mem_closedBall.1 h)
    · refine ⟨F z₀, mem_image_of_mem F hz₀, mem_ball.2 ?_⟩
      have h0 : dist (F z₀) (w + b) = dist w₀ w := by
        rw [← dist_add_right w₀ w b, hb, add_sub_cancel]
      linarith [mem_closedBall.1 hw₀]
  -- the values are near that point or over the set
  have hcover : F '' closedBall a ρ ⊆ closedBall (w + b) η ∪ AngleTorus.proj ⁻¹' N := by
    rintro _ ⟨y, hy, rfl⟩
    by_contra h
    simp only [mem_union, not_or, mem_closedBall, not_le, mem_preimage] at h
    exact apply_ne_of_sphere hρ hF hsph h.1 (fun x hx hxy => hhol x hx (hxy ▸ h.2)) hy rfl
  have hdisj : ∀ y ∈ closedBall (w + b) η, AngleTorus.proj y ∉ N := fun y hy => by
    have h := hwN (y - b) (by
      rw [mem_closedBall, ← dist_add_right _ _ b, sub_add_cancel]
      exact hy)
    rwa [← hshift, sub_add_cancel] at h
  rcases isPreconnected_iff_subset_of_disjoint_closed.1
    ((convex_closedBall a ρ).isPreconnected.image F hF) _ _ isClosed_closedBall
    (hN.preimage AngleTorus.continuous_proj) hcover
    (eq_empty_of_forall_notMem fun y hy => hdisj y hy.2.1 hy.2.2) with h | h
  · exact hdisj _ (h (mem_image_of_mem F hz))
  · exact absurd (h (mem_image_of_mem F (sphere_subset_closedBall hz₀)))
      (hdisj _ (hsph z₀ hz₀))

end FurtherProofs.NeckTriangles

end
