/-
Short translations at a typical point, read in the hyperbolic plane.
-/
import Canon.Lemmas.Kleinian.Gluing.Frame
import Canon.Lemmas.Kleinian.Gluing.Join
import Canon.Lemmas.Kleinian.Gluing.SmallDisplacement
import Canon.Lemmas.Kleinian.Teichmueller.Parameter
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction

/-!
# A short translation at a typical point, in the hyperbolic plane

The half plane with base point `I` is the model of the two charts.  An element acting there as a
translation of length at most `ε` that moves `I` by at most `R` moves points at bounded distance
very little, so it commutes with a non-trivial element of the group of the domain, all of whose
points are moved at most `L` by such an element.

## Main results

* `Kleinian.Gluing.exists_join_halfPlane`: the statement.
-/

open Complex Metric Set Kleinian.Deformation Kleinian.Univalent UpperHalfPlane
open scoped MatrixGroups

noncomputable section

namespace Kleinian.Gluing

/-- The point of a chart that is the image of `w'`, seen from the point of `w`. -/
theorem recentredChart_discCoord (f : ℂ → ℂ) (w w' : ℍ) :
    recentredChart f (discCoord UpperHalfPlane.I w)
      (Port.discShift (discCoord UpperHalfPlane.I w) (discCoord UpperHalfPlane.I w')) =
        f (discCoord UpperHalfPlane.I w') := by
  rw [recentredChart, Function.comp_apply, discShift_neg_discShift
    (mem_ball_zero_iff.1 (discCoord_mem_ball _ _)) (mem_ball_zero_iff.1 (discCoord_mem_ball _ _))]

/-- For bounds `C` of the frames, `L` of the short loops of the domain and `R` of the displacement
of the typical point there are thresholds `ε` and `η`: an element which acts on the half plane of a
subdomain through the typical point as a non-trivial translation of length at most `ε`, moving
the base point by at most `R`, commutes with a non-trivial element of the group of the domain. -/
theorem exists_join_halfPlane (C : ℝ → ℝ) (L R : ℝ) :
    ∃ ε > 0, ∃ η > 0, ∀ (Γ : Subgroup SL(2, ℂ)), DiscreteTopology Γ →
      (∀ g ∈ Γ, ∀ m : ℕ, 0 < m → g ^ m = 1 → g = 1) →
      ∀ (H : Set SL(2, ℂ)) (f k φ μ : ℂ → ℂ) (g : SL(2, ℂ)) (act : ℍ → ℍ) (e : ℍ ≃ᵢ ℍ)
        (a : {x : ℝ // 0 < x}), H ⊆ Γ → TypicalFrame C η Γ f φ μ →
      (∀ w : ℍ, ∃ h ∈ H, h ≠ 1 ∧ (∀ ζ ∈ ball (0 : ℂ) 1, h 1 0 * f ζ + h 1 1 ≠ 0) ∧
        moebiusMap h '' (f '' ball 0 1) = f '' ball 0 1 ∧
        ∃ w', dist w w' ≤ L ∧ moebiusMap h (f (discCoord UpperHalfPlane.I w)) =
          f (discCoord UpperHalfPlane.I w')) →
      g ∈ Γ → DifferentiableOn ℂ k (ball 0 1) → InjOn k (ball 0 1) → k 0 = 0 →
      k '' ball 0 1 ⊆ f '' ball 0 1 →
      (∀ ζ ∈ ball (0 : ℂ) 1, g 1 0 * k ζ + g 1 1 ≠ 0) →
      (∀ w, moebiusMap g (k (discCoord UpperHalfPlane.I w)) =
        k (discCoord UpperHalfPlane.I (act w))) →
      (∀ w, e (act w) = a • e w) → (a : ℝ) ≠ 1 → |Real.log a| ≤ ε →
      dist UpperHalfPlane.I (act UpperHalfPlane.I) ≤ R →
      ∃ h ∈ H, h ≠ 1 ∧ Commute g h := by
  classical
  have hex : ∀ τ : ℝ, ∃ R' : ℝ, 0 < τ → ∀ (e : ℍ ≃ᵢ ℍ) (f : ℍ → ℍ) (a : {x : ℝ // 0 < x}) (z : ℍ),
      (∀ w, e (f w) = a • e w) → dist z (f z) ≤ R → |Real.log a| ≤ τ →
      ∃ z' : ℍ, dist z z' ≤ R' ∧ dist z' (f z') ≤ 2 * τ := fun τ => by
    by_cases hτ : 0 < τ
    · exact (exists_dist_apply_le R hτ).imp fun R' h _ => h
    · exact ⟨0, fun h => absurd h hτ⟩
  choose R' hR' using hex
  obtain ⟨τ₀, hτ₀, η, hη, hjoin⟩ := exists_join_threshold (ρA := Real.tanh (L / 2))
    (Real.tanh_lt_one _) C (fun τ => max (Real.tanh (R / 2)) (Real.tanh (R' τ / 2)))
    fun τ => max_lt (Real.tanh_lt_one _) (Real.tanh_lt_one _)
  refine ⟨τ₀, hτ₀.1, η, hη, fun Γ hdisc htf H f k φ μ g act e a hH hfr hloop hg hk hki hk0 hsub
    hpole hact hconj ha hlog hmove => ?_⟩
  have hcoord : ∀ ζ ∈ ball (0 : ℂ) 1, ∃ w, discCoord UpperHalfPlane.I w = ζ := fun ζ hζ =>
    ⟨_, discCoord_discChart _ hζ⟩
  have hI : discCoord UpperHalfPlane.I UpperHalfPlane.I = 0 := by simp [discCoord]
  have hfix : ∀ ζ ∈ ball (0 : ℂ) 1, moebiusMap g (k ζ) ≠ k ζ := fun ζ hζ hfx => by
    obtain ⟨w, rfl⟩ := hcoord ζ hζ
    rw [hact] at hfx
    have hw := congrArg (discChart UpperHalfPlane.I)
      (hki (discCoord_mem_ball _ _) (discCoord_mem_ball _ _) hfx)
    rw [discChart_discCoord, discChart_discCoord] at hw
    have h := hconj w
    rw [UpperHalfPlane.ext hw] at h
    have h' := congrArg UpperHalfPlane.im h
    rw [UpperHalfPlane.pos_real_im] at h'
    exact ha (by simpa using (mul_right_cancel₀ (e w).im_ne_zero
      (h'.symm.trans (one_mul _).symm)))
  have himage : moebiusMap g '' (k '' ball 0 1) = k '' ball 0 1 := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨ζ, hζ, rfl⟩, rfl⟩
      obtain ⟨w, rfl⟩ := hcoord ζ hζ
      exact ⟨_, discCoord_mem_ball _ _, (hact w).symm⟩
    · rintro _ ⟨ζ, hζ, rfl⟩
      obtain ⟨w, rfl⟩ := hcoord ζ hζ
      obtain ⟨v, rfl⟩ : ∃ v, act v = w := ⟨e.symm ((⟨(a : ℝ)⁻¹, inv_pos.2 a.2⟩ : {x : ℝ // 0 < x}) • e w),
        e.injective (by
          rw [hconj, e.apply_symm_apply]
          refine UpperHalfPlane.ext ?_
          simp [a.2.ne'])⟩
      exact ⟨_, mem_image_of_mem k (discCoord_mem_ball _ v), hact v⟩
  refine hjoin Γ hdisc htf H f k φ μ g hH hfr (fun v hv => ?_) hg hk hki hk0 hsub hpole hfix himage
    ?_ fun τ hτ => ?_
  · obtain ⟨w, rfl⟩ := hcoord v hv
    obtain ⟨h, hhH, hh1, hhp, hhi, w', hw', hhw⟩ := hloop w
    refine ⟨h, hhH, hh1, hhp, hhi, Port.discShift (discCoord UpperHalfPlane.I w)
      (discCoord UpperHalfPlane.I w'), ?_, ?_⟩
    · rw [norm_discShift_discCoord, dist_comm]
      exact Teichmueller.tanh_mono (by linarith)
    · rw [recentredChart_discCoord, hhw]
  · refine ⟨discCoord UpperHalfPlane.I (act UpperHalfPlane.I), ?_, ?_⟩
    · rw [norm_discCoord, dist_comm]
      exact (Teichmueller.tanh_mono (by linarith)).trans (le_max_left _ _)
    · rw [← hact, hI]
  · have hτ0 : 0 < τ := hτ₀.1.trans_le hτ.1
    obtain ⟨z, hz, hzmove⟩ := hR' τ hτ0 e act a UpperHalfPlane.I hconj hmove (hlog.trans hτ.1)
    refine ⟨discCoord UpperHalfPlane.I z, ?_,
      Port.discShift (discCoord UpperHalfPlane.I z) (discCoord UpperHalfPlane.I (act z)), ?_, ?_⟩
    · rw [norm_discCoord, dist_comm]
      exact (Teichmueller.tanh_mono (by linarith)).trans (le_max_right _ _)
    · rw [norm_discShift_discCoord, dist_comm]
      exact (Teichmueller.tanh_le_self (by positivity)).trans (by linarith)
    · rw [recentredChart_discCoord, hact]

end Kleinian.Gluing
