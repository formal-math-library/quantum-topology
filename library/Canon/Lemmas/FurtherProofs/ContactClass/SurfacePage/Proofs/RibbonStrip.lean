/-
Strips across ribbons about loops on a surface.
-/
import Canon.Lemmas.FloerAnalysis.HS.Proofs.OrientedTriangle
import Canon.Lemmas.FloerAnalysis.ISO.BandCoordinates
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.StripChange
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.Transfer

/-!
# Strips across ribbons

The middle of a loop on a surface is in a strip, whose middle line is a part of the loop.  A ribbon
about the loop is crossed there by the same strip with other coordinates, in which a given line
through the middle is the diagonal.

## Main definitions

* `FurtherProofs.ContactClass.ribbonStrip T c t`: the strip across a ribbon.

## Main results

* `FurtherProofs.ContactClass.hasLocalDegree_of_signedArea_pos`: strips of positive area.
* `FurtherProofs.ContactClass.hasLocalDegree_ribbonStrip`: strips across ribbons are positive.
-/

open Set Function Filter Topology FloerAnalysis FloerAnalysis.Contact HeegaardFloer
open HeegaardFloer.ModelDisk
open Isotopy (bandDeriv)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type*}

/-- The strip across a ribbon of radius `t` in which the line of slope `c` is the diagonal. -/
def ribbonStrip (T : ℝ × ℝ → S) (c t : ℝ) (z : ℂ) : S :=
  T (1 / 2 + t * (2 * z.re - 1), c * t * z.im)

/-- The lines across a strip. -/
theorem ribbonStrip_image_line (T : ℝ × ℝ → S) (c : ℝ) {t μ : ℝ} (ht : 0 < t)
    (hμ : μ ∈ Icc (0 : ℝ) 1) : ribbonStrip T c t '' {z ∈ closedStrip | z.im = μ * (2 * z.re - 1)} =
      (fun s => T (1 / 2 + s, c * μ * s)) '' Icc (-t) t := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, ⟨hz, hzμ⟩, rfl⟩
    refine ⟨t * (2 * z.re - 1), ?_, ?_⟩
    · constructor <;> nlinarith [hz.1.1, hz.1.2]
    · simp only [ribbonStrip, hzμ]
      congr 2
      exact mul_mul_mul_comm _ _ _ _
  · rintro _ ⟨s, hs, rfl⟩
    have h1 : s / t ∈ Icc (-1 : ℝ) 1 := ⟨by rw [le_div_iff₀ ht]; linarith [hs.1],
      by rw [div_le_iff₀ ht]; linarith [hs.2]⟩
    have h2 : |μ * (s / t)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hμ.1]
      exact mul_le_one₀ hμ.2 (abs_nonneg _) (abs_le.2 h1)
    refine ⟨⟨(s / t + 1) / 2, μ * (s / t)⟩, ⟨⟨⟨?_, ?_⟩, abs_le.1 h2⟩, ?_⟩, ?_⟩
    · exact div_nonneg (neg_le_iff_add_nonneg.1 h1.1) zero_le_two
    · exact (div_le_one₀ zero_lt_two).2 (le_sub_iff_add_le.1 (h1.2.trans (by norm_num)))
    · ring
    · have h3 : t * (2 * ((s / t + 1) / 2) - 1) = s := by field_simp; exact add_sub_cancel_right _ _
      have h4 : c * t * (μ * (s / t)) = c * μ * s := by field_simp
      simp only [ribbonStrip, h3, h4]

/-- Strips across thin ribbons are near the middle. -/
theorem eventually_ribbonStrip_mem {T : ℝ × ℝ → S} {c : ℝ} (hc : 0 < c) {N : Set S}
    (h : ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)), T p ∈ N) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ z ∈ closedStrip, ribbonStrip T c t z ∈ N := by
  obtain ⟨δ, hδ, hδN⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [Ioo_mem_nhdsGT hδ, Ioo_mem_nhdsGT (div_pos hδ hc)] with t h1 h2 z hz
  have h3 : c * t < δ := (lt_div_iff₀' hc).1 h2.2
  have h4 : |2 * z.re - 1| ≤ 1 := abs_le.2 ⟨by linarith [hz.1.1], sub_le_iff_le_add.2
      ((two_mul _).trans_le (add_le_add hz.1.2 hz.1.2))⟩
  refine hδN ?_
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_cancel_left, sub_zero, abs_mul, abs_mul,
    abs_of_pos h1.1, abs_of_pos (mul_pos hc h1.1)]
  exact max_lt ((mul_le_of_le_one_right h1.1.le h4).trans_lt h1.2)
    ((mul_le_of_le_one_right (mul_pos hc h1.1).le (abs_le.2 hz.2)).trans_lt h3)

variable [TopologicalSpace S] [ChartedSpace ℂ S]

/-- A strip with positive area has local degree one. -/
theorem hasLocalDegree_of_signedArea_pos {T : ℝ × ℝ → S}
    (hT : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ T (1 / 2, 0))
    (hpos : 0 < signedArea (bandDeriv T (1 / 2, 0) ((1 : ℝ), (0 : ℝ)))
      (bandDeriv T (1 / 2, 0) ((0 : ℝ), (1 : ℝ)))) :
    HasLocalDegree (fun z : ℂ => T (z.re, z.im)) (1 / 2) 1 := by
  have hid : HasLocalDegree (id : ℂ → ℂ) (1 / 2) 1 := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have h1 : HasWinding (fun _ : ℂ => (r : ℂ)) 0 :=
      hasWinding_of_re_pos continuousOn_const fun z hz => by simpa using hr
    have h2 := h1.mul (hasWinding_sub_const (a := 0) (by simp))
    simpa [chartAt_self_eq] using h2
  let e : ℂ →L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM
  have he : ∀ z, e z = (z.re, z.im) := fun z => rfl
  have h0 : e (1 / 2) = (1 / 2, 0) := by simp [he]
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) T (e (1 / 2)) := by
    rw [h0]
    exact hT.contMDiffAt.mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) e (1 / 2) :=
    e.differentiableAt.mdifferentiableAt
  obtain ⟨Φ, hΦ, hΦT⟩ := hT
  refine hasLocalDegree_comp (e := fun z : ℂ => T (z.re, z.im)) hid
    (Eventually.of_forall fun z => continuousAt_id) (h1.comp (1 / 2 : ℂ) h2) ?_ ?_
  · filter_upwards [e.continuous.continuousAt.eventually (h0 ▸ Φ.open_source.mem_nhds hΦ)] with z hz
    have h3 := (Φ.toOpenPartialHomeomorph.continuousOn.congr hΦT).continuousAt
      (Φ.open_source.mem_nhds hz)
    exact h3.comp e.continuous.continuousAt
  · let L : ℂ →L[ℝ] ℂ := (bandDeriv T (1 / 2, 0)).comp e
    have hL : 0 < L.det := by
      rw [det_eq_signedArea]
      simpa [L, he] using hpos
    have h3 : (bandDeriv T (e (1 / 2))).comp e = L := by rw [h0]
    have h4 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (T ∘ e) (1 / 2) = L := by
      refine (mfderiv_comp (1 / 2 : ℂ) h1 h2).trans (Eq.trans ?_ h3)
      rw [mfderiv_eq_fderiv, e.fderiv]
      rfl
    exact hL.trans_eq (congrArg ContinuousLinearMap.det h4).symm

/-- Strips across ribbons are positive where the strips along them are. -/
theorem hasLocalDegree_ribbonStrip {T : ℝ × ℝ → S} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hU0 : ((1 / 2 : ℝ), (0 : ℝ)) ∈ U) (hTc : ContinuousOn T U) (hTi : InjOn T U)
    (hT : HasLocalDegree (fun z : ℂ => T (z.re, z.im)) (1 / 2) 1) {c t : ℝ} (hc : 0 < c)
    (ht : 0 < t) : HasLocalDegree (ribbonStrip T c t) (1 / 2) 1 := by
  let σ : ℂ → ℂ := fun z => ⟨1 / 2 + t * (2 * z.re - 1), c * t * z.im⟩
  have hσ : σ (1 / 2) = 1 / 2 := by
    apply Complex.ext <;> simp [σ]
  have hre : Continuous fun z : ℂ => (z.re, z.im) :=
    Complex.continuous_re.prodMk Complex.continuous_im
  refine hasLocalDegree_comp_of_ne (G := fun z : ℂ => T (z.re, z.im)) (g := σ)
    (hU.preimage hre) (hTc.comp hre.continuousOn fun z hz => hz)
    (fun z hz z' hz' he => ?_) ?_ (Eventually.of_forall fun z => ?_) (Eventually.of_forall
      fun z hz τ hτ h0 => hz ?_) (hσ.symm ▸ hT)
  · have h1 := Prod.ext_iff.1 (hTi hz hz' he)
    exact Complex.ext h1.1 h1.2
  · rw [hσ]
    simpa using hU0
  · exact (Complex.equivRealProdCLM.symm.continuous.comp (g := Complex.equivRealProdCLM.symm)
      (f := fun z : ℂ => (1 / 2 + t * (2 * z.re - 1), c * t * z.im)) (by fun_prop)).continuousAt
  · rw [hσ] at h0
    have hp : ∀ p > 0, τ * p + (1 - τ) ≠ 0 := fun p hp => by
      rcases hτ.2.lt_or_eq with h | rfl
      · exact (add_pos_of_nonneg_of_pos (mul_nonneg hτ.1 hp.le) (sub_pos.2 h)).ne'
      · simpa using hp.ne'
    have h1 : (τ * (2 * t) + (1 - τ)) * (z.re - 1 / 2) = 0 := by
      have h3 : τ * (t * (2 * z.re - 1)) + (1 - τ) * (z.re - 2⁻¹) = 0 := by
        simpa [σ] using congrArg Complex.re h0
      linear_combination h3
    have h2 : (τ * (c * t) + (1 - τ)) * z.im = 0 := by
      have h3 : τ * (c * t * z.im) + (1 - τ) * z.im = 0 := by
        simpa [σ] using congrArg Complex.im h0
      linear_combination h3
    refine Complex.ext ?_ (((mul_eq_zero.1 h2).resolve_left (hp _ (mul_pos hc ht))).trans ?_)
    · simpa using sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (hp _ (mul_pos two_pos ht)))
    · simp

end FurtherProofs.ContactClass
