/-
The bands after a handle slide in straight position.
-/
import Canon.Lemmas.FurtherNotions.KirbySlide.SlideParts
import Canon.Lemmas.FurtherNotions.KirbySlide.StraightSlide

/-!
# The slid bands are straight

A handle slide is brought into straight position.  After the slide one of the two bands runs along a
parallel of the other one.  The parallels cross the spheres in the 1-handles radially, so the bands
are straight after the slide, too.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.isStraightUp_slide`: the bands before
  the slide are straight.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.isStraightUp_slid`: the bands after the
  slide are straight.
-/

open Set Function Filter Metric Topology TopologicalSpace Skein FurtherNotions.KirbySlide
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- A radial band is radial in other parameters of its core. -/
theorem Region.exists_radial_comp {R : Region} {φ : AttachingMap} {σ x : ℝ} {v : Space}
    {k K : ℝ × ℝ → R.Front} {u : ℝ → ℝ} (hu : ContDiffAt ℝ ∞ u x)
    (hk : ∀ᶠ q in 𝓝 (x, (0 : ℝ)), k q = K (u q.1, q.2))
    (h : ∃ (a : ℝ) (ρ : ℝ × ℝ → ℝ), |a| < 1 ∧ ContDiffAt ℝ ∞ ρ (u x, 0) ∧ 0 < ρ (u x, 0) ∧
      v = ρ (u x, 0) • !₂[a, 0, σ] ∧
        ∀ᶠ q in 𝓝 (u x, (0 : ℝ)), φ false (ρ q • !₂[a, -q.2, σ]) ∈ R.trace {K q}) :
    ∃ (a : ℝ) (ρ : ℝ × ℝ → ℝ), |a| < 1 ∧ ContDiffAt ℝ ∞ ρ (x, 0) ∧ 0 < ρ (x, 0) ∧
      v = ρ (x, 0) • !₂[a, 0, σ] ∧
        ∀ᶠ q in 𝓝 (x, (0 : ℝ)), φ false (ρ q • !₂[a, -q.2, σ]) ∈ R.trace {k q} := by
  obtain ⟨a, ρ, ha, hρ, hρ0, hv, hev⟩ := h
  have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => (u q.1, q.2)) (x, 0) :=
    (ContDiffAt.comp (x, (0 : ℝ)) hu contDiffAt_fst).prodMk contDiffAt_snd
  refine ⟨a, fun q => ρ (u q.1, q.2), ha, ContDiffAt.comp (x, (0 : ℝ)) hρ h1, hρ0, hv, ?_⟩
  filter_upwards [h1.continuousAt.eventually hev, hk] with q h2 h3
  rwa [h3]

namespace OneHandlebody.StraightSlide

variable {s t : ℕ} {V : OneHandlebody s t} (S : V.StraightSlide)

/-- The points of the box are off the spheres. -/
theorem norm_ne_of_mem_slideBox {y : ℂ × ℝ} (hy : y ∈ slideBox) {φ : AttachingMap}
    (hφ : φ ∈ V.region.feet) {v : Space} (hv : φ false v ∈ V.region.trace {S.piece y}) :
    ‖v‖ ≠ S.radius := by
  obtain ⟨h1, h2⟩ := S.mem_trace y hy
  refine norm_ne_of_mem_image_cut (x₀ := S.piece y) (isCut_cutRadius fun _ _ => S.radius_mem)
    (p := ⟨_, hv.1⟩) ⟨_, S.mem_cut y hy, ?_⟩ hφ (e := false) rfl
  exact ((Region.mem_trace_iff_point (x₀ := S.piece y) h1).1 ⟨h1, h2⟩).trans hv.2.symm

/-- **The slid bands are radial.** -/
theorem isRadialAt_slid {φ : AttachingMap} (hφ : φ ∈ V.region.feet) : V.region.IsRadialAt
    (Fin.append S.bands fun i => uprightBand S.piece (slidCurves i)) φ S.radius
      (RibbonGraphB.outward (V.legSide φ)) := by
  have h := S.isRadialAt φ hφ
  have hb : ∀ {c : ℝ → ℂ} {x : ℝ}, uprightBand S.piece c (x, 0) = S.piece (c x, 0) := by
    intro c x
    rw [uprightBand, widthClamp_of_abs_le one_pos (by norm_num)]
  have hfst : ∀ {x : ℝ}, Tendsto (fun q : ℝ × ℝ => q.1) (𝓝 (x, 0)) (𝓝 x) := fun {x} =>
    continuous_fst.tendsto (x, (0 : ℝ))
  intro i x v hv hvt
  induction i using Fin.addCases with
  | left i =>
    have h1 := h (Fin.castAdd 2 i) x v hv
    simp only [Fin.append_left] at h1 hvt ⊢
    exact h1 hvt
  | right i =>
    simp only [Fin.append_right] at hvt ⊢
    fin_cases i
    · change φ false v ∈ V.region.trace {uprightBand S.piece slideLoop (x, 0)} at hvt
      change ∃ (a : ℝ) (ρ : ℝ × ℝ → ℝ), |a| < 1 ∧ ContDiffAt ℝ ∞ ρ (x, 0) ∧ 0 < ρ (x, 0) ∧
        v = ρ (x, 0) • !₂[a, 0, _] ∧ ∀ᶠ q in 𝓝 (x, (0 : ℝ)), φ false (ρ q • !₂[a, -q.2, _]) ∈
          V.region.trace {uprightBand S.piece slideLoop q}
      rcases slideLoop_cases x with h1 | ⟨b, h1⟩ | ⟨b, h1⟩
      · rw [hb] at hvt
        exact absurd hv (S.norm_ne_of_mem_slideBox
          ⟨h1.1.trans (by norm_num), h1.2.trans (by norm_num), by simp⟩ hφ hvt)
      · rw [hb, h1.self_of_nhds] at hvt
        obtain ⟨a, κ, ρ, -, ha, h2⟩ := S.isRadialStrip hφ _ (1 / 2) v (by norm_num [abs_of_pos])
          hv hvt
        have h3 : |(1 / 2 : ℝ)| ≤ 3 / 4 := by norm_num [abs_of_pos]
        refine Region.exists_radial_comp (K := fun q => S.piece (slideTube (q.1, 1 / 2), q.2))
          (u := fun s => -(7 / 4 * s + b)) (by fun_prop) ?_
          ⟨a + κ * (1 / 2), ρ, ha _ h3, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.mono fun q hq => hq _ h3⟩
        have h4 : ∀ᶠ q : ℝ × ℝ in 𝓝 (x, 0), |q.2| < 1 :=
          (continuous_snd.abs.tendsto (x, (0 : ℝ))).eventually (isOpen_Iio.mem_nhds (by simp))
        filter_upwards [hfst.eventually h1, h4] with q h5 h6
        rw [uprightBand, h5, widthClamp_of_abs_le one_pos (by linarith)]
      · have h2 := h (Fin.natAdd _ 0) (7 / 4 * x + b) v hv
        simp only [Fin.append_right] at h2
        have h3 : ∀ᶠ q in 𝓝 (x, (0 : ℝ)), uprightBand S.piece slideLoop q =
            uprightBand S.piece slideStrand (7 / 4 * q.1 + b, q.2) := by
          filter_upwards [hfst.eventually h1] with q h4
          rw [uprightBand, h4]
          rfl
        refine Region.exists_radial_comp (u := fun s => 7 / 4 * s + b) (by fun_prop) h3 (h2 ?_)
        rwa [h3.self_of_nhds] at hvt
    · have h1 := h (Fin.natAdd _ 1) x v hv
      simp only [Fin.append_right] at h1
      exact h1 hvt

/-- Upright bands in the piece, together with the other bands. -/
theorem isBandFamily_append {m : ℕ} {c : Fin m → ℝ → ℂ} (hc : IsLoopFamily slideRegion c) :
    IsBandFamily (𝓡 3) (Fin.append S.bands fun i => uprightBand S.piece (c i)) := by
  refine TangleStack.isBandFamily_append S.isBandFamily (S.isPiece.isBandFamily hc) ?_
  rw [← S.others_eq, bandSet_uprightBand]
  refine S.isPiece.disjoint.mono_right (image_mono ?_)
  rintro ⟨z, t⟩ ⟨hz, ht⟩
  obtain ⟨i, x, rfl⟩ := mem_iUnion.1 hz
  exact mem_wideThick.2 ⟨hc.mem i x, (abs_le.2 ht).trans_lt one_lt_two⟩

/-- Upright bands in the piece which are radial are straight. -/
theorem isStraightUp_append {m : ℕ} {c : Fin m → ℝ → ℂ} (hc : IsLoopFamily slideRegion c)
    (h : ∀ φ ∈ V.region.feet, V.region.IsRadialAt
      (Fin.append S.bands fun i => uprightBand S.piece (c i)) φ S.radius
        (RibbonGraphB.outward (V.legSide φ))) :
    V.IsStraightUp (Fin.append S.bands fun i => uprightBand S.piece (c i)) S.radius := by
  have hσ : ∀ φ ∈ V.region.feet, |RibbonGraphB.outward (V.legSide φ)| = 1 := fun φ _ => by
    cases V.legSide φ <;> simp [RibbonGraphB.outward]
  have hG := (S.isBandFamily_append hc).isBandGerm
  refine ⟨isStraight_of_isRadialAt hG S.radius_mem hσ h, fun φ hφ e =>
    legs_eq_empty hG S.radius_mem hσ h (Or.inl hφ) e ?_⟩
  rw [show V.legSide φ = true by simpa [legSide] using hφ]
  simp [RibbonGraphB.outward]

/-- The bands before the slide are straight. -/
theorem isStraightUp_slide :
    V.IsStraightUp (Fin.append S.bands fun i => uprightBand S.piece (slideCurves i)) S.radius :=
  S.isStraightUp_append isLoopFamily_slideCurves S.isRadialAt

/-- **The bands after the slide are straight.** -/
theorem isStraightUp_slid :
    V.IsStraightUp (Fin.append S.bands fun i => uprightBand S.piece (slidCurves i)) S.radius :=
  S.isStraightUp_append isLoopFamily_slidCurves fun _ => S.isRadialAt_slid

end OneHandlebody.StraightSlide

end FurtherNotions.RelativeHandlebody

end
