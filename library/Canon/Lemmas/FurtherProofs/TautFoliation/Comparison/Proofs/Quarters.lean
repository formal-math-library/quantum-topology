/-
The quarters at the short crossings of two diagrams.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Comparison.Proofs.Marks

/-!
# The quarters at the short crossings of two diagrams

The circles and the region of the basepoint determine the signs of the coordinates at a short
crossing.  So two diagrams which agree in these near a short crossing have the same quarters there.

## Main results

* `FurtherProofs.TautFoliation.Rims.eventually_mem_quarter`
* `FurtherProofs.TautFoliation.Rims.eventually_mem_piece`: the piece on the other side of a curve.
-/

noncomputable section

open Set Filter HeegaardFloer FloerAnalysis
open scoped Topology

namespace FurtherProofs.TautFoliation

/-- A function on a disc that vanishes only on a line has one sign on each side of it. -/
theorem pos_of_side {f : ℂ → ℝ} {δ : ℝ} (hf : ContinuousOn f (Metric.ball 0 δ)) (Λ : ℂ →L[ℝ] ℝ)
    (h : ∀ z ∈ Metric.ball (0 : ℂ) δ, f z = 0 → Λ z = 0) {a z : ℂ} (ha : a ∈ Metric.ball 0 δ)
    (haΛ : 0 < Λ a) (haf : 0 < f a) (hz : z ∈ Metric.ball 0 δ) (hzΛ : 0 < Λ z) : 0 < f z := by
  by_contra! hzf
  have hs : IsPreconnected (Metric.ball (0 : ℂ) δ ∩ {z | 0 < Λ z}) :=
    ((convex_ball 0 δ).inter (convex_halfSpace_gt Λ.toLinearMap.isLinear 0)).isPreconnected
  obtain ⟨c, ⟨hc, hc'⟩, h0⟩ := hs.intermediate_value ⟨hz, hzΛ⟩ ⟨ha, haΛ⟩ (hf.mono inter_subset_left)
    ⟨hzf, haf.le⟩
  exact (h c hc h0).not_gt hc'

/-- If it takes both signs, it has that of the line. -/
theorem mul_pos_of_side {f : ℂ → ℝ} {δ : ℝ} (hf : ContinuousOn f (Metric.ball 0 δ))
    (Λ : ℂ →L[ℝ] ℝ) (h : ∀ z ∈ Metric.ball (0 : ℂ) δ, f z = 0 ↔ Λ z = 0) {a c : ℂ}
    (ha : a ∈ Metric.ball 0 δ) (haΛ : 0 < Λ a) (haf : 0 < f a) (hc : c ∈ Metric.ball 0 δ)
    (hcf : f c < 0) {z : ℂ} (hz : z ∈ Metric.ball 0 δ) {t : ℝ} (ht : 0 < t * Λ z) :
    0 < t * f z := by
  have h1 := fun {z} => pos_of_side hf Λ (fun z hz => (h z hz).1) ha haΛ haf (z := z)
  have hcΛ : Λ c < 0 := lt_of_le_of_ne (not_lt.1 fun h2 => hcf.not_gt (h1 hc h2))
    fun h2 => hcf.ne ((h c hc).2 h2)
  rcases mul_pos_iff.1 ht with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · exact mul_pos h2 (h1 hz h3)
  · refine mul_pos_of_neg_of_neg h2 (neg_pos.1 (pos_of_side (f := fun z => -f z) hf.neg (-Λ)
      (fun z hz h4 => ?_) hc (neg_pos.2 hcΛ) (neg_pos.2 hcf) hz (neg_pos.2 h3)))
    exact neg_eq_zero.2 ((h z hz).1 (neg_eq_zero.1 h4))

namespace Rims

variable {D D' : PointedDiagram} {L : Type*} (R : Rims D L) (R' : Rims D' L)

/-- **The quarters at a short crossing correspond** under a homeomorphism of surfaces which carries
the circles and the region of the basepoint to those of another diagram, near this crossing. -/
theorem eventually_mem_quarter {e : D.Surface ≃ₜ D'.Surface} {b : Bool} {l : L}
    (he : e (R.point b l) = R'.point b l)
    (h : ∀ᶠ p in 𝓝 (R.point b l),
      (p ∈ ⋃ i, range (D.lower i) ↔ e p ∈ ⋃ i, range (D'.lower i)) ∧
      (p ∈ ⋃ i, range (D.upper i) ↔ e p ∈ ⋃ i, range (D'.upper i)) ∧
      (p ∈ baseRegion D (R.disc l) → e p ∈ baseRegion D' (R'.disc l))) :
    ∀ᶠ p in 𝓝 (R.point b l), ∀ s t, p ∈ R.quarter b l s t → e p ∈ R'.quarter b l s t := by
  have hΨ := R.isStraightening b l
  have hΨ' := R'.isStraightening b l
  set Ψ := R.chart b l
  set Ψ' := R'.chart b l
  have h0 : (0 : ℂ) ∈ Ψ.target := hΨ.target_eq ▸ Metric.mem_ball_self one_pos
  have hp0 : Ψ.symm 0 = R.point b l := by rw [← hΨ.map_self, Ψ.left_inv hΨ.mem_source]
  have h1 : ∀ᶠ p in 𝓝 (R.point b l), e p ∈ Ψ'.source :=
    e.continuous.continuousAt.eventually (Ψ'.open_source.mem_nhds (he ▸ hΨ'.mem_source))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((Ψ.open_target.eventually_mem h0).and ((Ψ.continuousAt_symm h0).eventually (hp0 ▸ h.and h1)))
  set F : ℂ → ℂ := fun z => Ψ' (e (Ψ.symm z))
  have hF : ContinuousOn F (Metric.ball 0 δ) := Ψ'.continuousOn.comp
    (e.continuous.comp_continuousOn (Ψ.continuousOn_symm.mono fun z hz => (hball z hz).1))
      fun z hz => (hball z hz).2.2
  have him : ∀ z ∈ Metric.ball (0 : ℂ) δ, (F z).im = 0 ↔ z.im = 0 := fun z hz => by
    obtain ⟨h2, h3, h4⟩ := hball z hz
    rw [← R'.mem_lower_iff b l _ h4, ← h3.1, R.mem_lower_iff b l _ (Ψ.map_target h2),
      Ψ.right_inv h2]
  have hre : ∀ z ∈ Metric.ball (0 : ℂ) δ, (F z).re = 0 ↔ z.re = 0 := fun z hz => by
    obtain ⟨h2, h3, h4⟩ := hball z hz
    rw [← R'.mem_upper_iff b l _ h4, ← h3.2.1, R.mem_upper_iff b l _ (Ψ.map_target h2),
      Ψ.right_inv h2]
  -- a point in the region of the basepoint and one in the opposite quarter
  have hnear : ∀ᶠ p in 𝓝 (R.point b l), p ∈ Ψ.source ∧ Ψ p ∈ Metric.ball (0 : ℂ) δ :=
    (Ψ.open_source.eventually_mem hΨ.mem_source).and
      ((Ψ.continuousAt hΨ.mem_source).eventually (hΨ.map_self ▸ Metric.ball_mem_nhds 0 hδ))
  obtain ⟨p, hp, hpq⟩ := mem_closure_iff_nhds.1 (R.mem_closure_quarter b l (s := 1) (t := -1)
    one_ne_zero (by norm_num)) _ hnear
  obtain ⟨q, hq, hqq⟩ := mem_closure_iff_nhds.1 (R'.mem_closure_quarter b l (s := -1) (t := 1)
    (by norm_num) one_ne_zero) _ (e.symm.continuous.continuousAt.eventually
      (by rwa [← he, e.symm_apply_apply]))
  have hFp : (F (Ψ p)).im < 0 ∧ 0 < side b * (F (Ψ p)).re := by
    obtain ⟨-, h3, h4⟩ := hball _ hp.2
    rw [Ψ.left_inv hp.1] at h3 h4
    simp only [F, Ψ.left_inv hp.1]
    exact (R'.mem_baseRegion_iff b l _ h4).1 (h3.2.2 (R.mem_baseRegion hpq))
  have hFq : F (Ψ (e.symm q)) = Ψ' q := by simp only [F, Ψ.left_inv hq.1, e.apply_symm_apply]
  have hps := hpq.2
  have hqs := hqq.2
  filter_upwards [hnear] with x hx s t hxq
  have hxF : F (Ψ x) = Ψ' (e x) := by simp only [F, Ψ.left_inv hx.1]
  obtain ⟨-, -, h5⟩ := hball _ hx.2
  rw [Ψ.left_inv hx.1] at h5
  refine ⟨h5, ?_, ?_⟩
  · have h6 := mul_pos_of_side (f := fun z => side b * (F z).re) (δ := δ)
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hF))
      (side b • Complex.reCLM) (fun z hz => ?_) hp.2 (by simpa using hps.1) hFp.2 hq.2
      (by rw [hFq]; linarith [hqs.1]) hx.2 (t := s) (by simpa using hxq.2.1)
    · simpa only [hxF] using h6
    · cases b <;> simp [side, hre z hz]
  · have h6 := mul_pos_of_side (f := fun z => -(F z).im) (δ := δ)
      (Complex.continuous_im.comp_continuousOn hF).neg (-Complex.imCLM)
      (fun z hz => by simp [him z hz]) hp.2 (by simpa using hps.2) (neg_pos.2 hFp.1) hq.2
      (by rw [hFq]; linarith [hqs.2]) hx.2 (t := -t) (by simpa using hxq.2.2)
    simpa only [hxF, neg_mul_neg] using h6

/-- If two pieces come up to a point of a curve and one of them fills one side of the curve, the
other fills the other side. -/
theorem eventually_mem_piece {P : D.Surface} {Ψ : OpenPartialHomeomorph D.Surface ℂ}
    (hΨ : IsStraightening 1 P Ψ) (Λ : ℂ →L[ℝ] ℝ) {A : Set D.Surface}
    (hA : ∀ x ∈ Ψ.source, x ∈ A ↔ Λ (Ψ x) = 0) {a c : D.Surface}
    (hneg : ∀ x ∈ Ψ.source, Λ (Ψ x) < 0 → x ∈ connectedComponentIn Aᶜ a)
    (h : ∀ᶠ x in 𝓝 P, x ∈ A ∨ x ∈ connectedComponentIn Aᶜ a ∨ x ∈ connectedComponentIn Aᶜ c)
    (hf : ∃ᶠ x in 𝓝 P, x ∈ connectedComponentIn Aᶜ c) :
    ∀ᶠ x in 𝓝 P, 0 < Λ (Ψ x) → x ∈ connectedComponentIn Aᶜ c := by
  have hs := Ψ.open_source.eventually_mem hΨ.mem_source
  by_cases hac : connectedComponentIn Aᶜ a = connectedComponentIn Aᶜ c
  · filter_upwards [h, hs] with x hx hxs hpos
    rcases hx with hx | hx | hx
    exacts [absurd ((hA x hxs).1 hx) hpos.ne', hac ▸ hx, hx]
  obtain ⟨q, hq, hqs⟩ := (hf.and_eventually hs).exists
  have hqA : q ∉ A := connectedComponentIn_subset _ _ hq
  have hqpos : 0 < Λ (Ψ q) := by
    refine lt_of_le_of_ne (not_lt.1 fun h1 => hac ?_) fun h1 => hqA ((hA q hqs).2 h1.symm)
    exact (connectedComponentIn_eq (hneg q hqs h1)).trans (connectedComponentIn_eq hq).symm
  filter_upwards [hs] with x hxs hpos
  rw [connectedComponentIn_eq hq]
  exact mem_connectedComponentIn_of_side hΨ Λ (fun x hx => (hA x hx).1) hqs hqpos hxs hpos

end Rims

end FurtherProofs.TautFoliation

end
