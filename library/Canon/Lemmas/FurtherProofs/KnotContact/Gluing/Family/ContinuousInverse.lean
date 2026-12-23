/-
The inverses of motions of the half plane depend continuously on the parameters.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.MotionInverse

/-!
# The inverses of a family of motions

## Main results

* `KnotContact.Gluing.Motion.IsMotion.continuousOn_inverse`
-/

open Set Filter Topology Metric

namespace KnotContact.Gluing

/-- **The inverses of motions** are continuous in the point and in the parameters. -/
theorem Motion.IsMotion.continuousOn_inverse {U : Type*} {m : Motion U} {X : Finset ℝ}
    (h : m.IsMotion X) {ψ : (U → ℝ) → ℂ → ℂ}
    (hψ : ∀ q, m.IsSmall q → MapsTo (ψ q) upperHalf upperHalf ∧
      (∀ z ∈ upperHalf, ψ q (m.map q z) = z) ∧ ∀ z ∈ upperHalf, m.map q (ψ q z) = z) :
    ContinuousOn (fun a : (U → ℝ) × ℂ => ψ a.1 a.2) ({q | m.IsSmall q} ×ˢ upperHalf) := by
  rintro ⟨q₀, ζ₀⟩ ⟨hq₀, hζ₀⟩
  obtain ⟨R, hR⟩ := h.affine_top
  obtain ⟨c₀, hc₀, hR₀⟩ := hR q₀ hq₀
  -- a point near infinity
  set p : ℂ := (|R| + 1 : ℝ) * Complex.I with hp
  have hpH : p ∈ upperHalf := by
    simp only [upperHalf, hp, mem_ofPred_eq, Complex.im_ofReal_mul, Complex.I_im, mul_one]
    positivity
  have hpn : ‖p‖ = |R| + 1 := by
    rw [hp, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  have hp0 : 0 < ‖p‖ := hpn ▸ by positivity
  have hRp : R ≤ ‖p‖ := by linarith [le_abs_self R]
  have hc (q) (hq : m.IsSmall q) {c : ℝ} (hc : 0 < c)
      (hRq : ∀ z ∈ upperHalf, R ≤ ‖z‖ → m.map q z = c * z) : ‖m.map q p‖ = c * ‖p‖ := by
    rw [hRq p hpH hRp, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  set l : Filter ((U → ℝ) × ℂ) := 𝓝[{q | m.IsSmall q} ×ˢ upperHalf] (q₀, ζ₀) with hl
  have hl1 : Tendsto Prod.fst l (𝓝 q₀) := continuous_fst.continuousAt.continuousWithinAt
  have hl2 : Tendsto Prod.snd l (𝓝 ζ₀) := continuous_snd.continuousAt.continuousWithinAt
  have hls : ∀ᶠ a in l, m.IsSmall a.1 ∧ a.2 ∈ upperHalf := eventually_mem_nhdsWithin
  have hmap {α : Type _} {l' : Filter α} {f : α → U → ℝ} {g : α → ℂ} {z : ℂ} (hz : z ∈ upperHalf)
      (hf : Tendsto f l' (𝓝 q₀)) (hf' : ∀ᶠ a in l', m.IsSmall (f a)) (hg : Tendsto g l' (𝓝 z))
      (hg' : ∀ᶠ a in l', g a ∈ upperHalf) :
      Tendsto (fun a => m.map (f a) (g a)) l' (𝓝 (m.map q₀ z)) :=
    (h.continuousOn_map (q₀, z) ⟨hq₀, hz⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hf.prodMk_nhds hg, hf'.and hg'⟩)
  have h1 : ∀ᶠ a in l, c₀ / 2 * ‖p‖ < ‖m.map a.1 p‖ :=
    ((hmap hpH hl1 (hls.mono fun a ha => ha.1) tendsto_const_nhds
      (.of_forall fun _ => hpH)).norm).eventually_const_lt (by
        rw [hc q₀ hq₀ hc₀ hR₀]
        nlinarith)
  have h2 : ∀ᶠ a in l, ‖a.2‖ < ‖ζ₀‖ + 1 := hl2.norm.eventually_lt_const (lt_add_one _)
  have hcl : IsClosed upperHalf := isClosed_le continuous_const Complex.continuous_im
  refine ((isCompact_closedBall (0 : ℂ) (max R (2 * (‖ζ₀‖ + 1) / c₀))).inter_right
    hcl).tendsto_nhds_of_unique_mapClusterPt ?_ fun z hz hzl => ?_
  · filter_upwards [hls, h1, h2] with a ha h1 h2
    refine ⟨mem_closedBall_zero_iff.2 ?_, (hψ _ ha.1).1 ha.2⟩
    rcases le_total ‖ψ a.1 a.2‖ R with h3 | h3
    · exact h3.trans (le_max_left _ _)
    obtain ⟨c, hc1, hRc⟩ := hR a.1 ha.1
    rw [hc a.1 ha.1 hc1 hRc] at h1
    have h4 := lt_of_mul_lt_mul_right h1 hp0.le
    have h5 := congrArg norm ((hRc _ ((hψ _ ha.1).1 ha.2) h3).symm.trans ((hψ _ ha.1).2.2 _ ha.2))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc1] at h5
    refine le_trans ?_ (le_max_right _ _)
    rw [le_div_iff₀ hc₀]
    nlinarith [norm_nonneg (ψ a.1 a.2)]
  · obtain ⟨l', hl', hzl'⟩ := mapClusterPt_iff_ultrafilter.1 hzl
    have h3 := hmap hz.2 (hl1.mono_left hl')
      (Eventually.filter_mono hl' (hls.mono fun a ha => ha.1)) hzl'
      (Eventually.filter_mono hl' (hls.mono fun a ha => (hψ _ ha.1).1 ha.2))
    have h4 : Tendsto (fun a : (U → ℝ) × ℂ => m.map a.1 (ψ a.1 a.2)) l' (𝓝 ζ₀) :=
      (hl2.mono_left hl').congr' (Eventually.filter_mono hl' (hls.mono fun a ha =>
        ((hψ _ ha.1).2.2 _ ha.2).symm))
    rw [← tendsto_nhds_unique h3 h4]
    exact ((hψ q₀ hq₀).2.1 z hz.2).symm

end KnotContact.Gluing
