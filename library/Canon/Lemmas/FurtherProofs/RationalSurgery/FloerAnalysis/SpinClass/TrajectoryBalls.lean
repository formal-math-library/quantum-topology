/-
Disjoint balls of charts about arcs that begin on rays.
-/
import Canon.Lemmas.Manifold.ChartTransport
import Canon.Lemmas.Manifold.SlideAlongArc
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.SideExtension

/-!
# Balls about arcs

Let finitely many disjoint smooth arcs begin along straight rays of given charts.  A slide along
the arcs carries given initial pieces into short pieces of the rays.  The charts composed with it
have disjoint round balls which contain the pieces, each read as a segment with its two ends placed
symmetrically about the centre.

## Main results

* `FloerAnalysis.SpinClass.exists_reparam`: a reparametrisation which shrinks an initial piece.
* `FloerAnalysis.SpinClass.exists_chartBalls_of_arcs`: the balls.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Function

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass

open _root_.FloerAnalysis.SpinClass

/-- A reparametrisation of `[-1, 1]` which carries `τ` near the first end. -/
theorem exists_reparam {τ b : ℝ} (hτ : τ ∈ Ioo (-1 : ℝ) 1) (hb : -1 < b) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧ φ (-1) = -1 ∧ φ 1 = 1 ∧ φ τ < b := by
  set a := τ + 1
  have ha : a < 2 := by simp only [a]; linarith [hτ.2]
  have hlim : Tendsto (fun K : ℝ => 4 * Real.exp (-(K * (2 - a)))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_mul_const (show 0 < 2 - a by linarith))).const_mul 4
  obtain ⟨K, hK, hK1⟩ := ((hlim.eventually (gt_mem_nhds (show 0 < b + 1 by linarith))).and
    (eventually_ge_atTop 1)).exists
  have hD : (2 : ℝ) ≤ Real.exp (2 * K) := by linarith [Real.add_one_le_exp (2 * K)]
  refine ⟨fun t => -1 + 2 * (Real.exp (K * (t + 1)) - 1) / (Real.exp (2 * K) - 1), by fun_prop,
    fun t => ?_, by simp, ?_, ?_⟩
  · have h : HasDerivAt (fun t => -1 + 2 * (Real.exp (K * (t + 1)) - 1) / (Real.exp (2 * K) - 1))
        (2 * (Real.exp (K * (t + 1)) * K) / (Real.exp (2 * K) - 1)) t := by
      have h1 := ((((hasDerivAt_id t).add_const (1 : ℝ)).const_mul K).exp.sub_const 1).const_mul 2
      simpa using (h1.div_const (Real.exp (2 * K) - 1)).const_add (-1)
    rw [h.deriv]
    exact div_pos (by positivity) (by linarith)
  · show -1 + 2 * (Real.exp (K * (1 + 1)) - 1) / (Real.exp (2 * K) - 1) = 1
    rw [show K * (1 + 1) = 2 * K by ring]
    field_simp [show Real.exp (2 * K) - 1 ≠ 0 by linarith]
    ring
  · show -1 + 2 * (Real.exp (K * a) - 1) / (Real.exp (2 * K) - 1) < b
    have hle : 2 * (Real.exp (K * a) - 1) / (Real.exp (2 * K) - 1) ≤
        4 * Real.exp (-(K * (2 - a))) := by
      rw [div_le_iff₀ (by linarith)]
      have e : Real.exp (-(K * (2 - a))) * Real.exp (2 * K) = Real.exp (K * a) := by
        rw [← Real.exp_add]
        ring_nf
      nlinarith [Real.exp_pos (-(K * (2 - a))), Real.exp_pos (K * a)]
    linarith

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M]

/-- **The balls.** -/
theorem exists_chartBalls_of_arcs {ι : Type*} [Finite ι] {γ : ι → ℝ → M} {τ : ι → ℝ}
    {e : ι → OpenPartialHomeomorph M R3} {ξ : ι → R3} {h : ι → ℝ → ℝ} {v₀ : ι → ℝ}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    (hγ : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) ∞ (γ i) (Icc (-1) 1))
    (hd : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡 3) (γ i) (Icc (-1) 1) t ≠ 0)
    (hinj : ∀ i j, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, γ i t = γ j s → i = j ∧ t = s)
    (hτ : ∀ i, τ i ∈ Ioo (-1 : ℝ) 1) (hξ : ∀ i, ξ i ≠ 0) (hv₀ : ∀ i, v₀ i ∈ Ioo (-1 : ℝ) (τ i))
    (hmono : ∀ i, MonotoneOn (h i) (Icc (-1) (v₀ i))) (h0 : ∀ i, h i (-1) = 0)
    (hpos : ∀ i, ∀ v ∈ Ioc (-1) (v₀ i), 0 < h i v)
    (hray : ∀ i, ∀ v ∈ Icc (-1) (v₀ i), γ i v ∈ (e i).source ∧ e i (γ i v) = h i v • ξ i) :
    ∃ (ψ : ι → OpenPartialHomeomorph M R3) (n : ι → R3),
      (∀ i, ψ i ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) ∧
      (∀ i, n i ≠ 0 ∧ closedBall (n i) (3 * ‖n i‖) ⊆ (ψ i).target ∧
        γ i (-1) ∈ (ψ i).source ∧ ψ i (γ i (-1)) = 0 ∧
        γ i (τ i) ∈ (ψ i).source ∧ ψ i (γ i (τ i)) = (2 : ℝ) • n i ∧
        γ i '' Icc (-1) (τ i) = (ψ i).symm '' segment ℝ 0 ((2 : ℝ) • n i)) ∧
      Pairwise fun i j => Disjoint ((ψ i).symm '' closedBall (n i) (3 * ‖n i‖))
        ((ψ j).symm '' closedBall (n j) (3 * ‖n j‖)) := by
  have hm1 : ∀ i, (-1 : ℝ) ∈ Icc (-1) (v₀ i) := fun i => ⟨le_rfl, (hv₀ i).1.le⟩
  have hp : ∀ i, γ i (-1) ∈ (e i).source ∧ e i (γ i (-1)) = 0 := fun i => by
    simpa [h0 i] using hray i _ (hm1 i)
  -- disjoint neighbourhoods of the first ends
  obtain ⟨U, hU, hpU, -, hUd⟩ := exists_pairwise_separated (C := fun i => ({γ i (-1)} : Set M))
    (fun i => isCompact_singleton) isCompact_empty (fun i j hij => disjoint_singleton.2 fun hh =>
      hij (hinj i j _ ⟨le_rfl, by norm_num⟩ _ ⟨le_rfl, by norm_num⟩ hh).1) fun i => disjoint_empty _
  have hsmall : ∀ i, ∃ (r b : ℝ), 0 < r ∧ b ∈ Ioc (-1) (v₀ i) ∧
      closedBall (0 : R3) r ⊆ (e i).target ∧ (e i).symm '' closedBall 0 r ⊆ U i ∧
      4 * (h i b * ‖ξ i‖) ≤ r := by
    intro i
    have h0t : (0 : R3) ∈ (e i).target := (hp i).2 ▸ (e i).map_source (hp i).1
    have hs0 : (e i).symm 0 = γ i (-1) := by rw [← (hp i).2, (e i).left_inv (hp i).1]
    obtain ⟨r, hr, hrs⟩ := nhds_basis_closedBall.mem_iff.1
      (((e i).isOpen_inter_preimage_symm (hU i)).mem_nhds
        (show (0 : R3) ∈ _ from ⟨h0t, by rw [mem_preimage, hs0]; exact hpU i rfl⟩))
    have hcont : ContinuousWithinAt (fun v => e i (γ i v)) (Icc (-1) 1) (-1) :=
      ((e i).continuousAt (hp i).1).comp_continuousWithinAt
        ((hγ i).continuousOn (-1) ⟨le_rfl, by norm_num⟩)
    have hev : ∀ᶠ v in 𝓝[Icc (-1) 1] (-1 : ℝ), e i (γ i v) ∈ ball (0 : R3) (r / 4) := by
      refine hcont.tendsto.eventually (show ball (0 : R3) (r / 4) ∈ 𝓝 (e i (γ i (-1))) from ?_)
      rw [(hp i).2]
      exact ball_mem_nhds _ (by positivity)
    obtain ⟨d, hd', hds⟩ := Metric.mem_nhdsWithin_iff.1 hev
    set b := min (v₀ i) (-1 + d / 2)
    have hb : b ∈ Ioc (-1) (v₀ i) := ⟨lt_min (hv₀ i).1 (by linarith), min_le_left _ _⟩
    have hbd : b ∈ ball (-1 : ℝ) d ∩ Icc (-1) 1 := by
      refine ⟨?_, hb.1.le, hb.2.trans ((hv₀ i).2.trans (hτ i).2).le⟩
      rw [mem_ball, Real.dist_eq, abs_of_pos (by linarith [hb.1])]
      linarith [min_le_right (v₀ i) (-1 + d / 2)]
    have hlt := hds hbd
    rw [mem_ofPred_eq, mem_ball_zero_iff, (hray i b ⟨hb.1.le, hb.2⟩).2, norm_smul,
      Real.norm_of_nonneg (hpos i b hb).le] at hlt
    exact ⟨r, b, hr, hb, fun y hy => (hrs hy).1, by rintro _ ⟨y, hy, rfl⟩; exact (hrs hy).2,
      by linarith⟩
  choose r b hr hb hrt hrU hrb using hsmall
  choose φ hφ hφd hφ0 hφ1 hφτ using fun i => exists_reparam (hτ i) (hb i).1
  have hφm : ∀ i, StrictMono (φ i) := fun i => strictMono_of_deriv_pos (hφd i)
  obtain ⟨f, -, hf⟩ := Manifold.exists_diffeomorph_slide hγ hd hinj hφ
    (fun i t _ => hφd i t) hφ0 hφ1
  set ψ : ι → OpenPartialHomeomorph M R3 := fun i => Manifold.chartMap f.symm.toHomeomorph (e i)
  have hψa : ∀ i q, ψ i q = e i (f q) := fun i q => rfl
  have hψs : ∀ i q, q ∈ (ψ i).source ↔ f q ∈ (e i).source := fun i q => by
    simp only [ψ, Manifold.chartMap]
    simp
  have hψt : ∀ i, (ψ i).target = (e i).target := fun i => by
    simp only [ψ, Manifold.chartMap]
    simp
  set s : ι → ℝ := fun i => h i (φ i (τ i))
  have hφmem : ∀ i, ∀ t ∈ Icc (-1) (τ i), φ i t ∈ Icc (-1) (v₀ i) := fun i t ht =>
    ⟨(hφ0 i).ge.trans ((hφm i).monotone ht.1),
      ((hφm i).monotone ht.2).trans ((hφτ i).le.trans (hb i).2)⟩
  have hs : ∀ i, 0 < s i := fun i => hpos i _
    ⟨(hφ0 i).ge.trans_lt (hφm i (hτ i).1), (hφτ i).le.trans (hb i).2⟩
  have hsb : ∀ i, 4 * (s i * ‖ξ i‖) ≤ r i := fun i => le_trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (hmono i (hφmem i _ ⟨(hτ i).1.le, le_rfl⟩) ⟨(hb i).1.le, (hb i).2⟩ (hφτ i).le)
      (norm_nonneg _)) (by norm_num)) (hrb i)
  set n : ι → R3 := fun i => (s i / 2) • ξ i
  have hn : ∀ i, ‖n i‖ = s i / 2 * ‖ξ i‖ := fun i => by
    rw [norm_smul, Real.norm_of_nonneg (by linarith [hs i])]
  have hball : ∀ i, closedBall (n i) (3 * ‖n i‖) ⊆ closedBall (0 : R3) (r i) := fun i y hy => by
    rw [mem_closedBall, dist_eq_norm] at hy
    rw [mem_closedBall_zero_iff]
    have h2 := norm_add_le (y - n i) (n i)
    rw [sub_add_cancel, hn] at h2
    rw [hn] at hy
    linarith [hsb i, mul_nonneg (hs i).le (norm_nonneg (ξ i))]
  refine ⟨ψ, n, fun i => Manifold.chartMap_mem_maximalAtlas (I := 𝓡 3) f.symm le_rfl (he i),
    fun i => ?_, fun i j hij => ?_⟩
  · have hkey : ∀ t ∈ Icc (-1) (τ i),
        γ i t ∈ (ψ i).source ∧ ψ i (γ i t) = h i (φ i t) • ξ i := fun t ht => by
      have ht1 : t ∈ Icc (-1 : ℝ) 1 := ⟨ht.1, ht.2.trans (hτ i).2.le⟩
      rw [hψs, hψa, hf i t ht1]
      exact hray i _ (hφmem i t ht)
    obtain ⟨h1, h2⟩ := hkey _ ⟨le_rfl, (hτ i).1.le⟩
    obtain ⟨h3, h4⟩ := hkey _ ⟨(hτ i).1.le, le_rfl⟩
    refine ⟨smul_ne_zero (by linarith [hs i]) (hξ i),
      ((hball i).trans (hrt i)).trans_eq (hψt i).symm, h1, ?_, h3, ?_, ?_⟩
    · rw [h2, hφ0, h0, zero_smul]
    · rw [h4, smul_smul]
      congr 1
      simp only [s]
      ring
    · have h2n : (2 : ℝ) • n i = s i • ξ i := by
        rw [smul_smul]
        congr 1
        ring
      have hrange : ∀ t ∈ Icc (-1) (τ i), h i (φ i t) ∈ Icc 0 (s i) := fun t ht =>
        ⟨by rw [← h0 i]; exact hmono i (hm1 i) (hφmem i t ht) (hφmem i t ht).1,
          hmono i (hφmem i t ht) (hφmem i _ ⟨(hτ i).1.le, le_rfl⟩) ((hφm i).monotone ht.2)⟩
      -- the reading of the piece meets all values between its ends
      have hcont : ContinuousOn (fun t => h i (φ i t)) (Icc (-1) (τ i)) := by
        have h1 : ContinuousOn (fun t => ψ i (γ i t)) (Icc (-1) (τ i)) :=
          (ψ i).continuousOn.comp
            ((hγ i).continuousOn.mono (Icc_subset_Icc le_rfl (hτ i).2.le)) fun t ht => (hkey t ht).1
        obtain ⟨L, hL⟩ := SeparatingDual.exists_eq_one (R := ℝ) (hξ i)
        exact (L.continuous.comp_continuousOn h1).congr fun t ht => by
          simp [(hkey t ht).2, hL]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨t, ht, rfl⟩
        obtain ⟨h5, h6⟩ := hkey t ht
        refine ⟨ψ i (γ i t), ?_, (ψ i).left_inv h5⟩
        rw [h6, h2n, segment_eq_image]
        refine ⟨h i (φ i t) / s i, ⟨div_nonneg (hrange t ht).1 (hs i).le,
          (div_le_one (hs i)).2 (hrange t ht).2⟩, ?_⟩
        simp [smul_smul, div_mul_cancel₀ _ (hs i).ne']
      · rintro _ ⟨y, hy, rfl⟩
        rw [h2n, segment_eq_image] at hy
        obtain ⟨θ, hθ, rfl⟩ := hy
        obtain ⟨t, ht, het⟩ := intermediate_value_Icc (hτ i).1.le hcont
          (show θ * s i ∈ Icc (h i (φ i (-1))) (h i (φ i (τ i))) by
            rw [hφ0, h0]
            exact ⟨mul_nonneg hθ.1 (hs i).le, mul_le_of_le_one_left (hs i).le hθ.2⟩)
        refine ⟨t, ht, ?_⟩
        obtain ⟨h5, h6⟩ := hkey t ht
        rw [← (ψ i).left_inv h5, h6, show h i (φ i t) = θ * s i from het]
        simp [smul_smul]
  · have hsub : ∀ k, (ψ k).symm '' closedBall (n k) (3 * ‖n k‖) ⊆ f ⁻¹' U k := by
      rintro k _ ⟨y, hy, rfl⟩
      have hyt : y ∈ (ψ k).target := (hψt k).ge (hrt k (hball k hy))
      have he' : e k (f ((ψ k).symm y)) = y := (hψa k _).symm.trans ((ψ k).right_inv hyt)
      have hs' : f ((ψ k).symm y) ∈ (e k).source := (hψs k _).1 ((ψ k).map_target hyt)
      exact hrU k ⟨y, hball k hy, by rw [← (e k).left_inv hs', he']⟩
    exact ((hUd hij).preimage f).mono (hsub i) (hsub j)

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass
