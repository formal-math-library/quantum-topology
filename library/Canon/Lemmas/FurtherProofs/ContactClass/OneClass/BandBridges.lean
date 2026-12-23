/-
Bridges along the lines of bands between the edges of a strip.
-/
import Canon.Lemmas.Analysis.IncreasingExtend
import Canon.Lemmas.FloerAnalysis.ISO.BandCoordinates
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.BridgedLoops

/-!
# Bridges in bands

Let `L` be a band about a circle of a surface.  Halves of lines of other bands, which leave the
circle and return to it on the side of positive heights, are bridges of a strip beside the circle.

## Main results

* `FurtherProofs.ContactClass.exists_bandEnd`: an end of such a half.
* `FurtherProofs.ContactClass.exists_isBridges`: the bridges.
-/

open Set Function Filter Topology
open FloerAnalysis.Isotopy (IsBand)
open scoped ContDiff Manifold Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {L N : ℝ × ℝ → S}

/-- **The end of a line of a band** on the core of another one, in the coordinates of the other one.
The line leaves it to the side of positive heights, forward if `σ` is `1` and backward if it is
`-1`. -/
theorem exists_bandEnd (hL : IsBand L) (hN : IsBand N) {c x e σ : ℝ} (hc : |c| < 1) (hσ : σ ≠ 0)
    (he : N (e, c) = L (x, 0)) (hv : ∀ᶠ z in 𝓝 c, N (e, z) ∈ range fun x => L (x, 0))
    (hside : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ p : ℝ × ℝ, 0 < p.2 ∧ p.2 < 1 ∧ N (e + σ * s, c) = L p) :
    ∃ ψ ξ : ℝ → ℝ, ∃ r > 0, ψ 0 = e ∧ ξ 0 = x ∧ ContDiffOn ℝ ∞ ψ (Ioo (-r) r) ∧
      ContDiffOn ℝ ∞ ξ (Ioo (-r) r) ∧
      ∀ t ∈ Ioo (-r) r, 0 < σ * deriv ψ t ∧ L (ξ t, t) = N (ψ t, c) := by
  have hl := hL.isLocalDiffeomorphAt (x, 0) (by simp)
  have hn := hN.isLocalDiffeomorphAt (e, c) hc
  obtain ⟨W, hW⟩ : ∃ W : ℝ × ℝ → ℝ × ℝ, W = fun p => hl.localInverse (N p) := ⟨_, rfl⟩
  have hWd : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ W (e, c) := hW ▸
    IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) hn (he ▸ hl.localInverse_isLocalDiffeomorphAt)
  have hW0 : W (e, c) = (x, 0) := by
    rw [hW]
    simp only
    rw [he]
    exact hl.localInverse_left_inv hl.localInverse_mem_target
  have hsrc : ∀ᶠ p in 𝓝 (e, c), N p ∈ hl.localInverse.source :=
    hN.contMDiff.continuous.continuousAt.eventually
      (hl.localInverse_open_source.mem_nhds (he ▸ hl.localInverse_mem_source))
  have hWs : ∀ᶠ p in 𝓝 (e, c), ContDiffAt ℝ ∞ W p ∧ L (W p) = N p := by
    filter_upwards [hsrc] with p hp
    refine ⟨?_, ?_⟩
    · rw [hW]
      exact ((hl.localInverse_contMDiffOn.contMDiffAt
        (hl.localInverse_open_source.mem_nhds hp)).comp p (hN.contMDiff p)).contDiffAt
    · rw [hW]
      exact hl.localInverse_right_inv hp
  have hWc : ContinuousAt W (e, c) := hWs.self_of_nhds.1.continuousAt
  obtain ⟨D, hD⟩ : ∃ D, D = fderiv ℝ W (e, c) := ⟨_, rfl⟩
  have hWD : HasFDerivAt W D (e, c) :=
    hD ▸ (hWs.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
  have hDb : Bijective D := by
    have h1 := (hWd.mfderivToContinuousLinearEquiv (by simp)).bijective
    rw [hD, ← mfderiv_eq_fderiv]
    exact h1
  -- the core is a line of height zero
  have hline : ∀ᶠ z in 𝓝 c, (W (e, z)).2 = 0 := by
    have h1 : Tendsto (fun z => (e, z)) (𝓝 c) (𝓝 (e, c)) := by
      have h2 : Continuous fun z : ℝ => (e, z) := by fun_prop
      exact h2.tendsto c
    have h2 : ∀ᶠ p in 𝓝 (e, c), |(W p).2| < 1 :=
      ((continuous_abs.comp continuous_snd).continuousAt.comp hWc).eventually
        (gt_mem_nhds (by simp [hW0]))
    filter_upwards [hv, h1.eventually hWs, h1.eventually h2] with z ⟨x', hx'⟩ h3 h4
    exact (hL.injective _ (x', 0) h4 (by simp) (h3.2.trans hx'.symm)).1
  have hD0 : (D (0, 1)).2 = 0 := by
    have h1 : HasDerivAt (fun z => (e, z)) ((0 : ℝ), (1 : ℝ)) c :=
      (hasDerivAt_const c e).prodMk (hasDerivAt_id c)
    have h2 : HasDerivAt (fun z => (W (e, z)).2) (D (0, 1)).2 c := by
      exact hasFDerivAt_snd.comp_hasDerivAt c (hWD.comp_hasDerivAt c h1)
    exact h2.unique ((hasDerivAt_const c (0 : ℝ)).congr_of_eventuallyEq hline)
  have hD1 : (D (1, 0)).2 ≠ 0 := fun h0 => by
    obtain ⟨v, hv⟩ := hDb.2 (0, 1)
    have h1 : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [h1, map_add, map_smul, map_smul] at hv
    have h2 := congrArg Prod.snd hv
    simp [h0, hD0] at h2
  -- the height along the line
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun s => (W (s, c)).2 := ⟨_, rfl⟩
  have hsc : Tendsto (fun s => (s, c)) (𝓝 e) (𝓝 (e, c)) := by
    have h2 : Continuous fun s : ℝ => (s, c) := by fun_prop
    exact h2.tendsto e
  have hfs : ∀ᶠ s in 𝓝 e, ContDiffAt ℝ ∞ f s := by
    filter_upwards [hsc.eventually hWs] with s hs
    rw [hf]
    exact contDiff_snd.contDiffAt.comp s (hs.1.comp (f := fun s => (s, c)) s (by fun_prop))
  have hfe : f e = 0 := by rw [hf]; exact congrArg Prod.snd hW0
  have hfd : HasDerivAt f (D (1, 0)).2 e := by
    have h1 : HasDerivAt (fun s => (s, c)) ((1 : ℝ), (0 : ℝ)) e :=
      (hasDerivAt_id e).prodMk (hasDerivAt_const e c)
    rw [hf]
    exact hasFDerivAt_snd.comp_hasDerivAt e (hWD.comp_hasDerivAt e h1)
  have hfb : Bijective (fderiv ℝ f e) := by
    have h1 : ∀ t : ℝ, fderiv ℝ f e t = t * (D (1, 0)).2 := fun t => by
      rw [hfd.hasFDerivAt.fderiv]
      simp
    refine ⟨fun s t he => ?_, fun t => ⟨t / (D (1, 0)).2, ?_⟩⟩
    · rw [h1, h1] at he
      exact mul_right_cancel₀ hD1 he
    · rw [h1, div_mul_cancel₀ _ hD1]
  have hfl : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f e :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (hfs.mono fun s hs => hs.contMDiffAt) (by
        rw [mfderiv_eq_fderiv]
        exact hfb)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℝ, ψ = hfl.localInverse := ⟨_, rfl⟩
  have hsrc0 : hfl.localInverse.source ∈ 𝓝 (0 : ℝ) :=
    hfl.localInverse_open_source.mem_nhds (hfe ▸ hfl.localInverse_mem_source)
  have hψ0 : ψ 0 = e := by
    rw [hψ, ← hfe]
    exact hfl.localInverse_left_inv hfl.localInverse_mem_target
  have hψs : ∀ t ∈ hfl.localInverse.source, ContDiffAt ℝ ∞ ψ t := fun t ht => hψ ▸
    (hfl.localInverse_contMDiffOn.contMDiffAt
      (hfl.localInverse_open_source.mem_nhds ht)).contDiffAt
  have hfψ : ∀ t ∈ hfl.localInverse.source, f (ψ t) = t := fun t ht => by
    rw [hψ]
    exact hfl.localInverse_right_inv ht
  have hψc : Tendsto ψ (𝓝 0) (𝓝 e) := hψ0 ▸ (hψs 0 (mem_of_mem_nhds hsrc0)).continuousAt
  have hψW : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ W (ψ t, c) ∧ L ((W (ψ t, c)).1, t) = N (ψ t, c) := by
    filter_upwards [hψc.eventually (hsc.eventually hWs), hsrc0] with t ht hts
    refine ⟨ht.1, ?_⟩
    have h1 : (W (ψ t, c)).2 = t := by
      have := hfψ t hts
      rwa [hf] at this
    rw [← ht.2]
    exact congrArg L (Prod.ext rfl h1.symm)
  -- it grows to the given side
  have hψd : ∀ t ∈ hfl.localInverse.source, HasDerivAt ψ (deriv ψ t) t := fun t ht =>
    ((hψs t ht).differentiableAt (by simp)).hasDerivAt
  have hψ1 : (D (1, 0)).2 * deriv ψ 0 = 1 := by
    have h1 : HasDerivAt (fun t => f (ψ t)) ((D (1, 0)).2 * deriv ψ 0) 0 :=
      HasDerivAt.comp 0 (hψ0.symm ▸ hfd) (hψd 0 (mem_of_mem_nhds hsrc0))
    exact h1.unique ((hasDerivAt_id 0).congr_of_eventuallyEq (mem_of_superset hsrc0 hfψ))
  have hpos : 0 < σ * deriv ψ 0 := by
    by_contra! h0
    have h1 : deriv ψ 0 ≠ 0 := fun h1 => by simp [h1] at hψ1
    have h2 : deriv ψ 0 / σ < 0 := by
      have h3 := lt_of_le_of_ne h0 (mul_ne_zero hσ h1)
      have h4 : deriv ψ 0 / σ = σ * deriv ψ 0 / (σ * σ) := by field_simp
      rw [h4]
      exact div_neg_of_neg_of_pos h3 (mul_self_pos.2 hσ)
    have h3 : HasDerivAt (fun t => (ψ t - e) / σ) (deriv ψ 0 / σ) 0 :=
      ((hψd 0 (mem_of_mem_nhds hsrc0)).sub_const e).div_const σ
    have h4 : ∀ᶠ t in 𝓝[<] (0 : ℝ), 0 < (ψ t - e) / σ := by
      have h5 := (hasDerivAt_iff_tendsto_slope.1 h3).eventually (gt_mem_nhds h2)
      have h6 : 𝓝[<] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun t (ht : t < 0) => ht.ne
      filter_upwards [h6 h5, self_mem_nhdsWithin] with t ht ht0
      rw [slope_def_field, hψ0, sub_self, zero_div, sub_zero, sub_zero] at ht
      by_contra! h7
      exact ht.not_ge (div_nonneg_of_nonpos h7 (le_of_lt ht0))
    have h5 : Tendsto (fun t => (ψ t - e) / σ) (𝓝[<] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, h4⟩
      have h6 := h3.continuousAt.tendsto
      rw [hψ0, sub_self, zero_div] at h6
      exact h6.mono_left nhdsWithin_le_nhds
    obtain ⟨t, ⟨p, hp0, hp1, hp⟩, ht, ht0, ht1⟩ := ((h5.eventually hside).and
      ((hψW.filter_mono nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin.and
        ((lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)).filter_mono nhdsWithin_le_nhds)))).exists
    rw [mul_div_cancel₀ _ hσ, add_sub_cancel, ← ht.2] at hp
    have h6 := (hL.injective _ p (abs_lt.2 ⟨ht1, (mem_Iio.1 ht0).trans_le zero_le_one⟩)
      (abs_lt.2 ⟨lt_of_le_of_lt (by norm_num) hp0, hp1⟩) hp).1
    simp only at h6
    exact (mem_Iio.1 ht0).not_ge (hp0.le.trans h6.ge)
  have hpos' : ∀ᶠ t in 𝓝 0, 0 < σ * deriv ψ t := by
    have h1 : ContinuousAt (deriv ψ) 0 := by
      have h2 : ContDiffOn ℝ ∞ ψ hfl.localInverse.source := fun t ht => (hψs t ht).contDiffWithinAt
      exact (h2.continuousOn_deriv_of_isOpen hfl.localInverse_open_source (by simp)).continuousAt
        hsrc0
    exact (continuousAt_const.mul h1).eventually (lt_mem_nhds hpos)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 ((hψW.and hpos').and hsrc0)
  have hb : ∀ t ∈ Ioo (-r) r, dist t 0 < r := fun t ht => by
    rw [dist_zero_right]
    exact abs_lt.2 ht
  refine ⟨ψ, fun t => (W (ψ t, c)).1, r, hr, hψ0, ?_, fun t ht =>
    (hψs t (hball (hb t ht)).2).contDiffWithinAt, fun t ht => ?_, fun t ht =>
    ⟨(hball (hb t ht)).1.2, (hball (hb t ht)).1.1.2⟩⟩
  · simp only
    rw [hψ0, hW0]
  · exact (contDiff_fst.contDiffAt.comp t ((hball (hb t ht)).1.1.1.comp (f := fun t => (ψ t, c)) t
      ((hψs t (hball (hb t ht)).2).prodMk contDiffAt_const))).contDiffWithinAt

/-- A time for a path of the line, which has given germs at the ends and unit speed at a given
place. -/
theorem exists_lineTime {ψ₀ ψ₁ : ℝ → ℝ} {r y : ℝ} (hr : 0 < r)
    (h₀ : ContDiffOn ℝ ∞ ψ₀ (Ioo (-r) r)) (h₁ : ContDiffOn ℝ ∞ ψ₁ (Ioo (-r) r))
    (h₀' : ∀ t ∈ Ioo (-r) r, 0 < deriv ψ₀ t) (h₁' : ∀ t ∈ Ioo (-r) r, deriv ψ₁ t < 0)
    (hy : y ∈ Ioo (ψ₀ 0) (ψ₁ 0)) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t, 0 < deriv θ t) ∧ (∀ᶠ s in 𝓝 0, θ s = y + s) ∧
      ∃ h ∈ Ioo 0 r, ∀ t ∈ Icc 0 h, θ (t - 1) = ψ₀ t ∧ θ (1 - t) = ψ₁ t := by
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.2 hr, hr⟩
  have hc₀ := h₀.continuousOn.continuousAt (Ioo_mem_nhds h0.1 h0.2)
  have hc₁ := h₁.continuousOn.continuousAt (Ioo_mem_nhds h0.1 h0.2)
  obtain ⟨h, ⟨⟨h2, h3⟩, h4, h5⟩, h1⟩ : ∃ h : ℝ, ((ψ₀ h < y - h ∧ y + h < ψ₁ h) ∧ h < r ∧
      h < 1 / 2) ∧ 0 < h := by
    refine (Eventually.and (Eventually.filter_mono nhdsWithin_le_nhds ?_)
      self_mem_nhdsWithin).exists (f := 𝓝[>] (0 : ℝ))
    exact ((hc₀.eventually_lt (by fun_prop) (by simpa using hy.1)).and
      (ContinuousAt.eventually_lt (by fun_prop) hc₁ (by simpa using hy.2))).and
      ((gt_mem_nhds hr).and (gt_mem_nhds (by norm_num)))
  have hd : ∀ {ψ : ℝ → ℝ} {t : ℝ}, ContDiffOn ℝ ∞ ψ (Ioo (-r) r) → t ∈ Ioo (-r) r →
      HasDerivAt ψ (deriv ψ t) t := fun h ht =>
    ((h.contDiffAt (Ioo_mem_nhds ht.1 ht.2)).differentiableAt (by simp)).hasDerivAt
  obtain ⟨θ₁, hθ₁, hθ₁', hl, hm⟩ := Real.exists_increasing_join (f := fun s => ψ₀ (s + 1))
    (g := fun s => y + s) (p := -1 - r) (q := -1 + r) (p' := -2) (q' := 2) (a₀ := -1)
    (a := -1 + h) (b := -h) (b₀ := h)
    (h₀.comp (by fun_prop) fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    (fun s hs => by
      have h6 : s + 1 ∈ Ioo (-r) r := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [((hd h₀ h6).comp_add_const s 1).deriv]
      exact h₀' _ h6)
    (by fun_prop) (fun s _ => by
      rw [((hasDerivAt_id' s).const_add y).deriv]
      exact one_pos)
    (by linarith) (le_add_of_nonneg_right h1.le) (add_lt_add_of_le_of_lt (by norm_num) h4)
        (by linarith)
        (neg_lt_neg (h5.trans_le (by norm_num)))
        (neg_le_self h1.le)
    (h5.trans_le (by norm_num)) (by
      rw [neg_add_cancel_comm]
      exact h2)
  obtain ⟨θ, hθ, hθ', hl', hm'⟩ := Real.exists_increasing_join (f := θ₁)
    (g := fun s => ψ₁ (1 - s)) (p := -2) (q := 2) (p' := 1 - r) (q' := 1 + r) (a₀ := -1)
    (a := h) (b := 1 - h) (b₀ := 1) hθ₁.contDiffOn (fun s _ => hθ₁' s)
    (h₁.comp (by fun_prop) fun s hs => ⟨by linarith [hs.2], sub_lt_comm.1 hs.1⟩)
    (fun s hs => by
      have h6 : 1 - s ∈ Ioo (-r) r := ⟨by linarith [hs.2], sub_lt_comm.1 hs.1⟩
      rw [((hd h₁ h6).comp_const_sub 1 s).deriv]
      exact neg_pos.2 (h₁' _ h6))
    (by norm_num) (le_trans (by norm_num) h1.le) (h5.trans_le (by norm_num))
        (h5.trans_le (le_sub_comm.1 (h5.le.trans (by norm_num)))) (sub_lt_sub_left h4 _)
        (sub_le_self _ h1.le)
    (lt_add_of_pos_right _ (h1.trans_le h4.le)) (by
      rw [hm h ⟨neg_le_self h1.le, le_rfl⟩, sub_sub_cancel]
      exact h3)
  refine ⟨θ, hθ, hθ', ?_, h, ⟨h1, h4⟩, fun t ht => ⟨?_, ?_⟩⟩
  · filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 h1) h1] with s hs
    rw [hl' s ⟨by linarith [hs.1], hs.2.le⟩, hm s ⟨hs.1.le, hs.2.le⟩]
  · rw [hl' (t - 1) ⟨le_sub_iff_add_le.2 (le_trans (by norm_num) ht.1), sub_le_iff_le_add.2
      (le_add_of_le_of_nonneg ht.2 zero_le_one)⟩,
      hl (t - 1) ⟨le_sub_iff_add_le.2 (le_trans (by norm_num) ht.1), sub_le_iff_le_add'.1
          ((sub_le_iff_le_add.2 le_rfl).trans ht.2)⟩, sub_add_cancel]
  · rw [hm' (1 - t) ⟨sub_le_sub (by norm_num) ht.2, sub_le_self _ ht.1⟩, sub_sub_cancel]

/-- **Bridges in bands.**  Halves of lines of disjoint bands, which leave the core of a band and
return to it on the side of positive heights, are bridges of a strip beside the core. -/
theorem exists_isBridges [T2Space S] {κ : Type*} [Finite κ] {N : κ → ℝ × ℝ → S} (hL : IsBand L)
    (hN : ∀ k, IsBand (N k))
    (hdis : ∀ i k (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → N i p = N k q → i = k)
    {c y : κ → ℝ} (hc : ∀ k, |c k| < 1) (hy : ∀ k, y k ∈ Ioo (-(π / 2)) (π / 2))
    {x : κ × Bool → ℝ} {x₀ x₁ : ℝ} (hx : ∀ p, x p ∈ Ioo x₀ x₁) (hx₁ : x₁ ≤ x₀ + 2 * π)
    (hend : ∀ k, N k (-(π / 2), c k) = L (x (k, false), 0) ∧
      N k (π / 2, c k) = L (x (k, true), 0))
    (hedge : ∀ k, ∀ᶠ z in 𝓝 (c k), N k (-(π / 2), z) ∈ range (fun x => L (x, 0)) ∧
      N k (π / 2, z) ∈ range fun x => L (x, 0))
    (hoff : ∀ k, ∀ s ∈ Ioo (-(π / 2)) (π / 2), N k (s, c k) ∉ range fun x => L (x, 0))
    (hside : ∀ k, ∀ᶠ s in 𝓝[>] (0 : ℝ),
      (∃ p : ℝ × ℝ, 0 < p.2 ∧ p.2 < 1 ∧ N k (-(π / 2) + s, c k) = L p) ∧
        ∃ p : ℝ × ℝ, 0 < p.2 ∧ p.2 < 1 ∧ N k (π / 2 - s, c k) = L p) {η : ℝ} (hη : 0 < η) :
    ∃ h₀ ≤ η, ∃ m ξ, IsBridges (E := ℂ) L x₀ x₁ h₀ m ξ ∧
      (∀ k, ∀ s ∈ Ioo (-1 : ℝ) 1, ∃ s' ∈ Ioo (-(π / 2)) (π / 2), m k s = N k (s', c k) ∧
        (s' = y k → s = 0)) ∧ ∀ k, ∀ᶠ s in 𝓝 0, m k s = N k (y k + s, c k) := by
  have hkey : ∀ k, ∃ θ : ℝ → ℝ, ∃ ξ : Bool → ℝ → ℝ, ∃ h > 0, h < 1 ∧ ContDiff ℝ ∞ θ ∧
      (∀ t, 0 < deriv θ t) ∧ (∀ᶠ s in 𝓝 0, θ s = y k + s) ∧ θ (-1) = -(π / 2) ∧ θ 1 = π / 2 ∧
      (∀ b, ξ b 0 = x (k, b) ∧ ContDiffOn ℝ ∞ (ξ b) (Ioo (-h) h)) ∧ ∀ t ∈ Ico 0 h,
        N k (θ (t - 1), c k) = L (ξ false t, t) ∧ N k (θ (1 - t), c k) = L (ξ true t, t) := by
    intro k
    obtain ⟨ψ₀, ξ₀, r₀, hr₀, h01, h02, h03, h04, h05⟩ := exists_bandEnd hL (hN k) (hc k)
      one_ne_zero (hend k).1 ((hedge k).mono fun _ h => h.1) (by
        filter_upwards [hside k] with s hs
        rw [one_mul]
        exact hs.1)
    obtain ⟨ψ₁, ξ₁, r₁, hr₁, h11, h12, h13, h14, h15⟩ := exists_bandEnd hL (hN k) (hc k)
      (neg_ne_zero.2 one_ne_zero) (hend k).2 ((hedge k).mono fun _ h => h.2) (by
        filter_upwards [hside k] with s hs
        rw [neg_one_mul, ← sub_eq_add_neg]
        exact hs.2)
    obtain ⟨r, hr⟩ : ∃ r, r = min (min r₀ r₁) 1 := ⟨_, rfl⟩
    have hr0 : r ≤ r₀ := hr ▸ (min_le_left _ _).trans (min_le_left _ _)
    have hr1 : r ≤ r₁ := hr ▸ (min_le_left _ _).trans (min_le_right _ _)
    obtain ⟨θ, hθ, hθ', hθy, h, hh, hθe⟩ := exists_lineTime (ψ₀ := ψ₀) (ψ₁ := ψ₁) (r := r)
      (y := y k) (hr ▸ lt_min (lt_min hr₀ hr₁) one_pos)
      (h03.mono (Ioo_subset_Ioo (neg_le_neg hr0) hr0))
      (h13.mono (Ioo_subset_Ioo (neg_le_neg hr1) hr1))
      (fun t ht => by simpa using (h05 t ⟨by linarith [ht.1], by linarith [ht.2]⟩).1)
      (fun t ht => by simpa using (h15 t ⟨by linarith [ht.1], by linarith [ht.2]⟩).1)
      (by rw [h01, h11]; exact hy k)
    refine ⟨θ, fun b => bif b then ξ₁ else ξ₀, h, hh.1, hh.2.trans_le (hr ▸ min_le_right _ _), hθ,
      hθ', hθy, ?_, ?_, fun b => ?_, fun t ht => ?_⟩
    · rw [← h01, ← (hθe 0 ⟨le_rfl, hh.1.le⟩).1, zero_sub]
    · rw [← h11, ← (hθe 0 ⟨le_rfl, hh.1.le⟩).2, sub_zero]
    · cases b
      · exact ⟨h02, h04.mono (Ioo_subset_Ioo (by linarith [hh.2]) (by linarith [hh.2]))⟩
      · exact ⟨h12, h14.mono (Ioo_subset_Ioo (by linarith [hh.2]) (by linarith [hh.2]))⟩
    · rw [(hθe t ⟨ht.1, ht.2.le⟩).1, (hθe t ⟨ht.1, ht.2.le⟩).2]
      exact ⟨(h05 t ⟨by linarith [ht.1], by linarith [ht.2, hh.2]⟩).2.symm,
        (h15 t ⟨by linarith [ht.1], by linarith [ht.2, hh.2]⟩).2.symm⟩
  choose θ ξ h hh hh1 hθ hθ' hθy hθ0 hθ1 hξ hθe using hkey
  have hmono : ∀ k, StrictMono (θ k) := fun k => strictMono_of_deriv_pos (hθ' k)
  have hmem : ∀ k, ∀ s ∈ Ioo (-1 : ℝ) 1, θ k s ∈ Ioo (-(π / 2)) (π / 2) := fun k s hs =>
    ⟨hθ0 k ▸ hmono k hs.1, hθ1 k ▸ hmono k hs.2⟩
  have hzero : ∀ k, θ k 0 = y k := fun k => by rw [(hθy k).self_of_nhds, add_zero]
  obtain ⟨m, hm⟩ : ∃ m : κ → ℝ → S, m = fun k s => N k (θ k s, c k) := ⟨_, rfl⟩
  have hinj : ∀ i k, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, m i s = m k t → i = k ∧ s = t := by
    intro i k s hs t ht he
    rw [hm] at he
    obtain rfl := hdis i k _ _ (hc i) (hc k) he
    have h1 := (hmono i).monotone hs.1
    have h2 := (hmono i).monotone hs.2
    have h3 := (hmono i).monotone ht.1
    have h4 := (hmono i).monotone ht.2
    rw [hθ0] at h1 h3
    rw [hθ1] at h2 h4
    have h5 := (hN i).eq_of_abs_lt (hc i) (hc i) he
      (abs_lt.2 ⟨by simp only; linarith [Real.pi_pos], by simp only; linarith [Real.pi_pos]⟩)
    exact ⟨rfl, (hmono i).injective (Prod.mk.inj h5).1⟩
  -- the middle parts miss the strip near the core
  have hfar : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ k, ∀ u ∈ Icc x₀ x₁, L (u, t) ∉ m k '' Icc (-1 + h k) (1 - h k) :=
      eventually_all.2 fun k => by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun u _ => ?_
    have h1 : Continuous (m k) := by
      rw [hm]
      exact (hN k).contMDiff.continuous.comp ((hθ k).continuous.prodMk continuous_const)
    have h2 : Continuous fun z : ℝ × ℝ => L (z.2, z.1) :=
      hL.contMDiff.continuous.comp (continuous_snd.prodMk continuous_fst)
    refine h2.continuousAt.eventually
      ((isCompact_Icc.image h1).isClosed.isOpen_compl.mem_nhds ?_)
    rintro ⟨s, hs, he⟩
    refine hoff k (θ k s) (hmem k s ⟨by linarith [hs.1, hh k], by linarith [hs.2, hh k]⟩) ⟨u, ?_⟩
    rw [hm] at he
    exact he.symm
  have hfoot : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ p : κ × Bool, ξ p.1 p.2 t ∈ Ioo x₀ x₁ :=
      eventually_all.2 fun p => by
    have h1 := ((hξ p.1 p.2).2.continuousOn.continuousAt
      (Ioo_mem_nhds (neg_lt_zero.2 (hh p.1)) (hh p.1)))
    refine h1.eventually (isOpen_Ioo.mem_nhds ?_)
    rw [(hξ p.1 p.2).1]
    exact hx p
  obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff.1 (hfar.and hfoot)
  obtain ⟨h₀, ⟨⟨h1, h2⟩, h3, h4⟩, h0⟩ : ∃ h₀ : ℝ, ((h₀ < e ∧ h₀ < η) ∧ h₀ < 1 ∧ ∀ k, h₀ < h k) ∧
      0 < h₀ := by
    refine (Eventually.and (Eventually.filter_mono nhdsWithin_le_nhds ?_)
      self_mem_nhdsWithin).exists (f := 𝓝[>] (0 : ℝ))
    exact ((gt_mem_nhds he).and (gt_mem_nhds hη)).and ((gt_mem_nhds one_pos).and
      (eventually_all.2 fun k => gt_mem_nhds (hh k)))
  have hb : ∀ t ∈ Ioo 0 h₀, dist t 0 < e := fun t ht => by
    rw [dist_zero_right, Real.norm_of_nonneg ht.1.le]
    exact ht.2.trans h1
  refine ⟨h₀, h2.le, m, fun p => ξ p.1 p.2, ⟨fun p hp => ?_, fun p hp q hq he => ?_, h0, h3.le,
    fun k s hs => ?_, fun i k s hs t ht => ?_, fun p => ?_, fun p t ht => ?_, fun p q he => ?_,
    fun k t ht => ?_, fun k s hs => ?_⟩,
    fun k s hs => ⟨θ k s, hmem k s hs, by rw [hm], fun he => ?_⟩, fun k => ?_⟩
  · exact hL.isLocalDiffeomorphAt p (abs_lt.2 ⟨by linarith [hp.2.1], hp.2.2.trans h3⟩)
  · exact hL.eq_of_abs_lt (abs_lt.2 ⟨by linarith [hp.2.1], hp.2.2.trans h3⟩)
      (abs_lt.2 ⟨by linarith [hq.2.1], hq.2.2.trans h3⟩) he
      (abs_lt.2 ⟨by linarith [hp.1.1, hq.1.2], by linarith [hp.1.2, hq.1.1]⟩)
  · rw [hm]
    have h5 := (hN k).isLocalDiffeomorphAt (θ k s, c k) (hc k)
    exact curve_comp_immersed (γ := fun s => (θ k s, c k)) h5.contMDiffAt
      (h5.mfderivToContinuousLinearEquiv (by simp)).injective
      ((hθ k).contDiffAt.prodMk contDiffAt_const)
      ((((hθ k).differentiable (by simp)) s).hasDerivAt.prodMk (hasDerivAt_const s (c k)))
      fun h6 => (hθ' k s).ne' (Prod.mk.inj h6).1
  · exact hinj i k s (Ioo_subset_Icc_self hs) t (Ioo_subset_Icc_self ht)
  · exact (hξ p.1 p.2).2.mono (Ioo_subset_Ioo (neg_le_neg (h4 p.1).le) (h4 p.1).le)
  · exact (hball (hb t ht)).2 p
  · have h5 : ∀ p : κ × Bool, m p.1 (bif p.2 then 1 else -1) = L (ξ p.1 p.2 0, 0) := by
      rintro ⟨k, b⟩
      rw [(hξ k b).1, hm]
      cases b
      · exact (congrArg (fun u => N k (u, c k)) (hθ0 k)).trans (hend k).1
      · exact (congrArg (fun u => N k (u, c k)) (hθ1 k)).trans (hend k).2
    have h6 : ∀ b : Bool, (bif b then (1 : ℝ) else -1) ∈ Icc (-1 : ℝ) 1 := fun b => by
      cases b <;> norm_num
    obtain ⟨h7, h8⟩ := hinj p.1 q.1 _ (h6 p.2) _ (h6 q.2) (by
      rw [h5, h5]
      exact congrArg (fun u => L (u, 0)) he)
    have h9 : ∀ b b' : Bool, (bif b then (1 : ℝ) else -1) = (bif b' then 1 else -1) → b = b' := by
      intro b b'
      cases b <;> cases b' <;> norm_num
    exact Prod.ext h7 (h9 _ _ h8)
  · rw [hm]
    exact hθe k t ⟨ht.1.le, ht.2.trans (h4 k)⟩
  · rintro ⟨p, hp, he⟩
    have h5 : dist p.2 0 < e := hb p.2 hp.2
    rcases le_or_gt |s| (1 - h k) with h6 | h6
    · refine (hball h5).1 k p.1 ⟨hp.1.1.le, hp.1.2.le⟩ ⟨s, ?_, he.symm⟩
      exact ⟨by linarith [(abs_le.1 h6).1], (abs_le.1 h6).2⟩
    · have h7 : ∃ u, m k s = L (u, 1 - |s|) := by
        have h8 := hθe k (1 - |s|) ⟨by linarith, by linarith⟩
        rw [hm]
        rcases le_total 0 s with h9 | h9
        · rw [abs_of_nonneg h9] at h8 ⊢
          rw [sub_sub_cancel] at h8
          exact ⟨_, h8.2⟩
        · rw [abs_of_nonpos h9] at h8 ⊢
          rw [show 1 - -s - 1 = s by ring] at h8
          exact ⟨_, h8.1⟩
      obtain ⟨u, hu⟩ := h7
      have h8 := (hL.injective p (u, 1 - |s|) (abs_lt.2 ⟨by linarith [hp.2.1], hp.2.2.trans h3⟩)
        (abs_lt.2 ⟨by simp only; linarith [hh1 k], by simp only; linarith [hh1 k]⟩)
        (he.trans hu)).1
      simp only at h8
      linarith [hp.2.2]
  · exact (hmono k).injective (he.trans (hzero k).symm)
  · filter_upwards [hθy k] with s hs
    rw [hm]
    exact congrArg (fun u => N k (u, c k)) hs

end FurtherProofs.ContactClass
