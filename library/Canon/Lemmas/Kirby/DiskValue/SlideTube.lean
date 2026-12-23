/-
The tube of a handle slide.
-/
import Canon.Lemmas.Kirby.DiskValue.LinearBand
import Canon.Lemmas.Kirby.DiskValue.Tube
import Canon.Lemmas.Kirby.EmbeddedTangle.AdaptedTube

/-!
# The tube of a handle slide

A component of a Kirby tangle slides over a closed one, in a box where both are vertical lines.
Round the annulus from the closed component to its parallel there is a tube, which is affine in the
box and in which the disks are cross-sections.

## Main results

* `Kirby.CubeTangle.IsParallel.exists_slideTube`: the tube.
-/

open Set Filter Function Metric Topology RibbonGraphB TangleB
open scoped ContDiff

noncomputable section

namespace Kirby

namespace CubeTangle

variable {X Y : Finset ℝ} {K : CubeTangle X Y} {a a' : ℝ × ℝ → ℝ × ℝ × ℝ}

/-- A parallel depends on the annulus only. -/
theorem IsParallel.congr (h : K.IsParallel a) (ha' : ContDiff ℝ ∞ a')
    (hper : ∀ t u, a' (t + 4, u) = a' (t, u)) (e : EqOn a' a (univ ×ˢ Icc 0 1)) :
    K.IsParallel a' := by
  have hd : ∀ q ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1, fderiv ℝ a' q = fderiv ℝ a q := fun q hq => by
    have h1 := (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (zero_lt_one (α := ℝ)))) q hq
    rw [← (ha'.differentiable (by simp) q).fderivWithin h1,
      ← (h.1.1.differentiable (by simp) q).fderivWithin h1]
    exact fderivWithin_congr e (e hq)
  have hR : Ico (-1 : ℝ) 3 ×ˢ Icc (0 : ℝ) 1 ⊆ univ ×ˢ Icc (0 : ℝ) 1 :=
    prod_mono_left (subset_univ _)
  have h0 : (fun t => a' (t, 0)) = fun t => a (t, 0) :=
    funext fun t => e ⟨mem_univ _, left_mem_Icc.2 zero_le_one⟩
  obtain ⟨⟨ha, hai, hab, had⟩, hper', hC, hK, hrim, hdisk⟩ := h
  refine ⟨⟨ha', hai.congr (e.mono hR).symm, hab.congr (e.mono hR).symm, fun q hq => ?_⟩, hper,
    h0 ▸ hC, by rw [e.image_eq, h0, hK], by rwa [e.image_eq], fun i w hw t u hu h1 => ?_⟩
  · have h1 : Differentiable ℝ proj := differentiable_fst.prodMk differentiable_snd.snd
    rw [fderiv_comp _ (h1 _) (ha'.differentiable (by simp) _), hd q (hR hq), e (hR hq),
      ← fderiv_comp _ (h1 _) (ha.differentiable (by simp) _)]
    exact had q hq
  · have h2 := fun v hv => e (x := (t, v)) ⟨mem_univ _, hv⟩
    rw [hd _ ⟨mem_univ _, hu⟩]
    obtain ⟨h3, h4⟩ := hdisk i w hw t u hu (h1.trans (h2 u hu))
    exact ⟨h3, fun v hv => h2 v hv ▸ h4 v hv⟩

/-- **The tube of a slide.** -/
theorem IsParallel.exists_slideTube (h : K.IsParallel a) {c d r s h' : ℝ}
    {B : Set (ℝ × ℝ × ℝ)} (hr : 0 < r) (hs : 0 < s) (hh : 0 < h')
    (hB : B = {q | |q.1 - c| < 4 * r ∧ |q.2.1| < s ∧ |q.2.2 - d| < 2 * h'})
    (hBd : ∀ Δ ∈ K.disks, Disjoint Δ B)
    (hab : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      a (t, u) = (c + (2 * u - 3) * r, 0, d + 2 * h' * t))
    (hab' : ∀ t ∈ Icc (1 : ℝ) 3, ∀ u ∈ Icc (0 : ℝ) 1, a (t, u) ∉ B) :
    ∃ A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ A ∧ (∀ t p, A (t + 4, p) = A (t, p)) ∧
      (∀ t, ∀ u ∈ Icc (0 : ℝ) 1, A (t, u, 0) = a (t, u) ∧ ∃ c : ℝ,
        fderiv ℝ A (t, u, 0) (0, 0, 1) = (0, -1, 0) + c • fderiv ℝ A (t, u, 0) (1, 0, 0)) ∧
      (∀ s, det3 (fderiv ℝ A (s, 0, 0) (1, 0, 0)) (fderiv ℝ A (s, 0, 0) (0, 1, 0))
        (fderiv ℝ A (s, 0, 0) (0, 0, 1)) < 0) ∧
      (∀ t ∈ Icc (-7 / 8 : ℝ) (7 / 8), ∀ u w,
        A (t, u, w) = (c + (2 * u - 3) * r, -w, d + 2 * h' * t)) ∧
      ∀ Δ ∈ K.disks, ∀ t, a (t, 0) ∈ Δ → ∀ᶠ q in 𝓝 (t, 0, 0), A q ∈ Δ ↔ q.1 = t := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  -- the derivative across the annulus
  have hfd : ∀ {f : ℝ × ℝ → ℝ × ℝ × ℝ}, ContDiff ℝ ∞ f → ∀ {s v},
      (∀ u ∈ Icc (0 : ℝ) 1, f (s, u) = f (s, 0) + u • v) → fderiv ℝ f (s, 0) (0, 1) = v := by
    intro f hf s v hv
    have h1 : HasDerivAt (fun u => f (s, u)) (fderiv ℝ f (s, 0) (0, 1)) 0 :=
      (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_const 0 s).prodMk (hasDerivAt_id 0))
    have h2 : HasDerivAt (fun u : ℝ => f (s, 0) + u • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (f (s, 0))
    exact (uniqueDiffOn_Icc zero_lt_one 0 h01).eq_deriv _ h1.hasDerivWithinAt
      (h2.hasDerivWithinAt.congr hv (hv 0 h01))
  -- the middle part of the box
  let F : Set (ℝ × ℝ × ℝ) :=
    {q | |q.1 - c| ≤ 31 / 8 * r ∧ |q.2.1| ≤ 3 / 4 * s ∧ |q.2.2 - d| ≤ 7 / 4 * h'}
  have hF : IsClosed F := (isClosed_le (by fun_prop) continuous_const).and
    ((isClosed_le (by fun_prop) continuous_const).and
      (isClosed_le (by fun_prop) continuous_const))
  have hFB : F ⊆ B := fun q ⟨h1, h2, h3⟩ => by
    rw [hB]
    exact ⟨by linarith, by linarith, by linarith⟩
  have hlin : ∀ t, a (t, 0) ∈ F → ∃ e : ℝ, ∀ᶠ s in 𝓝 t, ∀ u ∈ Icc (0 : ℝ) 1,
      a (s, u) = (c + (2 * u - 3) * r, 0, d + 2 * h' * (s - e)) := fun t ht => by
    obtain ⟨n, hn, hn'⟩ := exists_sub_mem_Ico h.2.1 t
    rw [← hn'] at ht
    have h1 : t - n * 4 ∈ Ioo (-1 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne hn.1 fun h1 => ?_, lt_of_not_ge fun h1 =>
        hab' _ ⟨h1, hn.2.le⟩ 0 h01 (hFB ht)⟩
      rw [← h1, hab _ (by norm_num) 0 h01] at ht
      have h2 := ht.2.2
      simp only [mul_neg, mul_one, add_sub_cancel_left, abs_neg, abs_mul, abs_two,
        abs_of_pos hh] at h2
      linarith
    refine ⟨n * 4, ?_⟩
    have h2 : ContinuousAt (fun s : ℝ => s - n * 4) t := by fun_prop
    filter_upwards [h2 (isOpen_Ioo.mem_nhds h1)] with s hs u hu
    rw [← hn', hab _ ⟨hs.1.le, hs.2.le⟩ u hu]
  obtain ⟨a₁, ha₁, hper₁, he₁, -, hlin₁⟩ := DiskValue.exists_linear_band h.1.1 (T := 4)
    (by norm_num) h.2.1
    (hF.preimage (f := fun t => a (t, 0)) (h.1.1.continuous.comp (by fun_prop)))
    (fun t => by simp only [mem_preimage, h.2.1]) fun t ht => by
      obtain ⟨e, he⟩ := hlin t ht
      filter_upwards [he] with s hs u hu
      have h1 : ∀ u ∈ Icc (0 : ℝ) 1, a (s, u) = a (s, 0) + u • (2 * r, 0, 0) := fun u hu => by
        rw [hs u hu, hs 0 h01]
        ext <;> simp
        ring
      rw [hfd h.1.1 h1, h1 u hu]
  have h₁ := h.congr ha₁ hper₁ fun q hq => he₁ q.1 q.2 hq.2
  obtain ⟨A, hA, hAper, hAa, hAF, hAΔ⟩ := h₁.exists_tube hF fun Δ hΔ => (hBd Δ hΔ).mono_right hFB
  have hAd := hA.differentiable (by simp)
  have had := ha₁.differentiable (by simp)
  have hAt : ∀ t, ∀ u ∈ Icc (0 : ℝ) 1,
      fderiv ℝ A (t, u, 0) (1, 0, 0) = fderiv ℝ a₁ (t, u) (1, 0) := fun t u hu => by
    have h1 : HasDerivAt (fun t => A (t, u, 0)) (fderiv ℝ A (t, u, 0) (1, 0, 0)) t :=
      (hAd _).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t (u, (0 : ℝ))))
    have h2 : HasDerivAt (fun t => a₁ (t, u)) (fderiv ℝ a₁ (t, u) (1, 0)) t :=
      (had _).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t u))
    exact h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun t => (hAa t u hu).1))
  have hAu : ∀ t, fderiv ℝ A (t, 0, 0) (0, 1, 0) = fderiv ℝ a₁ (t, 0) (0, 1) := fun t => by
    have h1 : HasDerivAt (fun u => A (t, u, 0)) (fderiv ℝ A (t, 0, 0) (0, 1, 0)) 0 :=
      (hAd _).hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_const 0 t).prodMk ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 0)))
    have h2 : HasDerivAt (fun u => a₁ (t, u)) (fderiv ℝ a₁ (t, 0) (0, 1)) 0 :=
      (had _).hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const 0 t).prodMk (hasDerivAt_id 0))
    exact (uniqueDiffOn_Icc zero_lt_one 0 h01).eq_deriv _ h1.hasDerivWithinAt
      (h2.hasDerivWithinAt.congr (fun u hu => (hAa t u hu).1) (hAa t 0 h01).1)
  have hbox : ∀ t ∈ Icc (-7 / 8 : ℝ) (7 / 8), ∀ u w,
      A (t, u, w) = (c + (2 * u - 3) * r, -w, d + 2 * h' * t) := fun t ht u w => by
    have ht' : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1 : a (t, 0) ∈ F := by
      rw [hab t ht' 0 h01]
      refine ⟨?_, by simpa using hs.le, ?_⟩
      · rw [show c + (2 * 0 - 3) * r - c = -(3 * r) by ring, abs_neg, abs_of_pos (by positivity)]
        linarith
      · rw [add_sub_cancel_left, abs_mul, abs_of_pos (by positivity)]
        nlinarith [abs_le.2 ⟨(by linarith [ht.1] : -(7 / 8) ≤ t), ht.2⟩]
    rw [hAF t (he₁ t 0 h01 ▸ h1), (hlin₁ t h1).self_of_nhds u, hab t ht' 0 h01,
      hfd h.1.1 (v := (2 * r, 0, 0)) fun u hu => ?_]
    · ext <;> simp
      ring
    · rw [hab t ht' u hu, hab t ht' 0 h01]
      ext <;> simp
      ring
  refine ⟨A, hA, hAper, fun t u hu => ⟨(hAa t u hu).1.trans (he₁ t u hu), ?_⟩, fun t => ?_, hbox,
    fun Δ hΔ t ht => hAΔ Δ hΔ t (he₁ t 0 h01 ▸ ht) 0 h01⟩
  · rw [hAt t u hu]
    exact (hAa t u hu).2
  · -- the orientation
    let f : ℝ → ℝ := fun t => det3 (fderiv ℝ A (t, 0, 0) (1, 0, 0)) (fderiv ℝ A (t, 0, 0) (0, 1, 0))
      (fderiv ℝ A (t, 0, 0) (0, 0, 1))
    have hf : Continuous f := by
      have h1 := hA.continuous_fderiv (by simp)
      unfold f det3
      fun_prop
    have hf0 : ∀ t, f t ≠ 0 := fun t h0 => by
      have h1 := h₁.injective_fderiv t h01
      have h2 : HasFDerivAt (proj ∘ a₁) _ (t, (0 : ℝ)) :=
        (had _).hasFDerivAt.fst.prodMk (had _).hasFDerivAt.snd.snd
      rw [h2.fderiv] at h1
      obtain ⟨e, he⟩ := (hAa t 0 h01).2
      simp only [f, hAt t 0 h01, hAu, he, det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul] at h0
      -- a dependence of the projections
      set x := fderiv ℝ a₁ (t, 0) (1, 0) with hx
      set y := fderiv ℝ a₁ (t, 0) (0, 1) with hy
      have h3 : ∀ α β : ℝ, α * x.1 + β * y.1 = 0 → α * x.2.2 + β * y.2.2 = 0 → (α, β) = 0 :=
        fun α β h3 h4 => by
          have h5 : fderiv ℝ a₁ (t, 0) (α, β) = α • x + β • y := by
            rw [hx, hy, ← map_smul, ← map_smul, ← map_add]
            simp
          refine h1 ((Prod.ext ?_ ?_).trans (map_zero _).symm)
          · simpa [h5] using h3
          · simpa [h5] using h4
      obtain ⟨h4, h5⟩ := Prod.ext_iff.1 (h3 y.1 (-x.1) (by ring) (by linear_combination -h0))
      obtain ⟨h6, h7⟩ := Prod.ext_iff.1 (h3 y.2.2 (-x.2.2) (by linear_combination h0) (by ring))
      have h8 := h3 1 0 (by simpa using h5) (by simpa using h7)
      exact one_ne_zero (Prod.ext_iff.1 h8).1
    have hf1 : f 0 < 0 := by
      have h1 : A =ᶠ[𝓝 (0, 0, 0)]
          fun q => (c + (2 * q.2.1 - 3) * r, -q.2.2, d + 2 * h' * q.1) := by
        have h2 : Icc (-7 / 8 : ℝ) (7 / 8) ∈ 𝓝 0 := Icc_mem_nhds (by norm_num) (by norm_num)
        filter_upwards [continuousAt_fst (p := ((0 : ℝ), (0 : ℝ), (0 : ℝ))) h2] with q hq
          using hbox q.1 hq _ _
      have h3 := hasFDerivAt_id (𝕜 := ℝ) ((0 : ℝ), (0 : ℝ), (0 : ℝ))
      have h2 : HasFDerivAt
          (fun q : ℝ × ℝ × ℝ => (c + (2 * q.2.1 - 3) * r, -q.2.2, d + 2 * h' * q.1)) _ (0, 0, 0) :=
        ((((h3.snd.fst.const_mul 2).sub_const 3).mul_const r).const_add c).prodMk
          (h3.snd.snd.fun_neg.prodMk ((h3.fst.const_mul (2 * h')).const_add d))
      simp only [f, h1.fderiv_eq, h2.fderiv]
      simp [det3]
      positivity
    by_contra! h1
    obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hf ⟨0, hf1.le⟩ ⟨t, h1⟩
    exact hf0 t ht

end CubeTangle

end Kirby

end
