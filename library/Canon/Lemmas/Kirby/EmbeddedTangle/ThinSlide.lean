/-
Slides over a parallel that is close to the closed component.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.ParallelAnnulus
import Canon.Lemmas.Kirby.EmbeddedTangle.PlaneIsotopy
import Canon.Lemmas.Kirby.EmbeddedTangle.WideTurns

/-!
# Slides over a thin annulus

In a slide a component is replaced by its sum with a parallel of a closed component.  By an isotopy
this parallel comes as close to the closed component as one likes, without a change of the disks.

## Main results

* `Kirby.CubeTangle.exists_thin_slide`: the slide over the close parallel.
-/

open Set Function Filter Topology Manifold TangleB

noncomputable section

namespace Kirby.CubeTangle

variable {X Y : Finset ℝ} {K K' : CubeTangle X Y} {a : ℝ × ℝ → ℝ × ℝ × ℝ}

/-- **Thin slides.**  The result `K'` of a slide is isotopic to a Kirby tangle with the parallel
`a (·, ε)` in place of `a (·, 1)`.  In the box `B` this parallel is vertical near the bottom and the
top, and in the middle it is joined to the component that slides by a maximum and a minimum. -/
theorem exists_thin_slide {c d r s h : ℝ} {B : Set (ℝ × ℝ × ℝ)} (ha : K.IsParallel a)
    (hr : 0 < r) (hs : 0 < s) (hh : 0 < h)
    (hB : B = {q | |q.1 - c| < 4 * r ∧ |q.2.1| < s ∧ |q.2.2 - d| < 2 * h})
    (hBo : B ⊆ openBox 1 1) (hBd : ∀ Δ ∈ K.disks, Disjoint Δ B)
    (hab : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      a (t, u) = (c + (2 * u - 3) * r, 0, d + 2 * h * t))
    (hab' : ∀ t ∈ Icc (1 : ℝ) 3, ∀ u ∈ Icc (0 : ℝ) 1, a (t, u) ∉ B)
    (hd : K'.disks = K.disks) (hu : K'.undotted = (K.undotted ∪ range fun t => a (t, 1)) \ B ∪
      {q ∈ B | (q.1 = c - 3 * r ∨ ((q.1 - c) / r, (q.2.2 - d) / h) ∈ turns) ∧ q.2.1 = 0})
    {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∃ K'' : CubeTangle X Y, K'.IsIsotopic K'' ∧ K''.disks = K.disks ∧
      K''.undotted = (K.undotted ∪ range fun t => a (t, ε)) \ B ∪
        {q ∈ B | q.2.1 = 0 ∧ (q.1 = c - 3 * r ∨
          h ≤ |q.2.2 - d| ∧ (q.1 = c - 3 * r + 2 * r * ε ∨ q.1 = c + r) ∨
          ((q.1 - (c - r + r * ε)) / (r * (2 - ε)), 2 * (q.2.2 - d) / h) ∈ turns)} := by
  obtain ⟨θ, f, hθ, hf, hfε, hf1', hfI, hfs, hθS⟩ :=
    exists_isSupportedFamily_turns (c := c) (d := d) hr hh hε
  have hf1 : ∀ t ∈ Icc (1 : ℝ) 3, f t = 1 := fun t ht =>
    hf1' t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨K₂, hK₂, hd₂, hu₂⟩ := K'.exists_isIsotopic_plane hs hθ (B := B) (by
    rw [hB]
    ext q
    simp only [mem_ofPred_eq, mem_prod, mem_Ioo, abs_lt]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
      exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, h3⟩
    · rintro ⟨⟨⟨h1, h2⟩, h4, h5⟩, h3⟩
      exact ⟨⟨by linarith, by linarith⟩, h3, by linarith, by linarith⟩) hBo (hd ▸ hBd)
    (S := {p | p.1 = c - 3 * r ∨ ((p.1 - c) / r, (p.2 - d) / h) ∈ turns}) (by
      rw [hu, union_inter_distrib_right, sdiff_inter_self, empty_union]
      ext q
      simp only [mem_inter_iff, mem_ofPred_eq]
      tauto)
  -- the points of the second Kirby tangle
  have h₂B : ∀ q ∈ B, q ∈ K₂.undotted ↔ q.2.1 = 0 ∧ (q.1 = c - 3 * r ∨ h ≤ |q.2.2 - d| ∧
      (q.1 = c + (2 * f (|q.2.2 - d| / (2 * h)) - 3) * r ∨ q.1 = c + r) ∨
        ((q.1 - (c - r + r * ε)) / (r * (2 - ε)), 2 * (q.2.2 - d) / h) ∈ turns) := fun q hq => by
    have h1 : |q.2.2 - d| < 2 * h := by
      rw [hB] at hq
      exact hq.2.2
    rw [hu₂, ← hθS _ _ h1]
    simp [hq]
  have h₂B' : ∀ q ∉ B, q ∈ K₂.undotted ↔ q ∈ K.undotted ∨ ∃ t, a (t, 1) = q := fun q hq => by
    rw [hu₂, hu]
    simp [hq]
  -- the annulus in the box
  have hf' : f (1 / 2) = ε := hfε _ fun h1 => by linarith [h1.1]
  have hin : ∀ {u z : ℝ}, u ∈ Icc (0 : ℝ) 1 → |z - d| < 2 * h → (c + (2 * u - 3) * r, 0, z) ∈ B :=
    fun {u z} hu hz => by
      rw [hB]
      refine ⟨?_, by simpa using hs, hz⟩
      rw [add_sub_cancel_left, abs_lt]
      constructor <;> nlinarith [hu.1, hu.2]
  have hc : ∀ t ∈ Icc (1 / 2 : ℝ) (7 / 2), t ∉ Icc (1 : ℝ) 3 → ∃ z, |z - d| < 2 * h ∧
      h ≤ |z - d| ∧ f (|z - d| / (2 * h)) = f t ∧
        ∀ u ∈ Icc (0 : ℝ) 1, a (t, u) = (c + (2 * u - 3) * r, 0, z) := by
    intro t ht ht'
    have h2 : (2 * h) ≠ 0 := by positivity
    rcases lt_or_ge t 1 with h1 | h1
    · have h3 : |d + 2 * h * t - d| = 2 * h * t := by
        rw [add_sub_cancel_left, abs_of_nonneg (mul_nonneg (by linarith) (by linarith [ht.1]))]
      refine ⟨d + 2 * h * t, ?_, ?_, ?_, hab t ⟨by linarith [ht.1], h1.le⟩⟩
      · rw [h3]
        nlinarith
      · rw [h3]
        nlinarith [ht.1]
      · rw [h3, mul_div_cancel_left₀ _ h2]
    · have h1' : 3 < t := not_le.1 fun h3 => ht' ⟨h1, h3⟩
      have h3 : |d + 2 * h * (t - 4) - d| = 2 * h * (4 - t) := by
        rw [add_sub_cancel_left, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith)
          (by linarith [ht.2]))]
        ring
      refine ⟨d + 2 * h * (t - 4), ?_, ?_, ?_, fun u hu => ?_⟩
      · rw [h3]
        nlinarith
      · rw [h3]
        nlinarith [ht.2]
      · rw [h3, mul_div_cancel_left₀ _ h2, hfs]
      · have h4 := ha.2.1 (t - 4) u
        rw [sub_add_cancel] at h4
        rw [h4, hab (t - 4) ⟨by linarith, by linarith [ht.2]⟩ u hu]
  have hc' : ∀ z, |z - d| < 2 * h → h ≤ |z - d| →
      ∃ t ∈ Icc (1 / 2 : ℝ) (7 / 2), f (|z - d| / (2 * h)) = f t ∧
        ∀ u ∈ Icc (0 : ℝ) 1, a (t, u) = (c + (2 * u - 3) * r, 0, z) := by
    intro z hz hz'
    have h2 : 0 < 2 * h := by linarith
    have h3 : |z - d| / (2 * h) < 1 := (div_lt_one h2).2 hz
    have h4 : 1 / 2 ≤ |z - d| / (2 * h) := by
      rw [le_div_iff₀ h2]
      linarith
    rcases le_total 0 (z - d) with h1 | h1
    · rw [abs_of_nonneg h1] at h3 h4 ⊢
      refine ⟨_, ⟨h4, by linarith⟩, rfl, fun u hu => ?_⟩
      rw [hab _ ⟨by linarith, h3.le⟩ u hu, mul_div_cancel₀ _ h2.ne', add_sub_cancel]
    · rw [abs_of_nonpos h1] at h3 h4 ⊢
      rw [neg_div] at h3 h4 ⊢
      refine ⟨(z - d) / (2 * h) + 4, ⟨by linarith, by linarith⟩, ?_, fun u hu => ?_⟩
      · rw [← hfs]
        congr 1
        ring
      · rw [ha.2.1, hab _ ⟨by linarith, by linarith⟩ u hu, mul_div_cancel₀ _ h2.ne', add_sub_cancel]
  have hmod : ∀ t, ∀ u ∈ Icc (0 : ℝ) 1, a (t, u) ∉ B →
      ∃ t' ∈ Icc (1 : ℝ) 3, a (t', u) = a (t, u) := by
    intro t u hu h1
    obtain ⟨n, hn, hn'⟩ := exists_sub_mem_Ico ha.2.1 t
    rw [← hn'] at h1 ⊢
    rcases hn.1.eq_or_lt with h2 | h2
    · have h3 := ha.2.1 (-1) u
      norm_num at h3
      exact ⟨3, by norm_num, by rw [← h2, h3]⟩
    · refine ⟨t - n * 4, ⟨?_, hn.2.le⟩, rfl⟩
      by_contra! h3
      refine h1 ?_
      rw [hab _ ⟨h2.le, h3.le⟩ u hu]
      refine hin hu ?_
      rw [add_sub_cancel_left, abs_mul, abs_of_pos (by linarith : 0 < 2 * h)]
      have h4 := abs_lt.2 ⟨h2, h3⟩
      nlinarith
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hT : ∀ {x z : ℝ}, h ≤ |z - d| →
      ((x - (c - r + r * ε)) / (r * (2 - ε)), 2 * (z - d) / h) ∈ turns →
        |z - d| = h ∧ (x = c - 3 * r + 2 * r * ε ∨ x = c + r) := fun {x z} hz hT => by
    have h2 : |2 * (z - d) / h| = 2 * |z - d| / h := by
      rw [abs_div, abs_mul, abs_two, abs_of_pos hh]
    have h3 : 0 < r * (2 - ε) := mul_pos hr (by linarith [hε.2])
    rw [mem_turns_iff (by
      rw [h2, le_div_iff₀ hh]
      linarith), h2, div_le_iff₀ hh, div_eq_iff h3.ne', div_eq_iff h3.ne'] at hT
    exact ⟨by linarith [hT.1], hT.2.imp (fun h4 => by linarith) fun h4 => by linarith⟩
  -- the parallel is moved along the annulus, in coordinates near it
  let F : Set (ℝ × ℝ × ℝ) :=
    {q | |q.1 - c| ≤ 31 / 8 * r ∧ |q.2.1| ≤ 3 / 4 * s ∧ |q.2.2 - d| ≤ 31 / 16 * h}
  have hF : IsClosed F := (isClosed_le (by fun_prop) continuous_const).and
    ((isClosed_le (by fun_prop) continuous_const).and (isClosed_le (by fun_prop) continuous_const))
  have hFB : F ⊆ B := fun q ⟨h1, h2, h3⟩ => by
    rw [hB]
    exact ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨A, hA, -, hAa, hAF, hAΔ⟩ := ha.exists_tube hF fun Δ hΔ => (hBd Δ hΔ).mono_right hFB
  have hI : Icc ε 1 ⊆ Icc 0 1 := Icc_subset_Icc_left hε.1.le
  have hfI' : ∀ t, f t ∈ Icc (0 : ℝ) 1 := fun t => hI (hfI t)
  let p : ℝ × ℝ → ℝ × ℝ × ℝ := fun q => A (q.1, q.2, -0)
  have hpa' : ∀ t, ∀ u ∈ Icc (0 : ℝ) 1, p (t, u) = a (t, u) := fun t u hu => by
    simp only [p, neg_zero, (hAa t u hu).1]
  have hε' : ε ∈ Icc ε 1 := ⟨le_rfl, hε.2.le⟩
  have hKp : K₂.undotted ∩ p '' (Icc (1 / 2) (7 / 2) ×ˢ Icc ε 1) =
      (fun t => p (t, f t)) '' Icc (1 / 2) (7 / 2) := by
    ext q
    constructor
    · rintro ⟨hq, ⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
      suffices e : u = f t from ⟨t, ht, by rw [e]⟩
      have hu' : u ∈ Icc (0 : ℝ) 1 := hI hu
      rw [hpa' t u hu'] at hq
      by_cases h1 : t ∈ Icc (1 : ℝ) 3
      · rcases (h₂B' _ (hab' t h1 u hu')).1 hq with h2 | ⟨t', h2⟩
        · obtain ⟨t', h3⟩ := ha.2.2.2.1.subset ⟨h2, _, ⟨mem_univ _, hu'⟩, rfl⟩
          linarith [hu.1, hε.1, (ha.eq_of_apply_eq h01.1 hu' h3).1]
        · rw [hf1 t h1, (ha.eq_of_apply_eq h01.2 hu' h2).1]
      · obtain ⟨z, hz, hz', hfz, hzu⟩ := hc t ht h1
        rw [hzu u hu'] at hq
        obtain ⟨-, h2 | ⟨-, h2 | h2⟩ | h2⟩ := (h₂B _ (hin hu' hz)).1 hq
        · nlinarith [hu.1, hε.1]
        · rw [hfz] at h2
          exact mul_left_cancel₀ (mul_pos two_pos hr).ne' (by linarith)
        · nlinarith [hu.2]
        · obtain ⟨h3, h2 | h2⟩ := hT hz' h2
          · rw [← hfz, h3, div_mul_cancel_right₀ hh.ne', ← one_div, hf']
            exact mul_left_cancel₀ (mul_pos two_pos hr).ne' (by linarith)
          · nlinarith [hu.2]
    · rintro ⟨t, ht, rfl⟩
      refine ⟨?_, _, ⟨ht, hfI t⟩, rfl⟩
      beta_reduce
      rw [hpa' t _ (hfI' t)]
      by_cases h1 : t ∈ Icc (1 : ℝ) 3
      · exact (h₂B' _ (hab' t h1 _ (hfI' t))).2 (Or.inr ⟨t, by rw [hf1 t h1]⟩)
      · obtain ⟨z, hz, hz', hfz, hzu⟩ := hc t ht h1
        rw [hzu _ (hfI' t)]
        exact (h₂B _ (hin (hfI' t) hz)).2 ⟨rfl, Or.inr (Or.inl ⟨hz', Or.inl (by rw [hfz])⟩)⟩
  have hR : Icc (1 / 2 : ℝ) (7 / 2) ×ˢ Icc ε 1 ⊆ Ico (1 / 2 : ℝ) (1 / 2 + 4) ×ˢ Icc 0 1 :=
    prod_mono (fun t ht => ⟨ht.1, by linarith [ht.2]⟩) hI
  have hAd := hA.differentiable (by simp)
  have hb' : ∀ g : ℝ → ℝ, ∀ t, g t ∈ Icc (0 : ℝ) 1 → (∀ᶠ t' in 𝓝 t, g t' = g t) ∨ a (t, 0) ∈ F →
      ∃ k : ℝ, fderiv ℝ (fun v : ℝ × ℝ × ℝ => A (v.1, v.2.2, -v.2.1)) (t, 0, g t) (0, 1, 0) =
        (0, 1, 0) + k • deriv (fun t => p (t, g t)) t := fun g t ht h1 => by
    have h3 : ((0 : ℝ), (0 : ℝ), (-1 : ℝ)) = -(0, 0, 1) := by simp
    rw [fderiv_turn hA, h3, map_neg]
    rcases h1 with h1 | h1
    · obtain ⟨k, hk⟩ := (hAa t (g t) ht).2
      have h4 : HasDerivAt (fun t' => p (t', g t')) (fderiv ℝ a (t, g t) (1, 0)) t := by
        refine ((ha.1.1.differentiable (by simp) (t, g t)).hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_id t).prodMk (hasDerivAt_const t (g t)))).congr_of_eventuallyEq ?_
        filter_upwards [h1] with t' ht'
        rw [ht', hpa' t' _ ht]
        rfl
      refine ⟨-k, ?_⟩
      rw [h4.deriv, hk, neg_add, neg_smul]
      simp
    · refine ⟨0, ?_⟩
      have h4 : HasDerivAt (fun w => A (t, g t, w)) (0, -1, 0) 0 := by
        simp only [hAF t h1]
        simpa using ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk ((hasDerivAt_id (0 : ℝ)).neg.prodMk
          (hasDerivAt_const (0 : ℝ) (0 : ℝ)))).const_add (a (t, g t))
      rw [((hAd (t, g t, 0)).hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const 0 t).prodMk
        ((hasDerivAt_const 0 (g t)).prodMk (hasDerivAt_id (0 : ℝ))))).unique h4]
      simp
  obtain ⟨K₃, hK₃, hd₃, hu₃⟩ := K₂.exists_isIsotopic_strip (by norm_num)
    (ha.isSlab hA hAa hR) (fun q hq => by
      have h1 := ha.image_subset (mem_image_of_mem a ⟨mem_univ q.1, hI hq.2⟩)
      rwa [← hpa' _ _ (hI hq.2)] at h1) hf
    (contDiff_const (c := ε)) (fun q hq => ⟨hq.1, uIcc_subset_Icc (hfI q.1) hε' hq.2⟩) hKp
    (isClosed_Icc (a := 7 / 8) (b := 25 / 8))
    (Icc_subset_Ioo (by norm_num) (by norm_num)) hfε (by
      rintro g (rfl | rfl) t ht
      · refine hb' g t (hfI' t) ?_
        by_cases h1 : t ∈ Ioo (15 / 16 : ℝ) (49 / 16)
        · refine Or.inl ?_
          filter_upwards [isOpen_Ioo.mem_nhds h1] with t' ht'
          rw [hf1' t' (Ioo_subset_Icc_self ht'), hf1' t (Ioo_subset_Icc_self h1)]
        · obtain ⟨τ, hτ, e⟩ : ∃ τ : ℝ, |τ| ≤ 15 / 16 ∧
              a (t, 0) = (c + (2 * 0 - 3) * r, 0, d + 2 * h * τ) := by
            rcases le_or_gt t (15 / 16) with h2 | h2
            · exact ⟨t, abs_le.2 ⟨by linarith [ht.1], h2⟩,
                hab t ⟨by linarith [ht.1], by linarith⟩ 0 h01.1⟩
            · have h3 : 49 / 16 ≤ t := not_lt.1 fun h3 => h1 ⟨h2, h3⟩
              refine ⟨t - 4, abs_le.2 ⟨by linarith, by linarith [ht.2]⟩, ?_⟩
              rw [← hab (t - 4) ⟨by linarith, by linarith [ht.2]⟩ 0 h01.1, ← ha.2.1 (t - 4),
                sub_add_cancel]
          rw [e]
          refine Or.inr ⟨?_, by simpa using hs.le, ?_⟩
          · rw [add_sub_cancel_left, abs_of_nonpos (by linarith)]
            linarith
          · rw [add_sub_cancel_left, abs_mul, abs_of_pos (by linarith)]
            nlinarith
      · exact hb' (fun _ => ε) t (hI hε') (Or.inl (Eventually.of_forall fun _ => rfl)))
    fun Δ hΔ q hq => by
      have hΔ' : Δ ∈ K.disks := by rwa [hd₂, hd] at hΔ
      have hqI : q.2 ∈ Icc (0 : ℝ) 1 := hI (uIcc_subset_Icc (hfI q.1) hε' hq.2)
      have h1 : Tendsto (fun v : ℝ × ℝ × ℝ => (v.1, v.2.2, -v.2.1)) (𝓝 (q.1, 0, q.2))
          (𝓝 (q.1, q.2, 0)) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
      have h2 : Tendsto (fun v : ℝ × ℝ × ℝ => (v.1, f v.1, -(0 : ℝ))) (𝓝 (q.1, 0, q.2))
          (𝓝 (q.1, f q.1, 0)) := by
        have := hf.continuous
        exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
      by_cases hqΔ : a (q.1, 0) ∈ Δ
      · filter_upwards [h1 (hAΔ Δ hΔ' q.1 hqΔ _ hqI), h2 (hAΔ Δ hΔ' q.1 hqΔ _ (hfI' _))]
          with v h3 h4
        exact h3.trans h4.symm
      · have h3 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ᶠ v in 𝓝 (q.1, u, (0 : ℝ)), A v ∉ Δ := fun u hu => by
          refine hA.continuous.continuousAt
            ((isCompact_of_mem_disks hΔ').isClosed.isOpen_compl.mem_nhds fun h4 => hqΔ ?_)
          rw [(hAa q.1 u hu).1] at h4
          obtain ⟨i, rfl⟩ := hΔ'
          obtain ⟨w, hw, h5⟩ := h4
          exact (ha.2.2.2.2.2 i w hw q.1 u hu h5).2 0 h01.1
        filter_upwards [h1 (h3 _ hqI), h2 (h3 _ (hfI' _))] with v h4 h5
        exact iff_of_false h4 h5
  refine ⟨K₃, hK₂.trans hK₃, hd₃.trans (hd₂.trans hd), ?_⟩
  have hK0 : ∀ t, a (t, f t) ∉ K.undotted := fun t h1 => by
    obtain ⟨t', h2⟩ := ha.2.2.2.1.subset ⟨h1, _, ⟨mem_univ _, hfI' t⟩, rfl⟩
    linarith [(hfI t).1, hε.1, (ha.eq_of_apply_eq h01.1 (hfI' t) h2).1]
  rw [hu₃, image_congr fun t _ => hpa' t _ (hfI' t), image_congr fun t _ => hpa' t ε (hI hε')]
  ext q
  by_cases hq : q ∈ B
  · simp only [mem_union, Set.mem_sdiff, hq, not_true_eq_false, and_false, false_or, mem_ofPred_eq,
      true_and]
    have hqz : |q.2.2 - d| < 2 * h := by
      rw [hB] at hq
      exact hq.2.2
    constructor
    · rintro (⟨h1, h2⟩ | ⟨t, ht, rfl⟩)
      · obtain ⟨h0, h3⟩ := (h₂B q hq).1 h1
        refine ⟨h0, h3.imp_right fun h3 => h3.imp_left fun h4 => ⟨h4.1, Or.inr ?_⟩⟩
        refine h4.2.resolve_left fun h5 => h2 ?_
        obtain ⟨t, ht, e, ht'⟩ := hc' q.2.2 hqz h4.1
        exact ⟨t, ht, (ht' _ (hfI' t)).trans (Prod.ext (by rw [h5, e]) (Prod.ext h0.symm rfl))⟩
      · obtain ⟨z, hz, hz', -, hzu⟩ := hc t ht fun h1 => hab' t h1 ε (hI hε') hq
        simp only [hzu ε (hI hε')]
        exact ⟨trivial, Or.inr (Or.inl ⟨hz', Or.inl (by ring)⟩)⟩
    · rintro ⟨h0, h1⟩
      by_cases hG : q ∈ (fun t => a (t, f t)) '' Icc (1 / 2) (7 / 2)
      · obtain ⟨t, ht, rfl⟩ := hG
        obtain ⟨z, hz, hz', -, hzu⟩ := hc t ht fun h1 => hab' t h1 _ (hfI' t) hq
        suffices e : f t = ε from Or.inr ⟨t, ht, by simp only [e]⟩
        simp only [hzu _ (hfI' t)] at h1
        have h2 : ∀ {u}, c + (2 * f t - 3) * r = c + (2 * u - 3) * r → f t = u := fun h3 =>
          mul_left_cancel₀ (mul_pos two_pos hr).ne' (by linarith)
        have h3 : c + (2 * f t - 3) * r = c - 3 * r + 2 * r * ε ∨
            c + (2 * f t - 3) * r = c + r := by
          rcases h1 with h1 | h1 | h1
          · linarith [(hfI t).1, hε.1, h2 (u := 0) (by linarith)]
          · exact h1.2
          · exact (hT hz' h1).2
        rcases h3 with h3 | h3
        · exact h2 (by linarith)
        · linarith [(hfI t).2, h2 (u := 2) (by linarith)]
      · rcases h1 with h1 | ⟨h1, h2 | h2⟩ | h1
        · exact Or.inl ⟨(h₂B q hq).2 ⟨h0, Or.inl h1⟩, hG⟩
        · obtain ⟨t, ht, -, ht'⟩ := hc' q.2.2 hqz h1
          exact Or.inr ⟨t, ht, (ht' ε (hI hε')).trans (Prod.ext (by rw [h2]; ring)
            (Prod.ext h0.symm rfl))⟩
        · exact Or.inl ⟨(h₂B q hq).2 ⟨h0, Or.inr (Or.inl ⟨h1, Or.inr h2⟩)⟩, hG⟩
        · exact Or.inl ⟨(h₂B q hq).2 ⟨h0, Or.inr (Or.inr h1)⟩, hG⟩
  · simp only [mem_union, Set.mem_sdiff, hq, not_false_eq_true, and_true, mem_ofPred_eq, false_and,
      or_false]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨t, -, e⟩)
      · refine ((h₂B' q hq).1 h1).imp_right ?_
        rintro ⟨t, rfl⟩
        obtain ⟨t', ht', e⟩ := hmod t 1 h01.2 hq
        exact absurd ⟨t', ⟨by linarith [ht'.1], by linarith [ht'.2]⟩, by
          simp only [hf1 t' ht', e]⟩ h2
      · exact Or.inr ⟨t, e⟩
    · rintro (h1 | ⟨t, rfl⟩)
      · refine Or.inl ⟨(h₂B' q hq).2 (Or.inl h1), ?_⟩
        rintro ⟨t, -, rfl⟩
        exact hK0 t h1
      · obtain ⟨t', ht', e⟩ := hmod t ε (hI hε') hq
        exact Or.inr ⟨t', ⟨by linarith [ht'.1], by linarith [ht'.2]⟩, e⟩

end Kirby.CubeTangle

end
