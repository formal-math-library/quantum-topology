/-
Logarithms off a family of circles from logarithms off bands about them.
-/
import Canon.Lemmas.Sutured.CountedSpinc.Phase
import Canon.Lemmas.Topology.LogPieces

/-!
# Logarithms beside the cores of bands

A function without zeros off a family of disjoint circles that has a continuous logarithm off the
middle halves of bands about them has one off the circles: on either half of a band the
logarithm goes down from the rim to the core.

## Main results

* `FurtherNotions.SuturedTransfer.exists_log_off_cores`: the logarithm.
-/

open Set Filter Topology Function Sutured.CountedSpinc HeegaardFloer
open scoped Real

noncomputable section

namespace FurtherNotions.SuturedTransfer

/-- On one half of a strip a periodic logarithm near the rim goes down to the middle line. -/
theorem exists_log_half_strip {σ : ℝ} (hσ : σ * σ = 1) {f m : ℝ × ℝ → ℂ}
    (hf : ContinuousOn f {p | 0 < σ * p.2 ∧ σ * p.2 < 1})
    (h0 : ∀ p : ℝ × ℝ, 0 < σ * p.2 → σ * p.2 < 1 → f p ≠ 0)
    (hper : ∀ y, Periodic (fun θ => f (θ, y)) (2 * π))
    (hm : ContinuousOn m {p | 1 / 2 ≤ σ * p.2 ∧ σ * p.2 < 1})
    (hmper : ∀ y, Periodic (fun θ => m (θ, y)) (2 * π))
    (he : ∀ p : ℝ × ℝ, 1 / 2 ≤ σ * p.2 → σ * p.2 < 1 → Complex.exp (m p) = f p) :
    ∃ L : ℝ × ℝ → ℂ, ContinuousOn L {p | 0 < σ * p.2 ∧ σ * p.2 < 1} ∧
      (∀ y, 0 < σ * y → σ * y < 1 → Periodic (fun θ => L (θ, y)) (2 * π)) ∧
      (∀ p : ℝ × ℝ, 0 < σ * p.2 → σ * p.2 < 1 → Complex.exp (L p) = f p) ∧
      ∀ p : ℝ × ℝ, 1 / 2 ≤ σ * p.2 → σ * p.2 < 1 → L p = m p := by
  have hconv : ∀ I : Set ℝ, Convex ℝ I → Convex ℝ {p : ℝ × ℝ | σ * p.2 ∈ I} := fun I hI =>
    hI.is_linear_preimage (f := fun p : ℝ × ℝ => σ * p.2)
      ⟨fun p q => by simp [mul_add], fun c p => by simp; ring⟩
  set a : ℝ × ℝ := (0, σ / 2) with ha
  have haσ : σ * a.2 = 1 / 2 := by simp only [ha]; linarith
  obtain ⟨l, hl, hle⟩ := Complex.exists_continuousOn_log_of_starConvex
    ((hconv (Ioo 0 1) (convex_Ioo 0 1)).starConvex (x := a) (by simp [haσ]; norm_num))
    (by simp [haσ]; norm_num) hf fun p hp => h0 p hp.1 hp.2
  have hrim : ∀ p : ℝ × ℝ, 1 / 2 ≤ σ * p.2 → σ * p.2 < 1 → l p + (m a - l a) = m p := by
    intro p h1 h2
    have := Complex.log_sub_log_eq_of_isPreconnected (hconv (Ico (1 / 2) 1)
      (convex_Ico _ _)).isPreconnected (hl.mono fun q hq => ⟨by linarith [hq.1], hq.2⟩) hm
      (fun q hq => (hle q ⟨by linarith [hq.1], hq.2⟩).trans (he q hq.1 hq.2).symm)
      (a := a) (b := p) (by simp [haσ]; norm_num) ⟨h1, h2⟩
    linear_combination this
  refine ⟨fun p => l p + (m a - l a), hl.add_const _, fun y h1 h2 θ => ?_, fun p h1 h2 => ?_, hrim⟩
  · have := Complex.log_sub_log_eq_of_isPreconnected (hconv (Ioo 0 1)
      (convex_Ioo _ _)).isPreconnected (ℓ₁ := fun p : ℝ × ℝ => l (p.1 + 2 * π, p.2))
      (hl.comp (by fun_prop) fun q hq => hq) hl
      (fun q hq => by rw [hle (q.1 + 2 * π, q.2) hq, hle q hq]; exact hper q.2 q.1)
      (a := a) (b := (θ, y)) (by simp [haσ]; norm_num) ⟨h1, h2⟩
    have h3 := hrim (a.1 + 2 * π, a.2) haσ.ge (by simp only [haσ]; norm_num)
    have h4 : m (a.1 + 2 * π, a.2) = m a := hmper a.2 a.1
    simp only at this ⊢
    linear_combination this + h3 + h4
  · rw [Complex.exp_add, hle p ⟨h1, h2⟩, Complex.exp_sub, he a haσ.ge (by rw [haσ]; norm_num),
      hle a ⟨by rw [haσ]; norm_num, by rw [haσ]; norm_num⟩,
      div_self (h0 a (by rw [haσ]; norm_num) (by rw [haσ]; norm_num)), mul_one]

/-- **Logarithms off the cores.** -/
theorem exists_log_off_cores {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {d : ℕ} {c : Fin d → Circle → S} {G : Fin d → ℝ × ℝ → S} (hG : IsBandFamily c G) {h l : S → ℂ}
    (hh : ContinuousOn h (⋃ k, range (c k))ᶜ) (h0 : ∀ q ∉ ⋃ k, range (c k), h q ≠ 0)
    (hl : ContinuousOn l (⋃ k, G k '' {p | |p.2| < 1 / 2})ᶜ)
    (he : ∀ q ∉ ⋃ k, G k '' {p | |p.2| < 1 / 2}, Complex.exp (l q) = h q) :
    ∃ L : S → ℂ, ContinuousOn L (⋃ k, range (c k))ᶜ ∧
      (∀ q ∉ ⋃ k, range (c k), Complex.exp (L q) = h q) ∧
      ∀ q ∉ ⋃ k, G k '' {p | |p.2| < 1 / 2}, L q = l q := by
  classical
  have hcore : ∀ (k : Fin d) (p : ℝ × ℝ), |p.2| < 1 → p.2 ≠ 0 → G k p ∉ ⋃ j, range (c j) := by
    intro k p hp hp0 hq
    obtain ⟨j, z, hz⟩ := mem_iUnion.1 hq
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    rw [← hG.core] at hz
    obtain rfl := hG.eq_of_apply_eq j k _ p (by simp) hp hz
    exact hp0 ((hG.isBand j).injective _ _ (by simp) hp hz).1.symm
  have hmid : ∀ (k : Fin d) (p : ℝ × ℝ), |p.2| < 1 → 1 / 2 ≤ |p.2| →
      G k p ∉ ⋃ j, G j '' {p | |p.2| < 1 / 2} := by
    intro k p hp hp2 hq
    obtain ⟨j, r, hr, hz⟩ := mem_iUnion.1 hq
    have hr1 : |r.2| < 1 := lt_trans hr (by norm_num)
    obtain rfl := hG.eq_of_apply_eq j k _ p hr1 hp hz
    have := ((hG.isBand j).injective _ _ hr1 hp hz).1
    rw [← this] at hp2
    exact absurd hr (not_lt.2 hp2)
  have hside : ∀ {σ : ℝ}, σ * σ = 1 → ∀ {y : ℝ}, 0 < σ * y → |y| = σ * y := fun {σ} hσ {y} hy => by
    rcases mul_self_eq_one_iff.1 hσ with rfl | rfl
    · rw [one_mul] at hy ⊢
      exact abs_of_pos hy
    · rw [neg_one_mul] at hy ⊢
      exact abs_of_neg (neg_pos.1 hy)
  have hper : ∀ (k : Fin d) (u : S → ℂ) (y : ℝ), Periodic (fun θ => u (G k (θ, y))) (2 * π) :=
    fun k u y θ => congrArg u ((hG.isBand k).periodic θ y)
  have half : ∀ (k : Fin d) {σ : ℝ} (hσ : σ * σ = 1), _ := fun k σ hσ =>
    exists_log_half_strip hσ (f := fun p => h (G k p)) (m := fun p => l (G k p))
      (hh.comp (hG.isBand k).contMDiff.continuous.continuousOn fun p hp =>
        hcore k p (by rw [hside hσ hp.1]; exact hp.2) fun e => by
          have := hp.1
          simp [e] at this)
      (fun p h1 h2 => h0 _ (hcore k p (by rw [hside hσ h1]; exact h2) fun e => by simp [e] at h1))
      (hper k h)
      (hl.comp (hG.isBand k).contMDiff.continuous.continuousOn fun p hp => by
        have h1 : 0 < σ * p.2 := lt_of_lt_of_le (by norm_num) hp.1
        exact hmid k p (by rw [hside hσ h1]; exact hp.2) (by rw [hside hσ h1]; exact hp.1))
      (hper k l)
      (fun p h1 h2 => by
        have h3 : 0 < σ * p.2 := lt_of_lt_of_le (by norm_num) h1
        exact he _ (hmid k p (by rw [hside hσ h3]; exact h2) (by rw [hside hσ h3]; exact h1)))
  choose U hU hUper hUe hUl using fun k => half k (σ := 1) (by norm_num)
  choose V hV hVper hVe hVl using fun k => half k (σ := -1) (by norm_num)
  set M : Fin d → ℝ × ℝ → ℂ := fun k p => if 0 < p.2 then U k p else V k p with hM
  have hMU : ∀ (k : Fin d) (p : ℝ × ℝ), 0 < p.2 → M k p = U k p := fun k p hp => if_pos hp
  have hMV : ∀ (k : Fin d) (p : ℝ × ℝ), p.2 < 0 → M k p = V k p := fun k p hp => if_neg hp.not_gt
  have hMc : ∀ (k : Fin d) (p : ℝ × ℝ), p.2 ≠ 0 → |p.2| < 1 → ContinuousAt (M k) p := by
    intro k p hp0 hp
    rcases hp0.lt_or_gt with hlt | hgt
    · have ho : {q : ℝ × ℝ | 0 < -1 * q.2 ∧ -1 * q.2 < 1} ∈ 𝓝 p :=
        (isOpen_Ioo.preimage (f := fun q : ℝ × ℝ => -1 * q.2) (by fun_prop)).mem_nhds
          ⟨by linarith, by rw [abs_of_neg hlt] at hp; linarith⟩
      exact ((hV k).continuousAt ho).congr (eventually_of_mem ho fun q hq =>
        (hMV k q (by linarith [hq.1])).symm)
    · have ho : {q : ℝ × ℝ | 0 < 1 * q.2 ∧ 1 * q.2 < 1} ∈ 𝓝 p :=
        (isOpen_Ioo.preimage (f := fun q : ℝ × ℝ => 1 * q.2) (by fun_prop)).mem_nhds
          ⟨by linarith, by rw [abs_of_pos hgt] at hp; linarith⟩
      exact ((hU k).continuousAt ho).congr (eventually_of_mem ho fun q hq =>
        (hMU k q (by linarith [hq.1])).symm)
  have hMe : ∀ (k : Fin d) (p : ℝ × ℝ), p.2 ≠ 0 → |p.2| < 1 →
      Complex.exp (M k p) = h (G k p) ∧ (1 / 2 ≤ |p.2| → M k p = l (G k p)) ∧
        ∀ n : ℤ, M k (p.1 + n * (2 * π), p.2) = M k p := by
    intro k p hp0 hp
    rcases hp0.lt_or_gt with hlt | hgt
    · rw [abs_of_neg hlt] at hp ⊢
      rw [hMV k p hlt]
      refine ⟨hVe k p (by linarith) (by linarith),
        fun h1 => hVl k p (by linarith) (by linarith), fun n => ?_⟩
      exact (hMV k (p.1 + n * (2 * π), p.2) hlt).trans
        ((hVper k p.2 (by linarith) (by linarith)).int_mul n p.1)
    · rw [abs_of_pos hgt] at hp ⊢
      rw [hMU k p hgt]
      refine ⟨hUe k p (by linarith) (by linarith),
        fun h1 => hUl k p (by linarith) (by linarith), fun n => ?_⟩
      exact (hMU k (p.1 + n * (2 * π), p.2) hgt).trans
        ((hUper k p.2 (by linarith) (by linarith)).int_mul n p.1)
  set L : S → ℂ := fun q => if h : ∃ r : Fin d × ℝ × ℝ, |r.2.2| < 1 ∧ G r.1 r.2 = q then
    M h.choose.1 h.choose.2 else l q with hL
  have hLM : ∀ (k : Fin d) (p : ℝ × ℝ), p.2 ≠ 0 → |p.2| < 1 → L (G k p) = M k p := by
    intro k p hp0 hp
    have hq : ∃ r : Fin d × ℝ × ℝ, |r.2.2| < 1 ∧ G r.1 r.2 = G k p := ⟨(k, p), hp, rfl⟩
    simp only [hL, dif_pos hq]
    obtain ⟨hr, hz⟩ := hq.choose_spec
    generalize hq.choose = r at hr hz ⊢
    obtain ⟨j, r⟩ := r
    obtain rfl := hG.eq_of_apply_eq j k _ p hr hp hz
    obtain ⟨h2, n, hn⟩ := (hG.isBand j).injective _ _ hr hp hz
    rw [← (hMe j p hp0 hp).2.2 n]
    exact congrArg (M j) (Prod.ext (by simp only at hn ⊢; linarith) h2)
  have hLl : ∀ q ∉ ⋃ k, G k '' {p | |p.2| < 1 / 2}, L q = l q := by
    intro q hq
    by_cases hin : ∃ r : Fin d × ℝ × ℝ, |r.2.2| < 1 ∧ G r.1 r.2 = q
    · obtain ⟨⟨k, p⟩, hp, rfl⟩ := hin
      have h2 : 1 / 2 ≤ |p.2| := not_lt.1 fun h' => hq (mem_iUnion.2 ⟨k, p, h', rfl⟩)
      have hp0 : p.2 ≠ 0 := fun e => by norm_num [e] at h2
      rw [hLM k p hp0 hp, (hMe k p hp0 hp).2.1 h2]
    · exact dif_neg hin
  have hin : ∀ q ∉ ⋃ k, range (c k), ∀ (k : Fin d) (p : ℝ × ℝ), G k p = q → p.2 ≠ 0 := by
    rintro q hq k p rfl hp0
    refine hq (mem_iUnion.2 ⟨k, Circle.exp p.1, ?_⟩)
    rw [← hG.core, ← hp0]
  refine ⟨L, fun q hq => ContinuousAt.continuousWithinAt ?_, fun q hq => ?_, hLl⟩
  · by_cases hb : q ∈ ⋃ k, G k '' (univ ×ˢ Icc (-(1 / 2)) (1 / 2))
    · obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.1 hb
      have hp1 : |p.2| < 1 := lt_of_le_of_lt (abs_le.2 hp.2) (by norm_num)
      have hp0 := hin _ hq k p rfl
      rw [ContinuousAt, hLM k p hp0 hp1, ← map_nhds_band (hG.isBand k) hp1, tendsto_map'_iff]
      refine (hMc k p hp0 hp1).congr' ?_
      filter_upwards [(continuous_snd.abs.isOpen_preimage _ isOpen_Iio).mem_nhds
        (show p ∈ (fun r : ℝ × ℝ => |r.2|) ⁻¹' Iio 1 from hp1),
        (isOpen_ne.preimage continuous_snd).mem_nhds hp0] with r hr hr0
      exact (hLM k r hr0 hr).symm
    · have hn : (⋃ k, G k '' (univ ×ˢ Icc (-(1 / 2)) (1 / 2)))ᶜ ∈ 𝓝 q :=
        (isClosed_iUnion_of_finite fun k =>
          (isCompact_middle (hG.isBand k)).isClosed).isOpen_compl.mem_nhds hb
      have hsub : (⋃ k, G k '' (univ ×ˢ Icc (-(1 / 2)) (1 / 2)))ᶜ ⊆
          (⋃ k, G k '' {p | |p.2| < 1 / 2})ᶜ :=
        compl_subset_compl.2 (iUnion_mono fun k => image_mono fun p hp =>
          ⟨mem_univ _, abs_le.1 (le_of_lt hp)⟩)
      exact (hl.continuousAt (mem_of_superset hn hsub)).congr
        (eventually_of_mem hn fun u hu => (hLl u (hsub hu)).symm)
  · by_cases hb : q ∈ ⋃ k, G k '' {p | |p.2| < 1 / 2}
    · obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.1 hb
      have hp1 : |p.2| < 1 := lt_trans hp (by norm_num)
      rw [hLM k p (hin _ hq k p rfl) hp1]
      exact (hMe k p (hin _ hq k p rfl) hp1).1
    · rw [hLl q hb, he q hb]

end FurtherNotions.SuturedTransfer

end
