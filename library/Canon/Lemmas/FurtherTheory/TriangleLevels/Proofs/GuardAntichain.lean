/-
Lemmas only: the antichain of triangle domains to a wave from a guard of the loops.
-/
import Canon.Lemmas.FloerApplications.Signs.Finger.WaveTriple
import Canon.Lemmas.FurtherTheory.TriangleLevels.Proofs.AntichainEnds
import Canon.Lemmas.FurtherTheory.TriangleLevels.Proofs.WaveUnits
import Canon.Lemmas.FloerTheory.HFInvariance.Finger.Proofs.LoopGuard
import Canon.Lemmas.FloerAnalysis.ISO.BandPeriodicClasses
import Canon.Lemmas.FloerAnalysis.TRI.RestrictedPoints

/-!
# Antichains of triangle domains from guards

In a triple of a family and two waves of a band family take two classes with the same corners,
index and multiplicities, comparable off a part of the bands about the tops.  Spliced with a
periodic class of the waves with their difference of jumps they differ by a class of discs of
index zero from the last corner to itself, which a guard off the bands kills.  So their domains
differ by a periodic domain of the two waves that is zero outside the bands, hence opposite in the
two thin regions of each band, and zero as both signs are seen (Ozsváth and Szabó, the proofs of
Proposition 9.8 and Theorem 9.5).

## Main results

* `FurtherTheory.TriangleLevels.hasTriangleAntichain_topZone_of_loopGuard`: the antichain.
-/

open Set Filter Function Topology HeegaardFloer Manifold3 FloerAnalysis
open FloerAnalysis.Isotopy (IsBandFamily bandCurve wave waveArg waveNorm wave_sub_eq_sin
  waveNorm_pos contDiff_wave periodic_wave abs_wave_le topAngle)
open scoped Manifold Real

noncomputable section

namespace FurtherTheory.TriangleLevels

open FloerTheory
section Bands

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {K : Set S} {G : Fin d → ℝ × ℝ → S} {v v' : ℝ × ℝ}

/-- The ends of a band are outside all the open bands. -/
private theorem ne_end (hG : IsBandFamily K G) {i j : Fin d} {t z : ℝ} (hz : |z| = 1)
    {q : ℝ × ℝ} (hq : |q.2| < 1) : G j q ≠ G i (t, z) := by
  intro he
  set r := (1 + |q.2|) / 2 with hr
  have hopen := hG.isBandSystem.isOpen_image j {p | |p.2| < r}
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
    fun p hp => ⟨mem_univ _, abs_lt.1 (lt_trans hp (by rw [hr]; linarith))⟩
  have hn : ∀ᶠ s in 𝓝 (1 : ℝ), G i (t, s * z) ∈ G j '' {p | |p.2| < r} := by
    refine ContinuousAt.eventually_mem (f := fun s : ℝ => G i (t, s * z))
      ((hG.isBandSystem.continuous i).comp (by fun_prop)).continuousAt (hopen.mem_nhds ?_)
    rw [one_mul, ← he]
    exact ⟨q, show |q.2| < r by rw [hr]; linarith, rfl⟩
  obtain ⟨s, ⟨⟨p, hp, hpe⟩, hs⟩, hs1⟩ := (((hn.filter_mono nhdsWithin_le_nhds).and
    (mem_nhdsWithin_of_mem_nhds (eventually_gt_nhds (show r < 1 by rw [hr]; linarith)))).and
      (self_mem_nhdsWithin (a := (1 : ℝ)) (s := Iio 1))).exists
  have hp' : |p.2| < r := hp
  have hr0 : 0 ≤ r := by positivity
  have hsz : |s * z| = s := by rw [abs_mul, hz, mul_one, abs_of_nonneg (hr0.trans hs.le)]
  obtain ⟨-, h2, -⟩ := hG.isBandSystem.eq_of_apply_eq j i p (t, s * z)
    ⟨mem_univ _, abs_lt.1 (hp'.trans (by rw [hr]; exact hs.le.trans_lt hs1))⟩
    ⟨mem_univ _, abs_lt.1 (by rw [hsz]; exact hs1)⟩ hpe
  rw [h2, hsz] at hp'
  exact (hs.trans hp').false

/-- A point of a band is on a small wave only at its height. -/
private theorem notMem_bandCurve (hG : IsBandFamily K G) (hv : |v.1| + |v.2| < 1) {i : Fin d}
    {t z : ℝ} (hz : |z| ≤ 1) (hne : z ≠ wave v t) : G i (t, z) ∉ circleSet (bandCurve G v) := by
  intro hm
  obtain ⟨j, hj⟩ := mem_iUnion.1 hm
  rw [hG.range_bandCurve] at hj
  obtain ⟨s, hs⟩ := hj
  have hw : |wave v s| < 1 := (abs_wave_le _ s).trans_lt hv
  rcases hz.eq_or_lt with h | h
  · exact ne_end hG h (q := (s, wave v s)) hw hs
  obtain ⟨-, e, k, hk⟩ := hG.isBandSystem.eq_of_apply_eq j i (s, wave v s) (t, z)
    ⟨mem_univ _, abs_lt.1 hw⟩ ⟨mem_univ _, abs_lt.1 h⟩ hs
  simp only at e hk
  rw [show s = t + k * (2 * π) by linarith, (periodic_wave v).int_mul k t] at e
  exact hne e.symm

/-- A function locally constant off two waves and zero outside the bands is zero beyond both. -/
private theorem eq_zero_beyond (hG : IsBandFamily K G) (hv : |v.1| + |v.2| < 1)
    (hv' : |v'.1| + |v'.2| < 1) {e : S → ℤ}
    (he : ContinuousOn e (circleSet (bandCurve G v) ∪ circleSet (bandCurve G v'))ᶜ)
    (hout : ∀ p, (∀ i q, |(q : ℝ × ℝ).2| < 1 → G i q ≠ p) → e p = 0) {i : Fin d} {t z : ℝ}
    (hz : |z| < 1)
    (h : (wave v t < z ∧ wave v' t < z) ∨ (z < wave v t ∧ z < wave v' t)) :
    e (G i (t, z)) = 0 := by
  have key : ∀ y, |y| = 1 → (∀ r ∈ uIcc z y, |r| ≤ 1 ∧ r ≠ wave v t ∧ r ≠ wave v' t) →
      e (G i (t, z)) = 0 := fun y hy hr => by
    rw [eq_of_continuousOn_of_isPreconnected he
      (isPreconnected_uIcc.image (fun r => G i (t, r))
        ((hG.isBandSystem.continuous i).comp (by fun_prop)).continuousOn)
      (by
        rintro _ ⟨r, hr', rfl⟩
        obtain ⟨h1, h2, h3⟩ := hr r hr'
        exact fun hm => hm.elim (notMem_bandCurve hG hv h1 h2) (notMem_bandCurve hG hv' h1 h3))
      (mem_image_of_mem _ left_mem_uIcc) (mem_image_of_mem _ right_mem_uIcc)]
    exact hout _ fun j q hq => ne_end hG hy hq
  obtain ⟨hz₁, hz₂⟩ := abs_lt.1 hz
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · refine key 1 abs_one fun r hr => ?_
    rw [uIcc_of_le hz₂.le] at hr
    exact ⟨abs_le.2 ⟨hz₁.le.trans hr.1, hr.2⟩, (h₁.trans_le hr.1).ne', (h₂.trans_le hr.1).ne'⟩
  · refine key (-1) (by simp) fun r hr => ?_
    rw [uIcc_of_ge hz₁.le] at hr
    exact ⟨abs_le.2 ⟨hr.1, by linarith [hr.2]⟩, (hr.2.trans_lt h₁).ne, (hr.2.trans_lt h₂).ne⟩

/-- Between two waves on an interval where the first is the lower a function takes one value. -/
private theorem eq_of_between (hG : IsBandFamily K G) (hv : |v.1| + |v.2| < 1)
    (hv' : |v'.1| + |v'.2| < 1) {e : S → ℤ}
    (he : ContinuousOn e (circleSet (bandCurve G v) ∪ circleSet (bandCurve G v'))ᶜ) {i : Fin d}
    {I : Set ℝ} (hI : IsPreconnected I) (hlt : ∀ t ∈ I, wave v t < wave v' t) {t s z y : ℝ}
    (ht : t ∈ I) (hz : z ∈ Ioo (wave v t) (wave v' t)) (hs : s ∈ I)
    (hy : y ∈ Ioo (wave v s) (wave v' s)) : e (G i (t, z)) = e (G i (s, y)) := by
  set Φ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, (1 - q.2) * wave v q.1 + q.2 * wave v' q.1)
  have hΦ : Continuous Φ := continuous_fst.prodMk (((continuous_const.sub continuous_snd).mul
    ((contDiff_wave v).continuous.comp continuous_fst)).add
      (continuous_snd.mul ((contDiff_wave v').continuous.comp continuous_fst)))
  have hmem : ∀ u ∈ I, ∀ r ∈ Ioo (wave v u) (wave v' u), (u, r) ∈ Φ '' (I ×ˢ Ioo 0 1) := by
    intro u hu r hr
    have hd : 0 < wave v' u - wave v u := sub_pos.2 (hlt u hu)
    refine ⟨(u, (r - wave v u) / (wave v' u - wave v u)), ⟨hu, div_pos (sub_pos.2 hr.1) hd,
      (div_lt_one hd).2 (by linarith [hr.2])⟩, Prod.ext rfl ?_⟩
    simp only [Φ]
    field_simp
    ring
  refine eq_of_continuousOn_of_isPreconnected he
    (((hI.prod isPreconnected_Ioo).image Φ hΦ.continuousOn).image (G i)
      (hG.isBandSystem.continuous i).continuousOn)
    ?_ (mem_image_of_mem _ (hmem t ht z hz)) (mem_image_of_mem _ (hmem s hs y hy))
  rintro _ ⟨_, ⟨⟨u, r⟩, ⟨hu, hr₀, hr₁⟩, rfl⟩, rfl⟩
  have hd : 0 < wave v' u - wave v u := sub_pos.2 (hlt u hu)
  have h₁ : wave v u < (1 - r) * wave v u + r * wave v' u := by nlinarith [mul_pos hr₀ hd]
  have h₂ : (1 - r) * wave v u + r * wave v' u < wave v' u := by
    nlinarith [mul_pos (sub_pos.2 hr₁) hd]
  have hb : |(1 - r) * wave v u + r * wave v' u| ≤ 1 := abs_le.2
    ⟨(abs_lt.1 ((abs_wave_le v u).trans_lt hv)).1.le.trans h₁.le,
      h₂.le.trans (abs_lt.1 ((abs_wave_le v' u).trans_lt hv')).2.le⟩
  exact fun hm => hm.elim (notMem_bandCurve hG hv hb h₁.ne')
    (notMem_bandCurve hG hv' hb h₂.ne)

/-- The positive angles of the difference of two waves are one half turn and its translates. -/
private theorem exists_angle_mem (hne : v ≠ v') {t : ℝ} (h : wave v t < wave v' t) :
    ∃ k : ℤ, t + k * (2 * π) ∈ Ioo (waveArg v v') (waveArg v v' + π) := by
  obtain ⟨u, ⟨hu₁, hu₂⟩, k, hk⟩ : ∃ u ∈ Ico (waveArg v v') (waveArg v v' + 2 * π),
      ∃ k : ℤ, u = t + k * (2 * π) := by
    refine ⟨toIcoMod Real.two_pi_pos (waveArg v v') t, toIcoMod_mem_Ico _ _ _,
      -toIcoDiv Real.two_pi_pos (waveArg v v') t, ?_⟩
    rw [toIcoMod]
    simp [sub_eq_add_neg]
  have hd : 0 < wave v' u - wave v u := by
    rw [hk, (periodic_wave v').int_mul k t, (periodic_wave v).int_mul k t]
    exact sub_pos.2 h
  rw [wave_sub_eq_sin] at hd
  have hsin := (mul_pos_iff_of_pos_left (waveNorm_pos hne)).1 hd
  refine ⟨k, hk ▸ ⟨hu₁.lt_of_ne fun e => ?_, lt_of_not_ge fun hge => ?_⟩⟩
  · rw [← e, sub_self, Real.sin_zero] at hsin
    exact hsin.false
  · have := Real.sin_nonneg_of_nonneg_of_le_pi (x := u - waveArg v v' - π)
      (sub_nonneg.2 (le_sub_iff_add_le'.2 hge))
      (by linarith)
    rw [Real.sin_sub_pi] at this
    exact this.not_gt (neg_lt_zero.2 hsin)

/-- **Opposite values between two waves.**  A function split along two waves of a band family
that vanishes outside the bands takes opposite values in the two thin regions of each band. -/
private theorem add_eq_zero_of_isSplit (hG : IsBandFamily K G) (hv : |v.1| + |v.2| < 1)
    (hv' : |v'.1| + |v'.2| < 1) (hne : v ≠ v') {e : S → ℤ}
    (he : IsSplit (circleSet (bandCurve G v)) (circleSet (bandCurve G v')) e)
    (hout : ∀ p, (∀ i q, |(q : ℝ × ℝ).2| < 1 → G i q ≠ p) → e p = 0) {i : Fin d}
    {t z s y : ℝ} (hz : z ∈ Ioo (wave v t) (wave v' t)) (hy : y ∈ Ioo (wave v' s) (wave v s)) :
    e (G i (t, z)) + e (G i (s, y)) = 0 := by
  have hc := he.continuousOn
  have hc' : ContinuousOn e (circleSet (bandCurve G v') ∪ circleSet (bandCurve G v))ᶜ := by
    rwa [union_comm]
  set α := waveArg v v' with hα
  have hα' : wave v' α = wave v α := sub_eq_zero.1 (by rw [wave_sub_eq_sin]; simp [hα])
  have hw : ∀ {u : ℝ × ℝ}, |u.1| + |u.2| < 1 → ∀ r, wave u r ∈ Ioo (-1 : ℝ) 1 := fun h r =>
    abs_lt.1 ((abs_wave_le _ r).trans_lt h)
  have hgraph : ∀ u : ℝ × ℝ, bandGraph G (fun _ => wave u) = circleSet (bandCurve G u) := fun u =>
    iUnion_congr fun k => (hG.range_bandCurve u k).symm
  -- the two summands at a crossing in the band
  obtain ⟨U, hU, hpU, f, g, hf, hg, hfg⟩ := he (G i (α, wave v α))
  obtain ⟨a, c, O, hO, hmem, hOs, hOU, hfO⟩ := hG.isBandSystem.exists_box
    (f := fun _ (_ : Unit) => wave v) (j := ()) (g := f) (i := i) (fun _ => periodic_wave v)
    (fun _ => hw hv) (contDiff_wave v).continuous (by rwa [hgraph]) α hU hpU
  obtain ⟨a', c', O', hO', hmem', -, -, hgO⟩ := hG.isBandSystem.exists_box
    (f := fun _ (_ : Unit) => wave v') (j := ()) (g := g) (i := i) (fun _ => periodic_wave v')
    (fun _ => hw hv') (contDiff_wave v').continuous (by rwa [hgraph]) α hU
    (by show G i (α, wave v' α) ∈ U; rwa [hα'])
  have hval : ∀ q ∈ O ∩ O', q.2 ≠ wave v q.1 → q.2 ≠ wave v' q.1 → e (G i q) =
      a + c * (if q.2 < wave v q.1 then 1 else 0) +
        (a' + c' * (if q.2 < wave v' q.1 then 1 else 0)) := fun q hq h₁ h₂ => by
    have hb : |q.2| ≤ 1 := (abs_lt.2 (hOs hq.1).2).le
    rw [hfg _ ⟨hOU q hq.1, fun hm => hm.elim (notMem_bandCurve hG hv hb h₁)
      (notMem_bandCurve hG hv' hb h₂)⟩, hfO q hq.1 h₁, hgO q hq.2 h₂]
  -- four points next to the crossing
  set μ : ℝ → ℝ := fun r => (wave v r + wave v' r) / 2
  have hmem'' : O ∩ O' ∈ 𝓝 (α, wave v α) := (hO.inter hO').mem_nhds ⟨hmem, by rwa [← hα']⟩
  have hnear : ∀ φ : ℝ → ℝ × ℝ, Continuous φ → φ 0 = (α, wave v α) →
      ∀ᶠ η in 𝓝[>] (0 : ℝ), φ η ∈ O ∩ O' := fun φ hφ h0 =>
    Eventually.filter_mono nhdsWithin_le_nhds
      (hφ.continuousAt.eventually_mem (show O ∩ O' ∈ 𝓝 (φ 0) by rwa [h0]))
  have hμ : Continuous μ :=
    ((contDiff_wave v).continuous.add (contDiff_wave v').continuous).div_const 2
  have hμ0 : μ α = wave v α := by simp [μ, hα']
  obtain ⟨η, ⟨⟨⟨hup, hdown⟩, hright⟩, hleft⟩, hηπ, hη⟩ :=
    ((((hnear (fun η => (α, wave v α + η)) (by fun_prop) (by simp)).and
      (hnear (fun η => (α, wave v α - η)) (by fun_prop) (by simp))).and
      (hnear (fun η => (α + η, μ (α + η))) (by fun_prop) (by simp [hμ0]))).and
      (hnear (fun η => (α - η, μ (α - η))) (by fun_prop) (by simp [hμ0]))).and
      (((eventually_lt_nhds Real.pi_pos).filter_mono nhdsWithin_le_nhds).and
        self_mem_nhdsWithin) |>.exists
  have hη' : (0 : ℝ) < η := hη
  have hsin : 0 < waveNorm v v' * Real.sin η :=
    mul_pos (waveNorm_pos hne) (Real.sin_pos_of_pos_of_lt_pi hη' hηπ)
  have hR : wave v (α + η) < wave v' (α + η) := sub_pos.1 <| by
    rwa [wave_sub_eq_sin, hα, add_sub_cancel_left]
  have hL : wave v' (α - η) < wave v (α - η) := sub_neg.1 <| by
    rw [wave_sub_eq_sin, hα, show waveArg v v' - η - waveArg v v' = -η by ring, Real.sin_neg]
    linarith
  have hRμ : μ (α + η) ∈ Ioo (wave v (α + η)) (wave v' (α + η)) :=
    ⟨by simp only [μ]; linarith, by simp only [μ]; linarith⟩
  have hLμ : μ (α - η) ∈ Ioo (wave v' (α - η)) (wave v (α - η)) :=
    ⟨by simp only [μ]; linarith, by simp only [μ]; linarith⟩
  have e₁ := hval _ hup (by simp only; linarith) (by simp only [hα']; linarith)
  have e₂ := hval _ hdown (by simp only; linarith) (by simp only [hα']; linarith)
  have e₃ := hval _ hright hRμ.1.ne' hRμ.2.ne
  have e₄ := hval _ hleft hLμ.2.ne hLμ.1.ne'
  rw [eq_zero_beyond hG hv hv' hc hout (abs_lt.2 (hOs hup.1).2)
    (Or.inl ⟨by linarith, by rw [hα']; linarith⟩),
    if_neg (by simp only; linarith), if_neg (by simp only [hα']; linarith)] at e₁
  rw [eq_zero_beyond hG hv hv' hc hout (abs_lt.2 (hOs hdown.1).2)
    (Or.inr ⟨by linarith, by rw [hα']; linarith⟩),
    if_pos (by simp only; linarith), if_pos (by simp only [hα']; linarith)] at e₂
  rw [if_neg (not_lt.2 hRμ.1.le), if_pos hRμ.2] at e₃
  rw [if_pos hLμ.2, if_neg (not_lt.2 hLμ.1.le)] at e₄
  -- the values are carried to the given points
  have hshift : ∀ (k : ℤ) r y', G i (r + k * (2 * π), y') = G i (r, y') := fun k r y' =>
    (hG.isBandSystem.periodic i y').int_mul k r
  have hwshift : ∀ (u : ℝ × ℝ) (k : ℤ) r, wave u (r + k * (2 * π)) = wave u r := fun u k r =>
    (periodic_wave u).int_mul k r
  obtain ⟨k, hk⟩ := exists_angle_mem hne (hz.1.trans hz.2)
  have ht : e (G i (t, z)) = e (G i (α + η, μ (α + η))) := by
    rw [← hshift k t z]
    refine eq_of_between hG hv hv' hc isPreconnected_Ioo (fun r hr => sub_pos.1 ?_) hk
      (by rwa [hwshift, hwshift]) ⟨by linarith, by linarith⟩ hRμ
    rw [wave_sub_eq_sin]
    exact mul_pos (waveNorm_pos hne)
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [hr.1]) (by linarith [hr.2]))
  have hneg : wave v (s + π) < wave v' (s + π) := sub_pos.1 <| by
    have h := sub_neg.2 (hy.1.trans hy.2)
    rw [wave_sub_eq_sin] at h ⊢
    rw [show s + π - waveArg v v' = s - waveArg v v' + π by ring, Real.sin_add_pi]
    linarith
  obtain ⟨k', hk'⟩ := exists_angle_mem hne hneg
  have hs : e (G i (s, y)) = e (G i (α - η, μ (α - η))) := by
    rw [← hshift k' s y]
    refine eq_of_between hG hv' hv hc' (I := Ioo (α - π) α) isPreconnected_Ioo
      (fun r hr => sub_neg.1 ?_) ⟨by linarith [hk'.1], by linarith [hk'.2]⟩
      (by rwa [hwshift, hwshift]) ⟨by linarith, by linarith⟩ hLμ
    rw [wave_sub_eq_sin]
    exact mul_neg_of_pos_of_neg (waveNorm_pos hne)
      (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hr.2]) (by linarith [hr.1]))
  rw [ht, hs, e₃, e₄]
  linarith

/-- A function split along two waves that is zero outside the bands and nowhere positive at one
point of each thin region vanishes off the waves. -/
private theorem eq_zero_of_isSplit (hG : IsBandFamily K G) (hv : |v.1| + |v.2| < 1)
    (hv' : |v'.1| + |v'.2| < 1) (hne : v ≠ v') {e : S → ℤ}
    (he : IsSplit (circleSet (bandCurve G v)) (circleSet (bandCurve G v')) e)
    (hout : ∀ p, (∀ i q, |(q : ℝ × ℝ).2| < 1 → G i q ≠ p) → e p = 0)
    (htest : ∀ i, (∃ t, ∃ z ∈ Ioo (wave v t) (wave v' t), e (G i (t, z)) ≤ 0) ∧
      ∃ t, ∃ z ∈ Ioo (wave v' t) (wave v t), e (G i (t, z)) ≤ 0)
    {p : S} (hp : p ∉ circleSet (bandCurve G v)) (hp' : p ∉ circleSet (bandCurve G v')) :
    e p = 0 := by
  by_cases hb : ∃ i, ∃ q : ℝ × ℝ, |q.2| < 1 ∧ G i q = p
  swap
  · exact hout p fun i q hq he' => hb ⟨i, q, hq, he'⟩
  obtain ⟨i, ⟨t, z⟩, hz, rfl⟩ := hb
  have hoff : ∀ {u : ℝ × ℝ}, G i (t, z) ∉ circleSet (bandCurve G u) → z ≠ wave u t := by
    intro u hu heq
    refine hu (mem_iUnion.2 ⟨i, ?_⟩)
    rw [hG.range_bandCurve, heq]
    exact ⟨t, rfl⟩
  obtain ⟨⟨t₁, z₁, hz₁, h₁⟩, t₂, z₂, hz₂, h₂⟩ := htest i
  have h₁₂ := add_eq_zero_of_isSplit hG hv hv' hne he hout (i := i) hz₁ hz₂
  rcases lt_or_gt_of_ne (hoff hp) with h | h <;> rcases lt_or_gt_of_ne (hoff hp') with h' | h'
  · exact eq_zero_beyond hG hv hv' he.continuousOn hout hz (Or.inr ⟨h, h'⟩)
  · have := add_eq_zero_of_isSplit hG hv hv' hne he hout (i := i) hz₁ (y := z) (s := t) ⟨h', h⟩
    linarith
  · have := add_eq_zero_of_isSplit hG hv hv' hne he hout (i := i) (z := z) (t := t) ⟨h, h'⟩ hz₂
    linarith
  · exact eq_zero_beyond hG hv hv' he.continuousOn hout hz (Or.inl ⟨h, h'⟩)

end Bands

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  (hall : ∀ a, a = i ∨ a = j ∨ a = l) {K₀ : Set D.Surface}
  {G : Fin D.d → ℝ × ℝ → D.Surface} {v v' : ℝ × ℝ}

include hij hjl hall in
/-- **The antichain from a guard.**  Where the last two families of a triple are waves in bands
off the basepoints and off a guard of the loops at `y`, two triangle classes into `y` with one
index and one multiplicity that are comparable away from the tops have one domain. -/
theorem hasTriangleAntichain_topZone_of_loopGuard (hG : IsBandFamily K₀ G)
    (hv : |v.1| + |v.2| < 1) (hv' : |v'.1| + |v'.2| < 1) (hne : v ≠ v')
    (hj : D.curve j = bandCurve G v) (hl : D.curve l = bandCurve G v')
    (hw : range D.w ⊆ K₀) {ε : ℝ} (hε : 0 < ε) {W Q : Set D.Surface}
    {Gac : Set (D.pair i l hil).Generator} (hguard : HasLoopGuard (D.pair i l hil) W Q Gac)
    (hW : W ⊆ range D.w) (hQK : Q ⊆ K₀) (hQ : ∀ p ∈ Q, p ∉ circleSet (D.curve i))
    (x : D.Generator i j) (θ : D.Generator j l) {y : D.Generator i l} (hy : y ∈ Gac) :
    HasTriangleAntichain (topZone G ε v v') x θ y := by
  intro ψ ψ' μ hμ hμ' hw' hle p hp n hn
  have ha := D.isCurveFamily_curve i
  have hb := D.isCurveFamily_curve j
  have hc := D.isCurveFamily_curve l
  have hab := D.transverse i j hij
  have hbc := D.transverse j l hjl
  have hac := D.transverse i l hil
  obtain ⟨f, hf⟩ := HS.exists_isTriangleMultiplicities ψ
  obtain ⟨f', hf'⟩ := HS.exists_isTriangleMultiplicities ψ'
  choose t hta htc using fun k => HS.exists_angle_notMem_two ha hb hc
    (Isotopy.crosses_swap hab) hbc k
  choose j₁ hj₁ using fun k => HS.exists_hasJump_second ha hb hc hf (hta k) (htc k)
  choose j₂ hj₂ using fun k => HS.exists_hasJump_second ha hb hc hf' (hta k) (htc k)
  have hloop : ∀ (b c : Fin D.d → Circle → D.Surface), b = bandCurve G v → c = bandCurve G v' →
      ∀ P, P ∈ torus (range ∘ b) → P ∈ torus (range ∘ c) → ∀ m : Fin D.d → ℤ,
      ∃ (π₀ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) P P) (e : D.Surface → ℤ),
        IsDomain (range ∘ b) (range ∘ c) π₀ e ∧ IsMaslovIndex (range ∘ b) (range ∘ c) π₀ 0 ∧
        (∀ q, (∀ k u, |(u : ℝ × ℝ).2| < 1 → G k u ≠ q) → e q = 0) ∧
        ∀ k r, (∀ k', b k (Circle.exp r) ∉ range (c k')) → HasJump e (b k) r (m k) := by
    rintro _ _ rfl rfl P hP hP' m
    obtain ⟨π₀, e, he, hμe, hout, hje, -⟩ := hG.exists_periodicClass hv hv' hne hP hP' m
    exact ⟨π₀, e, he, hμe, hout, hje⟩
  obtain ⟨c, e, he, hμe, hout, hje⟩ := hloop _ _ hj hl θ.1 θ.2.1 θ.2.2 fun k => j₁ k - j₂ k
  have hsum : HS.IsTriangleMultiplicities (D.curve i) (D.curve j) (D.curve l)
      (spliceSecond c ψ') (e + f') := fun q h₁ h₂ h₃ =>
    isTriangleMultiplicity_spliceSecond (a := range ∘ D.curve i) (b := range ∘ D.curve j)
      (c := range ∘ D.curve l) h₁ h₂ h₃ ((he q (mem_offCurves_of_notMem h₂ h₃) _).2 rfl)
      (hf' q h₁ h₂ h₃)
  obtain ⟨φ, hφ, hmult⟩ := HS.exists_class_difference_second ha hb hc hab hbc hac
    x.2.1 x.2.2 θ.2.1 θ.2.2 y.2.1 y.2.2 y.2.1 y.2.2 hμ
    (Polygon.isTriangleIndex_spliceSecond ha hb hc hab hbc hac hμe hμ') hf hsum fun k =>
      ⟨t k, j₁ k, hta k, htc k, by
        have h := (hje k (t k) (htc k)).add (hj₂ k)
        rwa [sub_add_cancel] at h, hj₁ k⟩
  obtain ⟨g, hg⟩ := exists_isDomain φ
  have hcirc : ∀ {q}, q ∉ ⋃ a, familySet D.curve a → ∀ a k, q ∉ range (D.curve a k) :=
    fun hq a k hk => hq (mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨k, hk⟩⟩)
  have hgval : ∀ q ∉ ⋃ a, familySet D.curve a, g q = e q + f' q - f q := fun q hq =>
    ((hg q (mem_offCurves_of_notMem (hcirc hq i) (hcirc hq l)) _).1
      (hmult q (hcirc hq i) (hcirc hq j) (hcirc hq l))).symm
  have hval : ∀ q ∉ ⋃ a, familySet D.curve a, ∀ {k}, IsTriangleMultiplicity q ψ' k → k = f' q :=
    fun q hq k hk => (existsUnique_isTriangleMultiplicity (hcirc hq i) (hcirc hq j) (hcirc hq l)
      ψ').unique hk (hf' q (hcirc hq i) (hcirc hq j) (hcirc hq l))
  have hband : ∀ q ∈ K₀, e q = 0 ∧ ∀ k, q ∉ range (D.curve j k) ∧ q ∉ range (D.curve l k) := by
    intro q hq
    refine ⟨hout q fun k u hu h => hG.notMem k u hu (h ▸ hq), fun k => ?_⟩
    rw [hj, hl, hG.range_bandCurve, hG.range_bandCurve]
    constructor <;> rintro ⟨r, rfl⟩
    exacts [hG.notMem k _ ((abs_wave_le v r).trans_lt hv) hq,
      hG.notMem k _ ((abs_wave_le v' r).trans_lt hv') hq]
  have hQoff : ∀ q ∈ Q, q ∉ ⋃ a, familySet D.curve a := fun q hq hm => by
    obtain ⟨a, ha'⟩ := mem_iUnion.1 hm
    rcases hall a with rfl | rfl | rfl
    · exact hQ q hq ha'
    · obtain ⟨k, hk⟩ := mem_iUnion.1 ha'
      exact ((hband q (hQK hq)).2 k).1 hk
    · obtain ⟨k, hk⟩ := mem_iUnion.1 ha'
      exact ((hband q (hQK hq)).2 k).2 hk
  have hzone : ∀ q ∈ K₀, q ∉ topZone G ε v v' := fun q hq hm => by
    obtain ⟨k, u, ⟨hu, -⟩, rfl⟩ := mem_iUnion.1 hm
    exact hG.notMem k u hu hq
  have hg0 : ∀ q ∈ offCurves (range ∘ D.curve i) (range ∘ D.curve l), g q = 0 := by
    refine hguard y hy φ g (by simpa using hφ) hg (fun q hq => ?_) fun q hq => ?_
    · obtain ⟨m, rfl⟩ := hW hq
      have hm := D.w_notMem_familySet m
      rw [hgval _ hm, (hband _ (hw (mem_range_self m))).1,
        ← hval _ hm (hw' m _ (hf _ (hcirc hm i) (hcirc hm j) (hcirc hm l)))]
      ring
    · have hm := hQoff q hq
      rw [hgval _ hm, (hband q (hQK hq)).1]
      linarith [hle q hm (hzone q (hQK hq)) _ _ (hf _ (hcirc hm i) (hcirc hm j) (hcirc hm l))
        (hf' _ (hcirc hm i) (hcirc hm j) (hcirc hm l))]
  have hdiff : ∀ q ∉ ⋃ a, familySet D.curve a, f' q - f q = -e q := fun q hq => by
    have := (hg0 q (mem_offCurves_of_notMem (hcirc hq i) (hcirc hq l))).symm.trans (hgval q hq)
    linarith
  -- the periodic domain of the waves is nowhere positive away from the tops, so it vanishes
  have hsplit : IsSplit (circleSet (bandCurve G v)) (circleSet (bandCurve G v')) e := by
    have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
    rw [← hj, ← hl]
    exact isSplit_of_isPeriodicDomain (isClosed_familySet D.isCurveFamily_curve j)
      (isClosed_familySet D.isCurveFamily_curve l)
      (fun q hq => (D.pair j l hjl).exists_isCrossingChart hq)
      (he.isPeriodicDomain hb.isClosed_range hc.isClosed_range (B := ∅) (by simp))
  have htest : ∀ k (r z : ℝ), (wave v r < z ∧ z < wave v' r ∨ wave v' r < z ∧ z < wave v r) →
      G k (r, z) ∉ circleSet (D.curve i) ∪ topZone G ε v v' → e (G k (r, z)) ≤ 0 := by
    intro k r z hbt hout'
    have h₁ := abs_lt.1 ((abs_wave_le v r).trans_lt hv)
    have h₂ := abs_lt.1 ((abs_wave_le v' r).trans_lt hv')
    have hz : |z| ≤ 1 := abs_le.2 ⟨by rcases hbt with h | h <;> linarith,
      by rcases hbt with h | h <;> linarith⟩
    have hq : G k (r, z) ∉ ⋃ a, familySet D.curve a := fun hm => by
      obtain ⟨a, ha'⟩ := mem_iUnion.1 hm
      rcases hall a with rfl | rfl | rfl
      · exact hout' (Or.inl ha')
      · rw [familySet, hj] at ha'
        refine notMem_bandCurve hG hv hz ?_ ha'
        rcases hbt with h | h <;> [exact h.1.ne'; exact h.2.ne]
      · rw [familySet, hl] at ha'
        refine notMem_bandCurve hG hv' hz ?_ ha'
        rcases hbt with h | h <;> [exact h.2.ne; exact h.1.ne']
    have := hle _ hq (fun h => hout' (Or.inr h)) _ _ (hf _ (hcirc hq i) (hcirc hq j) (hcirc hq l))
      (hf' _ (hcirc hq i) (hcirc hq j) (hcirc hq l))
    linarith [hdiff _ hq]
  have he0 : e p = 0 := by
    refine eq_zero_of_isSplit hG hv hv' hne hsplit hout (fun k => ?_)
      (hj ▸ fun h => hp (mem_iUnion.2 ⟨j, h⟩)) (hl ▸ fun h => hp (mem_iUnion.2 ⟨l, h⟩))
    obtain ⟨⟨r, z, h₁, h₂, hm⟩, r', z', h₁', h₂', hm'⟩ :=
      FarFloer.Signs.exists_between_waves_of_margin hG hv hv' hne ha (E := topZone G ε v v') hε
        Subset.rfl k
    exact ⟨⟨r, z, ⟨h₁, h₂⟩, htest k r z (Or.inl ⟨h₁, h₂⟩) hm⟩,
      r', z', ⟨h₁', h₂'⟩, htest k r' z' (Or.inr ⟨h₁', h₂'⟩) hm'⟩
  have hfn : n = f p := (existsUnique_isTriangleMultiplicity (hcirc hp i) (hcirc hp j) (hcirc hp l)
    ψ).unique hn (hf p (hcirc hp i) (hcirc hp j) (hcirc hp l))
  have hff : f' p = f p := by linarith [hdiff p hp]
  rw [hfn, ← hff]
  exact hf' p (hcirc hp i) (hcirc hp j) (hcirc hp l)

end FurtherTheory.TriangleLevels
end
