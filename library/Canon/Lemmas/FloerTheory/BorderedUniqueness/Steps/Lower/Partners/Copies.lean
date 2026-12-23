/-
Windows beside a closed set, and the near copies of the crossings in low graphs of bands.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinCensus
import Canon.Lemmas.FloerAnalysis.HS.SlideCrossings
import Canon.Lemmas.FloerAnalysis.HS.TranslateWindows
import Canon.Lemmas.FloerAnalysis.ISO.BandPeriodicClasses

/-!
# Near copies of crossings

The crossings of fixed curves with the cores of bands have one copy each in every family of low
graphs in the bands, on the same fixed circle and in the same windows of any window data, also of
those that do not join their far points.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.isCurveFamily_shift`: the shifted cores.
* `FloerTheory.BorderedUniqueness.Lower.exists_windowNhd`: neighbourhoods inside the windows.
* `FloerTheory.BorderedUniqueness.Lower.exists_nearCopies`: the copies.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
open FloerAnalysis.HS
open FloerAnalysis.Isotopy (bandCurve)
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {K : Set S} {G : Fin d → ℝ × ℝ → S}

/-- The cores moved to a small constant height, as a family of circles. -/
theorem isCurveFamily_shift (hG : Isotopy.IsBandFamily K G) {η : ℝ} (hη : |η| < 1) :
    IsCurveFamily (fun k => Manifold.circleDescent fun t => G k (t, η)) ∧
      ∀ k t, Manifold.circleDescent (fun t => G k (t, η)) (Circle.exp t) = G k (t, η) := by
  have hs : Isotopy.IsCircleSystem K fun k t => G k (t, η) :=
    hG.isCircleSystem le_rfl fun k => ⟨id, fun _ => η, contDiff_id, fun θ => by simp,
      fun θ => rfl, contDiff_const, fun θ => rfl, fun θ => hη, fun θ => by simp, fun θ => rfl⟩
  refine ⟨Diag.isCurveFamily_of_isSmoothEmbedding hs.isSmoothEmbedding_circleDescent
    fun i j hij => ?_, fun k t => Manifold.circleDescent_exp (hs.periodic k) t⟩
  simp only [Manifold.range_circleDescent (hs.periodic _)]
  exact hs.disjoint hij

variable {a b : Fin d → Circle → S} {Q Kw : Set S} {circ : S → Fin d} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}

/-- **Neighbourhoods inside the windows.**  A point of the fixed curves near a crossing counts in
every window as the crossing does. -/
theorem exists_windowNhd (ha : IsCurveFamily a)
    (hfar : FarFloer.Signs.IsWindowData a b Q Kw circ lo hi ch q) {p : S}
    (hp : p ∈ circleSet a ∩ circleSet b) :
    ∃ N ∈ 𝓝 p, ∀ k θ θ', a k (Circle.exp θ) = p → a k (Circle.exp θ') ∈ N →
      ∀ p' ∈ circleSet a ∩ circleSet b, circ p' = k →
        windowCount (lo p') (hi p') θ' = windowCount (lo p') (hi p') θ := by
  have : T2Space S := RiemannSurface.toT2Space
  obtain ⟨hlen, θ₀, hθ₀, hpθ⟩ := hfar.window p hp
  set C := a (circ p) '' (Circle.exp '' Icc (hi p) (lo p + 2 * π)) with hC
  have hCc : IsClosed C := ((isCompact_Icc.image Circle.exp.continuous).image
    (ha.continuous _)).isClosed
  set D := ⋃ k ∈ {k | k ≠ circ p}, range (a k) with hD
  have hDc : IsClosed D := isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite
    fun _ => (isCompact_range (ha.continuous k)).isClosed
  have hpC : p ∉ C := by
    rintro ⟨_, ⟨t, ht, rfl⟩, he⟩
    obtain ⟨i, hi'⟩ := Circle.exp_eq_exp.1 (ha.injective _ (he.trans hpθ.symm))
    have h1 : (i : ℝ) * (2 * π) < (1 : ℤ) * (2 * π) := by push_cast; linarith [ht.2, hθ₀.1]
    have h2 : ((0 : ℤ) : ℝ) * (2 * π) < (i : ℝ) * (2 * π) := by
      push_cast; linarith [ht.1, hθ₀.2]
    have h1' := Int.cast_lt.1 (lt_of_mul_lt_mul_right h1 Real.two_pi_pos.le)
    have h2' := Int.cast_lt.1 (lt_of_mul_lt_mul_right h2 Real.two_pi_pos.le)
    omega
  have hpD : p ∉ D := fun h => by
    obtain ⟨k, hk, hpk⟩ := mem_iUnion₂.1 h
    exact disjoint_left.1 (ha.disjoint hk) hpk ⟨_, hpθ⟩
  refine ⟨(C ∪ D)ᶜ, (hCc.union hDc).isOpen_compl.mem_nhds (not_or.2 ⟨hpC, hpD⟩),
    fun k θ θ' hθ hθ' p' hp' hk' => ?_⟩
  obtain rfl : circ p = k := hfar.circ_eq ha hp ⟨_, hθ⟩
  -- both angles are in the window of `p`, up to turns
  have hin : ∀ t, a (circ p) (Circle.exp t) ∉ C →
      ∃ t' ∈ Ioo (lo p) (hi p), Circle.exp t' = Circle.exp t := by
    intro t ht
    obtain ⟨t', ht', he⟩ := (show Periodic Circle.exp (2 * π) from
      Circle.periodic_exp).exists_mem_Ico Real.two_pi_pos t (lo p)
    have hlt : t' < hi p := lt_of_not_ge fun h =>
      ht ⟨_, ⟨t', ⟨h, ht'.2.le⟩, rfl⟩, by rw [he]⟩
    refine ⟨t', ⟨ht'.1.lt_of_ne fun e => ht ⟨_, ⟨lo p + 2 * π, ?_, rfl⟩, ?_⟩, hlt⟩, he.symm⟩
    · exact ⟨hlen.le, le_rfl⟩
    · rw [Circle.periodic_exp, e, he]
  obtain ⟨t, ht, het⟩ := hin θ (by rwa [hθ])
  obtain ⟨t', ht', het'⟩ := hin θ' fun h => hθ' (Or.inl h)
  rw [← windowCount_eq_of_exp_eq het, ← windowCount_eq_of_exp_eq het']
  by_cases he : p' = p
  · subst he
    rw [windowCount_eq_one hlen (Ioo_subset_Ico_self ht),
      windowCount_eq_one hlen (Ioo_subset_Ico_self ht')]
  obtain ⟨-, θ'', hθ'', -⟩ := hfar.window p' hp'
  have key : ∀ x ∈ Ioo (lo p) (hi p), windowCount (lo p') (hi p') x = 0 := fun x hx => by
    obtain ⟨x', hx', hex⟩ := (show Periodic Circle.exp (2 * π) from
      Circle.periodic_exp).exists_mem_Ico Real.two_pi_pos x (lo p')
    rw [windowCount_eq_of_exp_eq hex]
    refine windowCount_eq_zero (hθ''.1.trans hθ''.2).le ⟨le_of_not_gt fun hlt => he ?_, hx'.2⟩
    exact hfar.separated p' hp' p hp hk' _ ⟨hx'.1, hlt.le⟩ x (Ioo_subset_Icc_self hx) hex.symm
  rw [key t' ht', key t ht]

variable [CompactSpace S] [Nonempty (Fin d)]

/-- **The copies.**  For low graphs in the bands the crossings of `a` with the cores `b` have
copies in the given neighbourhoods, on the same circles and in the same windows. -/
theorem exists_nearCopies (ha : IsCurveFamily a)
    (hae : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a k))
    (hbe : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b k)) (hab : Crosses a b)
    (hG : Isotopy.IsBandFamily K G) (hb : ∀ k, range (b k) = range fun u => G k (u, 0))
    (hfar : FarFloer.Signs.IsWindowData a b Q Kw circ lo hi ch q) {U : S → Set S}
    (hU : ∀ p ∈ circleSet a ∩ circleSet b, U p ∈ 𝓝 p) :
    ∃ τ > 0, ∀ h : Fin d → ℝ → ℝ, (∀ i, Differentiable ℝ (h i)) →
      (∀ i, Periodic (h i) (2 * π)) → (∀ i s, |h i s| < τ ∧ |deriv (h i) s| < τ) →
      ∀ c : Fin d → Circle → S, IsCurveFamily c →
        (∀ i s, c i (Circle.exp s) = G i (s, h i s)) →
        ∃ T : S → S, BijOn T (circleSet a ∩ circleSet b) (circleSet a ∩ circleSet c) ∧
          ∀ p ∈ circleSet a ∩ circleSet b, T p ∈ U p ∧ ∀ k,
            (p ∈ range (a k) → T p ∈ range (a k)) ∧ (p ∈ range (b k) → T p ∈ range (c k)) ∧
            ∀ θ θ', a k (Circle.exp θ) = p → a k (Circle.exp θ') = T p →
              ∀ p' ∈ circleSet a ∩ circleSet b, circ p' = k →
                windowCount (lo p') (hi p') θ' = windowCount (lo p') (hi p') θ := by
  set b' := bandCurve G 0 with hb'def
  have hv : |(0 : ℝ × ℝ).1| + |(0 : ℝ × ℝ).2| < 1 := by simp
  have hb' : IsCurveFamily b' := hG.isCurveFamily_bandCurve hv
  have hrange : ∀ k, range (b' k) = range (b k) := fun k => by
    rw [hb'def, hG.range_bandCurve_zero, hb]
  have hset : circleSet b' = circleSet b := by simp only [circleSet_eq_iUnion, hrange]
  have hab' : Crosses a b' := fun i j s t hst => transverse_of_range_eq (hae i) (hbe j)
    ((hG.isCircleSystem_waveGraph hv).isSmoothEmbedding_circleDescent j) (hrange j)
    (fun s t h => hab i j s t h) hst
  obtain ⟨Q', K', circ', lo', hi', ch', q', -, hfar'⟩ :=
    exists_farData ha hb' hab' finite_empty (empty_subset _)
  choose! N hN hNwin using fun p hp => exists_windowNhd ha hfar (p := p) hp
  obtain ⟨τ, hτ, htr⟩ := exists_translate ha hb' hab' hG.isBand
    (fun k t => by rw [hb'def, hG.bandCurve_exp hv]; simp [Isotopy.wave]) hG.eq_of_apply_eq hfar'
    (U := fun p => U p ∩ N p) (by rw [hset]; exact fun p hp => inter_mem (hU p hp) (hN p hp))
  refine ⟨τ, hτ, fun h hd hper hs c hc hch => ?_⟩
  obtain ⟨-, T, hT, hTU, hTidx⟩ := htr h hd hper (fun i s => (hs i s).1) (fun i s => (hs i s).2)
    c hc hch
  rw [hset] at hT hTU hTidx
  refine ⟨T, hT, fun p hp => ⟨(hTU p hp).1, fun k => ⟨(hTidx p hp k).1,
    fun h => (hTidx p hp k).2.1 (hrange k ▸ h), fun θ θ' hθ hθ' p' hp' hk => ?_⟩⟩⟩
  exact hNwin p hp k θ θ' hθ (hθ'.symm ▸ (hTU p hp).2) p' hp' hk

end FloerTheory.BorderedUniqueness.Lower

end
