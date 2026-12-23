/-
Rolling the basepoint over the edge of a lens.
-/
import Canon.Lemmas.Analysis.SmoothFlow
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.UnitBand
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.LensMotions
import Canon.Lemmas.FurtherProofs.FloerNaturality.OtherSide.Proofs.Side

/-!
# Rolling over the edge of a lens

A lens lies above the surface of a side, and the lens of the other side is the same one below it.
The basepoint is on the surface, so the one is not moved to the other by a based isotopy along the
orbits. First the basepoint rolls over the edge of the lens to the upper face, along a line of
descent of the height; then the lens moves down until its upper face is in the surface.

## Main results

* `FurtherProofs.FloerNaturality.IsLensHeight.exists_flow`: a flow along which heights grow with
  the time;
* `FurtherProofs.FloerNaturality.IsLensHeight.exists_edgeFlow`: motions along the faces of a lens;
* `FurtherProofs.FloerNaturality.SideReading.Lens.exists_roll`: from one lens to the other.
-/

noncomputable section

open CategoryTheory Set Filter Function Canon FloerAnalysis FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology

universe u v

namespace FurtherProofs.FloerNaturality

/-- **A flow of the line** that translates the points of an interval while they stay in it, and
rests off a neighbourhood of it. -/
theorem exists_intervalFlow {p q ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (fun y : ℝ × ℝ => φ y.1 y.2) ∧ (∀ x, φ 0 x = x) ∧
      (∀ s t x, φ (s + t) x = φ s (φ t x)) ∧ (∀ t, ∀ x ∉ Ioo (p - ε) (q + ε), φ t x = x) ∧
      ∀ t, ∀ x ∈ Icc p q, x + t ∈ Icc p q → φ t x = x + t := by
  set χ : ℝ → ℝ := fun x => Real.smoothTransition (2 * (x - (p - ε)) / ε) *
    Real.smoothTransition (2 * (q + ε - x) / ε) with hχdef
  have hχ : ContDiff ℝ ∞ χ :=
    (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
      (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hχ0 : ∀ x ∉ Ioo (p - ε) (q + ε), χ x = 0 := fun x hx => by
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx
    rcases hx with h | h
    · rw [hχdef]
      simp only [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith : 2 * (x - (p - ε)) ≤ 0) hε.le), zero_mul]
    · rw [hχdef]
      simp only [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith : 2 * (q + ε - x) ≤ 0) hε.le), mul_zero]
  have hχ1 : ∀ x ∈ Ioo (p - ε / 2) (q + ε / 2), χ x = 1 := fun x hx => by
    rw [hχdef]
    simp only [Real.smoothTransition.one_of_one_le
      ((one_le_div hε).2 (by linarith [hx.1] : ε ≤ 2 * (x - (p - ε)))),
      Real.smoothTransition.one_of_one_le
        ((one_le_div hε).2 (by linarith [hx.2] : ε ≤ 2 * (q + ε - x))), mul_one]
  have hsupp : HasCompactSupport χ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := p - ε) (b := q + ε)) fun x hx => by_contra fun h =>
      hx (hχ0 x fun h' => h (Ioo_subset_Icc_self h'))
  obtain ⟨Θ, hΘ, h0, hd, hadd, hfix⟩ := SmoothFlow.exists_contDiff_flow hχ hsupp
  obtain ⟨K, -, hK, -⟩ := SmoothFlow.exists_lipschitzWith_bound (hχ.of_le (by simp)) hsupp
  refine ⟨Θ, hΘ, h0, hadd, fun t x hx => hfix t x (hχ0 x hx), fun t x hx hxt => ?_⟩
  refine ODE_solution_unique_of_mem_Ioo (v := fun _ => χ) (s := fun _ => univ) (t₀ := 0)
    (a := p - ε / 2 - x) (b := q + ε / 2 - x) (f := fun t => Θ t x) (g := fun t => x + t)
    (fun _ _ => hK.lipschitzOnWith) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    (fun t _ => ⟨hd t x, mem_univ _⟩) (fun t ht => ⟨?_, mem_univ _⟩) (by simp [h0])
    ⟨by linarith [hxt.1], by linarith [hxt.2]⟩
  rw [hχ1 _ ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  simpa using (hasDerivAt_id t).const_add x

/-- **Heights grow with the time** along a flow of the surface, below the other critical points. -/
theorem IsLensHeight.exists_flow {F : BasedSurface} {e : F → ℝ} {m : F} (he : IsLensHeight F e m) :
    ∃ (φ : ℝ → F → F) (b : ℝ), 0 < b ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × F => φ p.1 p.2) ∧ (∀ x, φ 0 x = x) ∧
      (∀ s t x, φ (s + t) x = φ s (φ t x)) ∧
      ∀ t x, e x ∈ Icc (-1 - b) b → e x + t ∈ Icc (-1 - b) b → e (φ t x) = e x + t := by
  have hfin := he.isMorseFunction.finite_setOf_isCriticalPoint
  have hs := he.isMorseFunction.1
  -- no critical values close to the interval
  obtain ⟨b, hb, hbm, hbc⟩ : ∃ b > 0, e m < -1 - b ∧
      ∀ p, IsCriticalPoint (𝓡 2) e p → p ≠ m → b < e p := by
    have h1 : ∀ᶠ b : ℝ in 𝓝[>] 0, ∀ p ∈ {p | IsCriticalPoint (𝓡 2) e p}, p ≠ m → b < e p :=
      (eventually_all_finite hfin).2 fun p hp => by
        by_cases hpm : p = m
        · exact .of_forall fun b h => absurd hpm h
        · filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds (he.critical p hp hpm).1)]
            with b hb _ using hb
    have h2 : ∀ᶠ b : ℝ in 𝓝[>] 0, b < -1 - e m :=
      nhdsWithin_le_nhds (eventually_lt_nhds (by linarith [he.apply_lt]))
    obtain ⟨b, ⟨h3, h4⟩, h5⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
    exact ⟨b, h5, by linarith, h3⟩
  obtain ⟨Y, hY⟩ := he.isMorseFunction.exists_isPseudoGradient
  obtain ⟨ρ, -, -, hρ, hunit, -⟩ := HandleCalculus.exists_unitField hs hY hfin
    (K := Icc (-1 - b) b) isClosed_Icc (fun p hp hpK => by
      by_cases hpm : p = m
      · exact hpK.1.not_gt (hpm ▸ hbm)
      · exact hpK.2.not_gt (hbc p hp hpm)) isClosed_empty (empty_disjoint _)
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hρ.contMDiff_field
  refine ⟨φ, b, hb, hφ.contMDiff, hφ.map_zero, hφ.map_add, fun t x hx hxt => ?_⟩
  have up : ∀ t x, 0 ≤ t → e x ∈ Icc (-1 - b) b → e x + t ∈ Icc (-1 - b) b →
      e (φ t x) = e x + t := fun t x ht hx hxt =>
    HandleCalculus.height_eq_add hρ hφ hs (c := e x) (c' := b)
      (fun y hy => hunit y ⟨hx.1.trans hy.1, hy.2⟩) rfl ⟨ht, by linarith [hxt.2]⟩
  rcases le_total 0 t with ht | ht
  · exact up t x ht hx hxt
  · have h := HandleCalculus.height_eq_add hρ.opposite hφ.reverse hs.neg (c := -e x) (c' := 1 + b)
      (fun y hy => ?_) rfl (s := -t) ⟨neg_nonneg.2 ht, by linarith [hxt.1]⟩
    · simp only [neg_neg] at h
      linarith
    · rw [differential_opposite]
      exact hunit y ⟨by linarith [hy.2], by linarith [hy.1, hx.2]⟩

/-- Between two times a fold is above a small level. -/
theorem IsFold.le_apply {a : ℝ → ℝ} (ha : IsFold a) {c s : ℝ} (hc : c ≤ 1 / 2)
    (hs : s ∈ Icc c (2 - c)) : c ≤ a s := by
  have key : ∀ r ≤ 1, c ≤ r → c ≤ a r := fun r hr h => by
    conv_lhs => rw [← ha.apply_of_le c hc]
    exact ha.strictMonoOn.monotoneOn (show c ≤ 1 by linarith) hr h
  rcases le_total s 1 with h | h
  · exact key s h hs.1
  · rw [← ha.apply_two_sub]
    exact key _ (by linarith) (by linarith [hs.2])

/-- A fold is at most one. -/
theorem IsFold.apply_le {a : ℝ → ℝ} (ha : IsFold a) (s : ℝ) : a s ≤ 1 := by
  refine le_trans ?_ ha.apply_one_le
  rcases le_total s 1 with h | h
  · exact ha.strictMonoOn.monotoneOn h self_mem_Iic h
  · exact ha.strictAntiOn.antitoneOn self_mem_Ici h h

/-- **Rolling over the edge** of the lens. -/
theorem IsLensHeight.exists_edgeFlow {F : BasedSurface} {e : F → ℝ} {m : F}
    (he : IsLensHeight F e m) {a : ℝ → ℝ} (ha : IsFold a) {φ : ℝ → F → F} {b : ℝ} (hb : 0 < b)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × F => φ p.1 p.2))
    (hφ0 : ∀ x, φ 0 x = x) (hφa : ∀ s t x, φ (s + t) x = φ s (φ t x))
    (hφe : ∀ t x, e x ∈ Icc (-1 - b) b → e x + t ∈ Icc (-1 - b) b → e (φ t x) = e x + t)
    {c : ℝ} (hc : 0 < c) :
    ∃ P : ℝ → F × ℝ → F × ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (uncurry P) ∧
      (∀ p, P 0 p = p) ∧ (∀ v p, P (-v) (P v p) = p) ∧
      (∀ v p, a ((P v p).2 - e (P v p).1) + e (P v p).1 = a (p.2 - e p.1) + e p.1) ∧
      (∀ v p, c ≤ e p.1 → P v p = p) ∧ (∀ v p, 4 ≤ |p.2| → P v p = p) ∧
      ∀ v ∈ Icc (0 : ℝ) 2, P v (F.point, 0) = (φ (-a v) F.point, v - a v) := by
  obtain ⟨ε, hε, hε2, hεb, hεc⟩ : ∃ ε > 0, ε ≤ 1 / 2 ∧ 2 * ε ≤ b ∧ 2 * ε ≤ c :=
    ⟨min (1 / 2) (min (b / 2) (c / 2)), by positivity, min_le_left _ _, by
      linarith [(min_le_right (1 / 2) (min (b / 2) (c / 2))).trans (min_le_left _ _)], by
      linarith [(min_le_right (1 / 2) (min (b / 2) (c / 2))).trans (min_le_right _ _)]⟩
  obtain ⟨σ, hσ, hσ0, hσa, hσfix, hσt⟩ := exists_intervalFlow (p := 0) (q := 2) hε
  let χ : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  have hes := he.isMorseFunction.1
  -- the height of the image
  let U (v : ℝ) (p : F × ℝ) : ℝ := σ (v * χ (a (p.2 - e p.1) + e p.1)) (p.2 - e p.1)
  let H (v : ℝ) (p : F × ℝ) : ℝ := a (p.2 - e p.1) + e p.1 - a (U v p)
  let P (v : ℝ) (p : F × ℝ) : F × ℝ := (φ (H v p - e p.1) p.1, U v p + H v p)
  have hmoved : ∀ v p, U v p ≠ p.2 - e p.1 → |a (p.2 - e p.1) + e p.1| < ε ∧
      p.2 - e p.1 ∈ Ioo (-ε) (2 + ε) ∧ U v p ∈ Ioo (-ε) (2 + ε) := fun v p hp => by
    refine ⟨?_, ?_, ?_⟩
    · by_contra! h
      refine hp ?_
      show σ _ _ = _
      rw [χ.zero_of_le_dist (by simpa using h), mul_zero, hσ0]
    · by_contra h
      exact hp (hσfix _ _ (by rwa [zero_sub]))
    · by_contra h
      refine hp ?_
      have h1 := hσfix (-(v * χ (a (p.2 - e p.1) + e p.1))) (U v p) (by rwa [zero_sub])
      rwa [show U v p = σ _ _ from rfl, ← hσa, neg_add_cancel, hσ0, eq_comm] at h1
  have hrange : ∀ {s}, s ∈ Ioo (-ε) (2 + ε) → a s ∈ Icc (-ε) 1 := fun {s} hs =>
    ⟨ha.le_apply (by linarith) ⟨hs.1.le, by linarith [hs.2]⟩, ha.apply_le s⟩
  have he' : ∀ v p, e (P v p).1 = H v p := fun v p => by
    by_cases hp : U v p = p.2 - e p.1
    · have h1 : H v p = e p.1 := by
        show a _ + e p.1 - a (U v p) = _
        rw [hp]
        ring
      show e (φ (H v p - e p.1) p.1) = _
      rw [h1, sub_self, hφ0]
    · obtain ⟨h1, h2, h3⟩ := hmoved v p hp
      have h4 := hrange h2
      have h5 := hrange h3
      have h6 := abs_lt.1 h1
      have h7 : H v p = a (p.2 - e p.1) + e p.1 - a (U v p) := rfl
      refine (hφe _ _ ⟨?_, ?_⟩ ⟨?_, ?_⟩).trans (by ring) <;>
        linarith [h4.1, h4.2, h5.1, h5.2, h6.1, h6.2]
  have hrest : ∀ v p, U v p = p.2 - e p.1 → P v p = p := fun v p hp => by
    have h1 : H v p = e p.1 := by
      show a _ + e p.1 - a (U v p) = _
      rw [hp]
      ring
    show (φ (H v p - e p.1) p.1, U v p + H v p) = p
    rw [h1, hp, sub_self, hφ0, sub_add_cancel]
  have hu : ∀ v p, (P v p).2 - e (P v p).1 = U v p := fun v p => by
    rw [he']
    exact add_sub_cancel_right _ _
  have hg : ∀ v p, a ((P v p).2 - e (P v p).1) + e (P v p).1 = a (p.2 - e p.1) + e p.1 :=
    fun v p => by
      rw [hu, he']
      exact add_sub_cancel _ _
  refine ⟨P, ?_, fun p => ?_, fun v p => ?_, hg, fun v p hp => ?_, fun v p hp => ?_, fun v hv => ?_⟩
  · have h1 : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
        fun q : ℝ × F × ℝ => e q.2.1 := hes.comp (contMDiff_fst.comp contMDiff_snd)
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
        fun q : ℝ × F × ℝ => q.2.2 := contMDiff_snd.comp contMDiff_snd
    have ha' := ha.contDiff.contMDiff
    have h3 := (ha'.comp (h2.sub h1)).add h1
    have h4 : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞ (uncurry U) :=
      hσ.contMDiff.comp ((contMDiff_fst.mul (χ.contDiff.contMDiff.comp h3)).prodMk_space
        (h2.sub h1))
    have h5 : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞ (uncurry H) :=
      h3.sub (ha'.comp h4)
    exact (hφ.comp ((h5.sub h1).prodMk (contMDiff_fst.comp contMDiff_snd))).prodMk (h4.add h5)
  · refine hrest 0 p ?_
    show σ _ _ = _
    rw [zero_mul, hσ0]
  · have h1 : U (-v) (P v p) = p.2 - e p.1 := by
      show σ (-v * χ (a ((P v p).2 - e (P v p).1) + e (P v p).1)) ((P v p).2 - e (P v p).1) = _
      rw [hg, hu]
      show σ _ (σ _ _) = _
      rw [← hσa, neg_mul, neg_add_cancel, hσ0]
    have h2 : H (-v) (P v p) = e p.1 := by
      show a ((P v p).2 - e (P v p).1) + e (P v p).1 - a (U (-v) (P v p)) = _
      rw [hg, h1]
      ring
    show (φ (H (-v) (P v p) - e (P v p).1) (P v p).1, U (-v) (P v p) + H (-v) (P v p)) = p
    rw [h1, h2, he', sub_add_cancel]
    show (φ _ (φ _ _), p.2) = p
    rw [← hφa, sub_add_sub_cancel, sub_self, hφ0]
  · refine hrest v p (by_contra fun h => ?_)
    obtain ⟨h1, h2, -⟩ := hmoved v p h
    linarith [(hrange h2).1, (abs_lt.1 h1).2]
  · refine hrest v p (by_contra fun h => ?_)
    obtain ⟨h1, h2, -⟩ := hmoved v p h
    have h3 := hrange h2
    have h4 := abs_lt.1 h1
    refine hp.not_gt (abs_lt.2 ⟨?_, ?_⟩) <;> linarith [h2.1, h2.2, h3.1, h3.2]
  · have ha0 : a 0 = 0 := ha.apply_of_le 0 (by norm_num)
    have h0 : (0 : ℝ) - e F.point = 0 := by rw [he.apply_point, sub_zero]
    have h1 : U v (F.point, 0) = v := by
      show σ (v * χ (a (0 - e F.point) + e F.point)) (0 - e F.point) = v
      rw [h0, ha0, he.apply_point, zero_add,
        χ.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hε).le), mul_one,
        hσt v 0 (by simp) (by simpa using hv), zero_add]
    have h2 : H v (F.point, 0) = -a v := by
      show a (0 - e F.point) + e F.point - a (U v (F.point, 0)) = _
      rw [h1, h0, ha0, he.apply_point]
      ring
    show (φ (H v (F.point, 0) - e F.point) F.point, U v (F.point, 0) + H v (F.point, 0)) = _
    rw [h1, h2, he.apply_point, sub_zero, sub_eq_add_neg]

/-- **Rolling the basepoint over the edge of the lens**, and moving the lens down. -/
theorem IsLensHeight.exists_rolling {F : BasedSurface} {e : F → ℝ} {m : F}
    (he : IsLensHeight F e m) {a : ℝ → ℝ} (ha : IsFold a) {c : ℝ} (hc : 0 < c) :
    ∃ G G' : ℝ → F × ℝ → F × ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (uncurry G) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (uncurry G') ∧
      (∀ s p, G' s (G s p) = p) ∧ (∀ s p, G s (G' s p) = p) ∧ (∀ s p, 8 ≤ |p.2| → G s p = p) ∧
      (∀ p, G 0 p = p) ∧ (∀ s, G s (F.point, 0) = (F.point, 0)) ∧
      (∀ p, 0 ≤ a (p.2 - e p.1) + e p.1 ↔ 0 ≤ a (-(G 1 p).2 - e (G 1 p).1) + e (G 1 p).1) ∧
      (∀ p, c ≤ e p.1 → (G 1 p).1 = p.1) ∧
      ∀ x, c ≤ e x → ∀ t ∈ Icc (0 : ℝ) 3, G 1 (x, t) = (x, t - 2 - 2 * e x) := by
  obtain ⟨φ, b, hb, hφ, hφ0, hφa, hφe⟩ := he.exists_flow
  obtain ⟨P, hP, hP0, hPinv, hPg, hPc, hPfix, hPw⟩ := he.exists_edgeFlow ha hb hφ hφ0 hφa hφe hc
  obtain ⟨τ, hτ, hτ0, hτa, hτfix, hτt⟩ := exists_intervalFlow (p := -6) (q := 6) one_pos
  have ha0 : a 0 = 0 := ha.apply_of_le 0 (by norm_num)
  have ha2 : a 2 = 0 := by rw [← ha.apply_two_sub, sub_self, ha0]
  let κ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let σ (s : ℝ) : ℝ := 2 * Real.smoothTransition s
  let β (s : ℝ) (x : F) : ℝ := σ s - a (σ s) + σ s * (e x + a (σ s))
  let A (r s : ℝ) (p : F × ℝ) : F × ℝ := (φ (r * (a (σ s) * κ p.2)) p.1, p.2)
  let B (r s : ℝ) (p : F × ℝ) : F × ℝ := (p.1, τ (r * β s p.1) p.2)
  let G (s : ℝ) (p : F × ℝ) : F × ℝ := A 1 s (B (-1) s (P (σ s) p))
  have hσI : ∀ s, σ s ∈ Icc (0 : ℝ) 2 := fun s =>
    ⟨mul_nonneg two_pos.le (Real.smoothTransition.nonneg s), by
      linarith [Real.smoothTransition.le_one s, show σ s = 2 * Real.smoothTransition s from rfl]⟩
  have hσ0 : σ 0 = 0 := by simp [σ]
  have hσ1 : σ 1 = 2 := by simp [σ]
  have hσm : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × F × ℝ => σ q.1 :=
    (contDiff_const.mul Real.smoothTransition.contDiff).contMDiff.comp contMDiff_fst
  have haσ : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
      fun q : ℝ × F × ℝ => a (σ q.1) := ha.contDiff.contMDiff.comp hσm
  have hx : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) (𝓡 2) ∞ fun q : ℝ × F × ℝ => q.2.1 :=
    contMDiff_fst.comp contMDiff_snd
  have ht : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × F × ℝ => q.2.2 :=
    contMDiff_snd.comp contMDiff_snd
  have hA : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (uncurry (A r)) := fun r =>
    (hφ.comp ((contMDiff_const.mul (haσ.mul (κ.contDiff.contMDiff.comp ht))).prodMk hx)).prodMk ht
  have hB : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (uncurry (B r)) := fun r =>
    hx.prodMk (hτ.contMDiff.comp ((contMDiff_const.mul ((hσm.sub haσ).add
      (hσm.mul ((he.isMorseFunction.1.comp hx).add haσ)))).prodMk_space ht))
  have hAA : ∀ r r', r + r' = 0 → ∀ s p, A r s (A r' s p) = p := fun r r' hr s p => by
    show (φ _ (φ _ _), p.2) = p
    rw [← hφa, ← add_mul, hr, zero_mul, hφ0]
  have hBB : ∀ r r', r + r' = 0 → ∀ s p, B r s (B r' s p) = p := fun r r' hr s p => by
    show (p.1, τ _ (τ _ _)) = p
    rw [← hτa, ← add_mul, hr, zero_mul, hτ0]
  have hPP : ∀ v p, P v (P (-v) p) = p := fun v p => by simpa using hPinv (-v) p
  have hG1 : ∀ p, G 1 p = ((P 2 p).1, τ (-(2 + 2 * e (P 2 p).1)) (P 2 p).2) := fun p => by
    show (φ (1 * (a (σ 1) * _)) (P (σ 1) p).1, τ (-1 * (σ 1 - a (σ 1) + σ 1 * (_ + a (σ 1)))) _) = _
    rw [hσ1, ha2, zero_mul, mul_zero, hφ0]
    congr 2
    ring
  refine ⟨G, fun s p => P (-σ s) (B 1 s (A (-1) s p)), (hA 1).comp (contMDiff_fst.prodMk
    ((hB (-1)).comp (contMDiff_fst.prodMk (hP.comp (hσm.prodMk contMDiff_snd))))),
    hP.comp (hσm.neg.prodMk ((hB 1).comp (contMDiff_fst.prodMk (hA (-1))))), fun s p => ?_,
    fun s p => ?_, fun s p hp => ?_, fun p => ?_, fun s => ?_, fun p => ?_,
    fun p hp => by rw [hG1, hPc _ _ hp], fun x hx t ht => ?_⟩
  · show P _ (B 1 s (A (-1) s (A 1 s (B (-1) s _)))) = p
    rw [hAA _ _ (by norm_num), hBB _ _ (by norm_num), hPinv]
  · show A 1 s (B (-1) s (P _ (P _ _))) = p
    rw [hPP, hBB _ _ (by norm_num), hAA _ _ (by norm_num)]
  · have h1 : B (-1) s p = p := Prod.ext rfl (hτfix _ _ fun h => by
      linarith [abs_lt.2 (⟨by linarith [h.1], by linarith [h.2]⟩ : -7 < p.2 ∧ p.2 < 7)])
    have h2 : κ p.2 = 0 := κ.zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero]
      exact le_trans (by norm_num [κ]) hp)
    show A 1 s (B (-1) s (P (σ s) p)) = p
    rw [hPfix _ _ (by linarith), h1]
    show (φ (1 * (a (σ s) * κ p.2)) p.1, p.2) = p
    rw [h2, mul_zero, mul_zero, hφ0]
  · show (φ (1 * (a (σ 0) * _)) (P (σ 0) p).1, τ (-1 * (σ 0 - a (σ 0) + σ 0 * _)) (P (σ 0) p).2) = p
    rw [hσ0, hP0, ha0, zero_mul, zero_mul, mul_zero, sub_zero, add_zero, mul_zero, hφ0,
      hτ0]
  · have hv := hσI s
    have h1 := ha.le_apply (c := 0) (by norm_num) (by simpa using hv)
    have h2 := ha.apply_le (σ s)
    have h3 : e (φ (-a (σ s)) F.point) = -a (σ s) := by
      rw [hφe _ _ (by rw [he.apply_point]; constructor <;> linarith)
        (by rw [he.apply_point]; constructor <;> linarith), he.apply_point, zero_add]
    have h4 : B (-1) s (P (σ s) (F.point, 0)) = (φ (-a (σ s)) F.point, 0) := by
      rw [hPw _ hv]
      show (_, τ (-1 * (σ s - a (σ s) + σ s * (e (φ (-a (σ s)) F.point) + a (σ s)))) _) = _
      rw [h3, neg_add_cancel, mul_zero, add_zero, hτt _ _ ⟨by linarith [hv.1], by linarith [hv.2]⟩
        (by rw [neg_one_mul, add_neg_cancel]; norm_num), neg_one_mul, add_neg_cancel]
    show A 1 s (B (-1) s (P (σ s) (F.point, 0))) = _
    rw [h4]
    show (φ (1 * (a (σ s) * κ 0)) (φ _ _), (0 : ℝ)) = _
    rw [κ.one_of_mem_closedBall (Metric.mem_closedBall_self one_pos.le), mul_one, one_mul, ← hφa,
      add_neg_cancel, hφ0]
  · have h1 := he.mem_Icc (P 2 p).1
    rw [← hPg 2 p, hG1]
    set x := (P 2 p).1
    set t := (P 2 p).2
    -- the points of the lens are near the surface
    have near : ∀ u, 0 ≤ a (u - e x) + e x → u - e x ∈ Icc (-(1 / 4) : ℝ) (2 - -(1 / 4)) :=
      fun u hu => ha.mem_Icc_of_le_apply (by norm_num) (by linarith [h1.2])
    show 0 ≤ a (t - e x) + e x ↔ 0 ≤ a (-τ (-(2 + 2 * e x)) t - e x) + e x
    constructor
    · intro h
      have h2 := near t h
      rw [hτt _ _ ⟨by linarith [h2.1, h1.1], by linarith [h2.2, h1.2]⟩
        ⟨by linarith [h2.1, h1.1, h1.2], by linarith [h2.2, h1.1, h1.2]⟩,
        show -(t + -(2 + 2 * e x)) - e x = 2 - (t - e x) by ring, ha.apply_two_sub]
      exact h
    · intro h
      set u := τ (-(2 + 2 * e x)) t with hu
      have h2 := near (-u) h
      have h3 : t = u + (2 + 2 * e x) := by
        rw [← hτt _ u ⟨by linarith [h2.2, h1.1, h1.2], by linarith [h2.1, h1.1, h1.2]⟩
          ⟨by linarith [h2.2, h1.1, h1.2], by linarith [h2.1, h1.1, h1.2]⟩, hu, ← hτa,
          add_neg_cancel, hτ0]
      rw [h3, show u + (2 + 2 * e x) - e x = 2 - (-u - e x) by ring, ha.apply_two_sub]
      exact h
  · have h1 := he.mem_Icc x
    rw [hG1, hPc _ _ hx, hτt _ _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
      ⟨by linarith [ht.1, h1.2], by linarith [ht.2, h1.1]⟩]
    exact Prod.ext rfl (by ring)

variable {X : BasedThreeManifold} {C : Type u} [Category.{v} C] {S : SideFunctor X C}
  {T : BendTheory C} {V : BasedSide X} {R : SideReading S T}

/-- The points of the collar in the lens. -/
theorem SideReading.Lens.flow_mem_iff (L : R.Lens V) (x : R.surface V) {t : ℝ}
    (ht : t ∈ Icc (-16 : ℝ) 16) : L.flow t (R.incl V x) ∈ L.side.carrierᶜ ↔
      0 ≤ L.fold (t - L.height x) + L.height x := by
  rw [L.compl_side]
  refine ⟨fun ⟨x', t', ht', h1, h2⟩ => ?_,
    fun h => ⟨x, t, Ioo_subset_Icc_self (L.mem_Ioo_of_nonneg h), h, rfl⟩⟩
  obtain ⟨rfl, rfl⟩ := (L.flow_eq_flow_iff ⟨by linarith [ht'.1], by linarith [ht'.2]⟩ ht).1 h2
  exact h1

/-- Points far from the surface are off the lens. -/
theorem SideReading.Lens.mem_side (L : R.Lens V) {y : X.carrier}
    (hy : L.time y ∉ Icc (-16 : ℝ) 16) : y ∈ L.side.carrier := by
  by_contra h
  obtain ⟨x, t, ht, -, rfl⟩ := L.compl_side.le h
  have h1 : t ∈ Icc (-16 : ℝ) 16 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact hy (by rwa [L.time_flow h1])

/-- **Rolling the basepoint over the edge of the lens.** The lens of the other side is the same,
moved down until its upper face is in the surface. -/
theorem SideReading.Lens.exists_roll (L : R.Lens V)
    (L' : R.Lens (otherSide V)) (ht : ∀ x, L'.time x = -L.time x)
    (hΦ : ∀ t x, L'.flow t x = L.flow (-t) x) (ha : L'.fold = L.fold)
    (he : ∀ x y, R.incl (otherSide V) y = R.incl V x → L'.height y = L.height x) {c : ℝ}
    (hc : 0 < c) : ∃ r : BasedDiffeomorphism X X, r.IsIsotopicToId ∧
      r.toDiffeomorph '' L.side.carrier = L'.side.carrier ∧
      (∀ x, c ≤ L.height x → ∀ t ∈ Icc (0 : ℝ) 3,
        r (L.flow t (R.incl V x)) = L.flow (t - 2 - 2 * L.height x) (R.incl V x)) ∧
      (∀ y, 8 ≤ |L.time y| → r y = y) ∧ ∀ x, c ≤ L.height x → ∀ t ∈ Icc (-16 : ℝ) 16,
        ∃ t' ∈ Icc (-16 : ℝ) 16, r (L.flow t (R.incl V x)) = L.flow t' (R.incl V x) := by
  obtain ⟨G, G', hG, hG', hGG, hGG', hfix, hG0, hGw, hGl, hGp, hGc⟩ :=
    L.isLensHeight.exists_rolling L.isFold hc
  obtain ⟨Ψ, hΨ, hΨout, hΨG⟩ := L.exists_isotopy hG hG' hGG hGG' hfix
  have hΨ0 : ∀ y, Ψ 0 y = y := fun y => by
    by_cases hy : L.time y ∈ Icc (-16 : ℝ) 16
    · obtain ⟨x, hx⟩ := L.exists_flow_eq hy
      conv_lhs => rw [← hx, hΨG 0 x _ hy, hG0]
      exact hx
    · exact hΨout 0 y hy
  have hw : L.flow 0 (R.incl V (R.surface V).point) = X.basepoint := by
    rw [L.isCollared.isFlowOf.map_zero, R.incl_point]
  have hI : ∀ x, ∀ t ∈ Icc (-16 : ℝ) 16, (G 1 (x, t)).2 ∈ Icc (-16 : ℝ) 16 := fun x t ht => by
    set p := G 1 (x, t) with hp
    rcases le_or_gt 8 |p.2| with h1 | h1
    · have h2 := congrArg (G' 1) (hfix 1 p h1)
      rw [hGG] at h2
      rwa [h2, hp, hGG]
    · exact ⟨by linarith [(abs_lt.1 h1).1], by linarith [(abs_lt.1 h1).2]⟩
  have hΨw : IsIsotopyOn univ {X.basepoint} Ψ :=
    ⟨hΨ, hΨ0, fun _ y hy => absurd (mem_univ y) hy, fun s y hy => by
      rw [mem_singleton_iff.1 hy, ← hw, hΨG s _ 0 (by norm_num), hGw]⟩
  refine ⟨hΨw.based 1, hΨw.isIsotopicToId 1, ?_, fun x hx t ht => ?_, fun y hy => ?_,
    fun x hx t ht => ⟨_, hI x t ht, (hΨG 1 x t ht).trans (by rw [hGp _ hx])⟩⟩
  · have key : ∀ y, y ∈ L.side.carrier ↔ Ψ 1 y ∈ L'.side.carrier := fun y => by
      by_cases hy : L.time y ∈ Icc (-16 : ℝ) 16
      swap
      · rw [hΨout 1 y hy]
        refine iff_of_true (L.mem_side hy) (L'.mem_side fun h => hy ?_)
        rw [ht] at h
        exact ⟨by linarith [h.2], by linarith [h.1]⟩
      obtain ⟨x, hx⟩ := L.exists_flow_eq hy
      set t := L.time y
      set p := G 1 (x, t) with hp
      have hpI := hI x t hy
      obtain ⟨x', hx'⟩ := L'.exists_incl_eq (y := R.incl V p.1) (by
        rw [ht, L.time_incl, neg_zero])
      rw [← hx, hΨG 1 x t hy, ← not_iff_not, ← mem_compl_iff, ← mem_compl_iff,
        L.flow_mem_iff x hy, hGl (x, t), ← hp, ← hx', show L.flow p.2 (R.incl (otherSide V) x') =
          L'.flow (-p.2) (R.incl (otherSide V) x') by rw [hΦ, neg_neg],
        L'.flow_mem_iff x' ⟨by linarith [hpI.2], by linarith [hpI.1]⟩, he _ _ hx', ha]
    refine Subset.antisymm ?_ fun y hy => ⟨(Ψ 1).symm y, (key _).2 ?_, (Ψ 1).apply_symm_apply y⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact (key y).1 hy
    · rwa [(Ψ 1).apply_symm_apply]
  · show Ψ 1 _ = _
    rw [hΨG 1 x t ⟨by linarith [ht.1], by linarith [ht.2]⟩, hGc x hx t ht]
  · show Ψ 1 y = y
    by_cases hy' : L.time y ∈ Icc (-16 : ℝ) 16
    · obtain ⟨x, hx⟩ := L.exists_flow_eq hy'
      conv_lhs => rw [← hx, hΨG 1 x _ hy', hfix 1 _ hy]
      exact hx
    · exact hΨout 1 y hy'

end FurtherProofs.FloerNaturality

end
