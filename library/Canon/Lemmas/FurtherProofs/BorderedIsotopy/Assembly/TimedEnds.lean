/-
Ends of sets of maps with a clock.
-/
import Canon.Lemmas.BorderedFloer.Strips.Assembly.EndOfRay
import Canon.Lemmas.BorderedFloer.Strips.Gluing.BrokenLength
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Assembly.Timed

/-!
# Ends of sets of maps with a clock

A set of maps of the disc that the translations do not preserve has two kinds of ends: at maps off
the set, and at pairs of a map of an invariant set and a map of the time.  In the first member of
such a pair the clock stands still, at `0` below the other or at `1` above it.

## Main results

* `FloerAnalysis.Orbits.exists_isEndAt_withClock`: an end at a map from a ray.
-/

open Metric Set Filter
open scoped Topology unitInterval

noncomputable section

namespace FloerAnalysis.Orbits

open StripPath (stripPoint topPoint bottomPoint)

variable {X : Type*}

section

variable [TopologicalSpace X] {M : Set C(closedBall (0 : ℂ) 1, X)}

/-- Charts of the set are charts of the orbits. -/
theorem exists_chart_timed (h : ∀ w : M, ∃ Φ : OpenPartialHomeomorph M ℝ, w ∈ Φ.source)
    (p : Space (timed M)) :
    ∃ Φ : OpenPartialHomeomorph (Space (timed M)) ℝ, p ∈ Φ.source := by
  obtain ⟨Φ, hΦ⟩ := h ((timedHomeomorph M).symm p)
  exact ⟨(timedHomeomorph M).symm.toOpenPartialHomeomorph.trans Φ, by simpa using hΦ⟩

end

variable [MetricSpace X] {M : Set C(closedBall (0 : ℂ) 1, X)}

/-- **An end at a map from a ray.** -/
theorem exists_isEndAt_withClock
    (hchart : ∀ w : M, ∃ Φ : OpenPartialHomeomorph M ℝ, w ∈ Φ.source)
    {v : C(closedBall (0 : ℂ) 1, X)} (hv : v ∉ M) {γ : ℝ → M} {R : ℝ}
    (hc : ContinuousOn γ (Ici R)) (hi : InjOn γ (Ici R))
    (hlim : Tendsto (fun g => (γ g).1) atTop (𝓝 v))
    (hsurj : ∃ U ∈ 𝓝 v, ∀ w : M, w.1 ∈ U → w ∈ γ '' Ioi R) :
    ∃ N L, IsEndAt (M := timed M) (v.prodMk clock) N L := by
  have hclock : ∀ u : C(closedBall (0 : ℂ) 1, X), u.prodMk clock ∈ timed (univ : Set _) :=
    fun u => ⟨0, u, mem_univ u, translate_zero _⟩
  refine exists_isEndAt_of_ray translate_mem_timed exists_ne_of_mem_timed
    (exists_chart_timed hchart) (exists_ne_of_mem_timed _ (hclock v)) ?_
    (γ := fun g => timedHomeomorph M (γ g)) (R := R)
    ((timedHomeomorph M).continuous.comp_continuousOn hc)
    ((timedHomeomorph M).injective.comp_injOn hi) (fun U hU => ?_) ?_
  · rintro ⟨τ, w, hw, he⟩
    have h := congrArg timeOf he
    have h0 := timeOf_translate 0 v
    rw [translate_zero] at h0
    rw [timeOf_translate, h0] at h
    rw [h, translate_zero] at he
    exact hv ((ContinuousMap.ext fun z => congrArg Prod.fst (DFunLike.congr_fun he z) :
      w = v) ▸ hw)
  · filter_upwards [((continuous_prodMk_clock.tendsto v).comp hlim) hU] with g hg
    exact ⟨withClock (γ g), hg, rfl⟩
  · obtain ⟨U, hU, hsub⟩ := hsurj
    have hd : (fun f : timed (univ : Set C(closedBall (0 : ℂ) 1, X)) => (dropClock f).1) ⁻¹' U ∈
        𝓝 (⟨_, hclock v⟩ : timed (univ : Set C(closedBall (0 : ℂ) 1, X))) := by
      refine (continuous_subtype_val.comp continuous_dropClock).continuousAt.preimage_mem_nhds ?_
      have h := coe_dropClock_translate 0 (mem_univ v)
      simp only [translate_zero] at h
      rwa [Function.comp_apply, h]
    obtain ⟨U', hU', hsub'⟩ := (mem_nhds_subtype _ _ _).1 hd
    refine ⟨U', hU', ?_⟩
    rintro _ ⟨⟨_, τ, w, hw, rfl⟩, hf, rfl⟩
    have h := hsub' (show (⟨_, τ, w, mem_univ w, rfl⟩ : timed (univ : Set _)) ∈ _ from hf)
    rw [mem_preimage, coe_dropClock_translate τ (mem_univ w)] at h
    obtain ⟨g, hg, he⟩ := hsub ⟨w, hw⟩ h
    refine ⟨g, hg, ?_⟩
    simp only [he]
    exact mk_eq_mk_iff.2 ⟨τ, rfl⟩

/-- A clock of a map reads it when it is paired with a function. -/
theorem IsClock.comp_fst {v : C(closedBall (0 : ℂ) 1, X)} {G G' : C(ℝ × I, X) → ℝ}
    (h : IsClock v G G') (c : C(closedBall (0 : ℂ) 1, I)) :
    IsClock (v.prodMk c) (fun f => G (ContinuousMap.fst.comp f))
      fun f => G' (ContinuousMap.fst.comp f) where
  continuous := h.continuous.comp (ContinuousMap.continuous_postcomp _)
  continuous_rate := h.continuous_rate.comp (ContinuousMap.continuous_postcomp _)
  hasDerivAt f a := h.hasDerivAt (ContinuousMap.fst.comp f) a
  eq_zero := h.eq_zero
  rate_ne_zero := h.rate_ne_zero

/-- The mean height of a map of the strip at the times near zero. -/
def height (f : C(ℝ × I, X × I)) : ℝ :=
  (∫ t in (-1 : ℝ)..1, ((f (t, 0)).2 : ℝ)) - ∫ t in (-1 : ℝ)..1, Real.sigmoid t

/-- **The height is a clock** of each map with the clock. -/
theorem isClock_height (w : C(closedBall (0 : ℂ) 1, X)) :
    IsClock (w.prodMk clock) height fun f => ((f (1, 0)).2 : ℝ) - (f (-1, 0)).2 where
  continuous := by
    refine Continuous.sub ?_ continuous_const
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (f : C(ℝ × I, X × I)) t => ((f (t, 0)).2 : ℝ)) ?_ _ _
    exact continuous_subtype_val.comp (continuous_snd.comp
      (continuous_eval.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))))
  continuous_rate := by
    have h : ∀ p : ℝ × I, Continuous fun f : C(ℝ × I, X × I) => ((f p).2 : ℝ) := fun p =>
      continuous_subtype_val.comp (continuous_snd.comp (continuous_eval_const p))
    exact (h _).sub (h _)
  hasDerivAt f a := by
    set g : ℝ → ℝ := fun t => (f (t, 0)).2 with hg
    have hgc : Continuous g := continuous_subtype_val.comp (continuous_snd.comp
      (f.continuous.comp (continuous_id.prodMk continuous_const)))
    have hF : ∀ c, HasDerivAt (fun a => ∫ t in (0 : ℝ)..(c + a), g t) (g (c + a)) a := fun c =>
      ((hgc.integral_hasStrictDerivAt 0 (c + a)).hasDerivAt).comp_const_add c a
    refine (((hF 1).sub (hF (-1))).sub_const
      (∫ t in (-1 : ℝ)..1, Real.sigmoid t)).congr_of_eventuallyEq (Eventually.of_forall fun b => ?_)
    show (∫ t in (-1 : ℝ)..1, g (t + b)) - _ =
      (∫ t in (0 : ℝ)..(1 + b), g t) - (∫ t in (0 : ℝ)..(-1 + b), g t) - _
    rw [intervalIntegral.integral_comp_add_right, intervalIntegral.integral_interval_sub_left
      (hgc.intervalIntegrable _ _) (hgc.intervalIntegrable _ _)]
  eq_zero := sub_eq_zero.2 <| intervalIntegral.integral_congr fun t _ =>
    congrArg Subtype.val (clock_stripPoint (t, 0))
  rate_ne_zero := by
    have h : ∀ t, ((arcForm (w.prodMk clock) (t, 0)).2 : ℝ) = Real.sigmoid t := fun t =>
      congrArg Subtype.val (clock_stripPoint (t, 0))
    rw [h, h, sub_ne_zero]
    exact (Real.sigmoid_strictMono (by norm_num : (-1 : ℝ) < 1)).ne'

/-- Only at its own place a map with the clock has height zero. -/
theorem eq_zero_of_height (w : C(closedBall (0 : ℂ) 1, X)) {a : ℝ}
    (h : height (shiftForm a (arcForm (w.prodMk clock))) = 0) : a = 0 := by
  have hd := (isClock_height w).hasDerivAt (arcForm (w.prodMk clock))
  have hmono : StrictMono fun a => height (shiftForm a (arcForm (w.prodMk clock))) :=
    strictMono_of_deriv_pos fun a => by
      rw [(hd a).deriv]
      have h : ∀ t, ((shiftForm a (arcForm (w.prodMk clock)) (t, 0)).2 : ℝ) =
          Real.sigmoid (t + a) := fun t => congrArg Subtype.val (clock_stripPoint (t + a, 0))
      rw [h, h, sub_pos]
      exact Real.sigmoid_strictMono (by linarith)
  refine hmono.injective (h.trans ?_)
  simp only [shiftForm_zero]
  exact (isClock_height w).eq_zero.symm

/-- Nearness to a pair with heights. -/
theorem isNearPair_prodMk {v₁ v₂ u : C(closedBall (0 : ℂ) 1, X)}
    {h₁ h₂ h : C(closedBall (0 : ℂ) 1, I)} {c₁ c₂ ε : ℝ} :
    IsNearPair (v₁.prodMk h₁) (v₂.prodMk h₂) c₁ c₂ ε (u.prodMk h) ↔
      IsNearPair v₁ v₂ c₁ c₂ ε u ∧ IsNearPair h₁ h₂ c₁ c₂ ε h := by
  simp only [IsNearPair, ContinuousMap.prod_eval, Prod.dist_eq, max_le_iff]
  exact ⟨fun h => ⟨fun s t => ⟨fun ht => ((h s t).1 ht).1, fun ht => ((h s t).2 ht).1⟩,
    fun s t => ⟨fun ht => ((h s t).1 ht).2, fun ht => ((h s t).2 ht).2⟩⟩,
    fun h s t => ⟨fun ht => ⟨(h.1 s t).1 ht, (h.2 s t).1 ht⟩,
      fun ht => ⟨(h.1 s t).2 ht, (h.2 s t).2 ht⟩⟩⟩

/-- An end at a pair with heights, when the clocks of the two fix the place of a map. -/
theorem exists_isEnd_of_normalised {v₁ v₂ : C(closedBall (0 : ℂ) 1, X)}
    {h₁ h₂ : C(closedBall (0 : ℂ) 1, I)}
    (hne₁ : ∃ z z', v₁.prodMk h₁ z ≠ v₁.prodMk h₁ z')
    (hne₂ : ∃ z z', v₂.prodMk h₂ z ≠ v₂.prodMk h₂ z')
    (hjoin : v₁ topPoint = v₂ bottomPoint) (hjoin' : h₁ topPoint = h₂ bottomPoint)
    {G₁ G₁' G₂ G₂' : C(ℝ × I, X × I) → ℝ} (hG₁ : IsClock (v₁.prodMk h₁) G₁ G₁')
    (hG₂ : IsClock (v₂.prodMk h₂) G₂ G₂') {r : ℝ → ℝ} {P : ℝ → C(closedBall (0 : ℂ) 1, X) → Prop}
    (hheight : ∀ ε > 0, ∀ᶠ s in atTop, IsNearPair h₁ h₂ (r s - s) (r s + s) ε clock)
    (hnorm : ∀ (s τ : ℝ) (u : C(closedBall (0 : ℂ) 1, X)),
      (G₁ (shiftForm (-s) (arcForm (translate τ (u.prodMk clock)))) = 0 ∧
        G₂ (shiftForm s (arcForm (translate τ (u.prodMk clock)))) = 0) ↔ τ = r s ∧ P s u)
    (hfamily : ∀ ε > 0, ∀ᶠ s in atTop, ∃ u : M,
      IsNearPair v₁ v₂ (r s - s) (r s + s) ε u.1 ∧ P s u.1)
    (hunique : ∃ ε > 0, ∀ᶠ s in atTop, ∀ u u' : M,
      IsNearPair v₁ v₂ (r s - s) (r s + s) ε u.1 → IsNearPair v₁ v₂ (r s - s) (r s + s) ε u'.1 →
      P s u.1 → P s u'.1 → u = u') :
    ∃ L, IsEnd (brokenNhd (timed M) (v₁.prodMk h₁) (v₂.prodMk h₂)) L := by
  refine exists_isEnd_of_clocks translate_mem_timed hne₁ hne₂ (Prod.ext hjoin hjoin') hG₁ hG₂
    (fun ε hε => ?_) ?_
  · filter_upwards [hheight ε hε, hfamily ε hε] with s hs ⟨u, hu, hP⟩
    obtain ⟨e₁, e₂⟩ := (hnorm s (r s) u.1).2 ⟨rfl, hP⟩
    refine ⟨⟨_, r s, u.1, u.2, rfl⟩, ?_, e₁, e₂⟩
    convert (isNearPair_prodMk.2 ⟨hu, hs⟩).translate (r s) using 1 <;> ring
  · obtain ⟨ε, hε, hev⟩ := hunique
    refine ⟨ε, hε, ?_⟩
    filter_upwards [hev] with s hs
    rintro ⟨_, τ, u, hu, rfl⟩ ⟨_, τ', u', hu', rfl⟩ hn hn' e₁ e₂ e₁' e₂'
    obtain ⟨rfl, hP⟩ := (hnorm s τ u).1 ⟨e₁, e₂⟩
    obtain ⟨rfl, hP'⟩ := (hnorm s τ' u').1 ⟨e₁', e₂'⟩
    have key : ∀ u : C(closedBall (0 : ℂ) 1, X),
        IsNearPair (v₁.prodMk h₁) (v₂.prodMk h₂) (-s) s ε (translate (r s) (u.prodMk clock)) →
          IsNearPair v₁ v₂ (r s - s) (r s + s) ε u := fun u h => by
      have h' := h.translate (-r s)
      rw [translate_translate, add_neg_cancel, translate_zero] at h'
      convert (isNearPair_prodMk.1 h').1 using 1 <;> ring
    have h := hs ⟨u, hu⟩ ⟨u', hu'⟩ (key u hn) (key u' hn') hP hP'
    simp only [Subtype.mk.injEq] at h
    subst h
    rfl

/-- Far down the clock is nearly zero, far up nearly one. -/
theorem eventually_dist_clock_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in atTop, ∀ (s : I) (t : ℝ), (t ≤ -a → dist (clock (stripPoint (t, s))) 0 ≤ ε) ∧
      (a ≤ t → dist (clock (stripPoint (t, s))) 1 ≤ ε) := by
  obtain ⟨R, hR⟩ := StripPath.exists_forall_mem_bottom
    (clock.continuous.continuousAt (closedBall_mem_nhds (clock bottomPoint) hε))
  obtain ⟨R', hR'⟩ := StripPath.exists_forall_mem_top
    (clock.continuous.continuousAt (closedBall_mem_nhds (clock topPoint) hε))
  rw [clock_bottomPoint] at hR
  rw [clock_topPoint] at hR'
  filter_upwards [eventually_ge_atTop (-R), eventually_ge_atTop R'] with a h h' s t
  exact ⟨fun ht => hR (t, s) (by linarith), fun ht => hR' (t, s) (h'.trans ht)⟩

variable {v w : C(closedBall (0 : ℂ) 1, X)}

/-- **The end at a map below a map of the time**, from a clock of the first.  The set owes for each
large distance one map near the pair on which the clock vanishes, and only one. -/
theorem exists_isEnd_below (hv : ∃ z z', v z ≠ v z') (hjoin : v topPoint = w bottomPoint)
    {G G' : C(ℝ × I, X) → ℝ} (hG : IsClock v G G')
    (hfamily : ∀ ε > 0, ∀ᶠ a in atTop, ∃ u : M, IsNearPair v w (-a) 0 ε u.1 ∧
      G (shiftForm (-a) (arcForm u.1)) = 0)
    (hunique : ∃ ε > 0, ∀ᶠ a in atTop, ∀ u u' : M, IsNearPair v w (-a) 0 ε u.1 →
      IsNearPair v w (-a) 0 ε u'.1 → G (shiftForm (-a) (arcForm u.1)) = 0 →
      G (shiftForm (-a) (arcForm u'.1)) = 0 → u = u') :
    ∃ L, IsEnd (brokenNhd (timed M) (v.prodMk (ContinuousMap.const _ 0)) (w.prodMk clock)) L := by
  have h2 : Tendsto (fun s : ℝ => 2 * s) atTop atTop := tendsto_id.const_mul_atTop two_pos
  have e₁ : ∀ s : ℝ, -s - s = -(2 * s) := fun s => by ring
  refine exists_isEnd_of_normalised (r := fun s => -s)
    (P := fun s u => G (shiftForm (-(2 * s)) (arcForm u)) = 0) ?_
    (exists_ne_of_mem_timed (M := univ) _ ⟨0, w, mem_univ w, translate_zero _⟩) hjoin
    clock_bottomPoint.symm (hG.comp_fst _) (isClock_height w) (fun ε hε => ?_)
    (fun s τ u => ?_) ?_ ?_
  · obtain ⟨z, z', hz⟩ := hv
    exact ⟨z, z', fun h => hz (congrArg Prod.fst h)⟩
  · filter_upwards [eventually_dist_clock_le hε] with a ha s t
    refine ⟨fun ht => (ha s t).1 (by linarith), fun ht => ?_⟩
    rw [neg_add_cancel, sub_zero, dist_self]
    exact hε.le
  · rw [arcForm_translate, shiftForm_shiftForm, shiftForm_shiftForm, and_comm]
    have hzero : height (shiftForm (s + τ) (arcForm (u.prodMk clock))) = 0 ↔ τ = -s :=
      ⟨fun h => by linarith [eq_zero_of_height u h], fun h => by
        rw [h, add_neg_cancel, shiftForm_zero]
        exact (isClock_height u).eq_zero⟩
    rw [hzero]
    refine and_congr_right fun h => ?_
    rw [h, ← sub_eq_add_neg, e₁]
    rfl
  · simp only [e₁, neg_add_cancel]
    exact fun ε hε => h2.eventually (hfamily ε hε)
  · simp only [e₁, neg_add_cancel]
    exact hunique.imp fun ε h => ⟨h.1, h2.eventually h.2⟩

/-- **The end at a map above a map of the time.** -/
theorem exists_isEnd_above (hv : ∃ z z', v z ≠ v z') (hjoin : w topPoint = v bottomPoint)
    {G G' : C(ℝ × I, X) → ℝ} (hG : IsClock v G G')
    (hfamily : ∀ ε > 0, ∀ᶠ a in atTop, ∃ u : M, IsNearPair w v 0 a ε u.1 ∧
      G (shiftForm a (arcForm u.1)) = 0)
    (hunique : ∃ ε > 0, ∀ᶠ a in atTop, ∀ u u' : M, IsNearPair w v 0 a ε u.1 →
      IsNearPair w v 0 a ε u'.1 → G (shiftForm a (arcForm u.1)) = 0 →
      G (shiftForm a (arcForm u'.1)) = 0 → u = u') :
    ∃ L, IsEnd (brokenNhd (timed M) (w.prodMk clock) (v.prodMk (ContinuousMap.const _ 1))) L := by
  have h2 : Tendsto (fun s : ℝ => 2 * s) atTop atTop := tendsto_id.const_mul_atTop two_pos
  have e₁ : ∀ s : ℝ, s + s = 2 * s := fun s => by ring
  refine exists_isEnd_of_normalised (r := fun s => s)
    (P := fun s u => G (shiftForm (2 * s) (arcForm u)) = 0)
    (exists_ne_of_mem_timed (M := univ) _ ⟨0, w, mem_univ w, translate_zero _⟩) ?_ hjoin
    clock_topPoint (isClock_height w) (hG.comp_fst _) (fun ε hε => ?_) (fun s τ u => ?_) ?_ ?_
  · obtain ⟨z, z', hz⟩ := hv
    exact ⟨z, z', fun h => hz (congrArg Prod.fst h)⟩
  · filter_upwards [eventually_dist_clock_le hε] with a ha s t
    refine ⟨fun ht => ?_, fun ht => (ha s t).2 (by linarith)⟩
    rw [sub_self, sub_zero, dist_self]
    exact hε.le
  · rw [arcForm_translate, shiftForm_shiftForm, shiftForm_shiftForm]
    have hzero : height (shiftForm (-s + τ) (arcForm (u.prodMk clock))) = 0 ↔ τ = s :=
      ⟨fun h => by linarith [eq_zero_of_height u h], fun h => by
        rw [h, neg_add_cancel, shiftForm_zero]
        exact (isClock_height u).eq_zero⟩
    rw [hzero]
    refine and_congr_right fun h => ?_
    rw [h, e₁]
    rfl
  · simp only [e₁, sub_self]
    exact fun ε hε => h2.eventually (hfamily ε hε)
  · simp only [e₁, sub_self]
    exact hunique.imp fun ε h => ⟨h.1, h2.eventually h.2⟩

end FloerAnalysis.Orbits
