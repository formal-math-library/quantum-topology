/-
The limits of the orbits.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Ends.Compactify

/-!
# Orbits on a manifold with standard ends

The orbits of a standard pseudo-gradient of a tame Morse function come from a zero or from the
lower end and go to a zero or to the upper end.  So an orbit crosses a standard cut exactly if
its limits which are zeros lie on the two sides of the cut in that order.

## Main results

* `HandleCalculus.Ends.IsGradient.forward_limit`, `backward_limit`: the alternatives;
* `HandleCalculus.Ends.IsGradient.mem_crossed_iff`: which orbits cross a cut.
-/

noncomputable section

open Set Filter Function Real Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus

namespace Ends

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {E : Ends n M} {f h : M → ℝ}
  {X : M → EuclideanSpace ℝ (Fin n)} {φ : ℝ → M → M}

/-- A map along which a tame function tends to `+∞` tends to the upper end. -/
theorem IsTame.tendsto_top_of (hf : E.IsTame f) (hc : Continuous f) {α : Type*} {u : α → M}
    {l : Filter α} (h : Tendsto (fun a => f (u a)) l atTop) : Tendsto u l E.top := by
  have hu := Completion.tendsto_cocompact_of_atTop hc h
  refine tendsto_inf.2 ⟨hu, tendsto_principal.2 ?_⟩
  filter_upwards [hu.eventually (E.tendsto_abs.eventually_gt_atTop 0),
    hu.eventually (eventually_inf_principal.1 (hf.tendsto_bot.eventually_lt_atBot 0)),
    h.eventually_gt_atTop 0] with a h0 hb ha
  exact (abs_pos.1 h0).lt_or_gt.resolve_left fun hlt => (hb hlt).not_gt ha

/-- A map along which a tame function tends to `-∞` tends to the lower end. -/
theorem IsTame.tendsto_bot_of (hf : E.IsTame f) (hc : Continuous f) {α : Type*} {u : α → M}
    {l : Filter α} (h : Tendsto (fun a => f (u a)) l atBot) : Tendsto u l E.bot := by
  have hu := Completion.tendsto_cocompact_of_atBot hc h
  refine tendsto_inf.2 ⟨hu, tendsto_principal.2 ?_⟩
  filter_upwards [hu.eventually (E.tendsto_abs.eventually_gt_atTop 0),
    hu.eventually (eventually_inf_principal.1 (hf.tendsto_top.eventually_gt_atTop 0)),
    h.eventually_lt_atBot 0] with a h0 ht ha
  exact (abs_pos.1 h0).lt_or_gt.resolve_right fun hgt => (ht hgt).not_gt ha

namespace IsGradient

variable [T2Space M] (hX : E.IsGradient f X) (hf : E.IsMorse f) (hφ : IsFlowOf φ X)
include hX hf hφ

open Completion in
/-- An orbit tends to a zero or to the upper end. -/
theorem forward_limit (x : M) :
    (∃ b, X b = 0 ∧ Tendsto (fun t => φ t x) atTop (𝓝 b)) ∨
      Tendsto (fun t => φ t x) atTop E.top := by
  have := Manifold.locallyCompact_of_finiteDimensional (I := 𝓡 n) (M := M)
  have := compactSpace (f := f) hf.isMorse.1.continuous hf.isTame.tendsto_abs
  have hψ := hX.isLyapunovFlow hf hφ
  obtain ⟨p, hp, hlim⟩ := hψ.exists_tendsto (of f x)
  rcases hp with ⟨b, hb, rfl⟩ | rfl | rfl
  · exact .inl ⟨b, hb, (isOpenEmbedding_of hf.isMorse.1.continuous).isInducing.tendsto_nhds_iff.2
      hlim⟩
  · exact .inr (hf.isTame.tendsto_top_of hf.isMorse.1.continuous
      ((tendsto_upper_iff hf.isMorse.1.continuous).1 hlim))
  · by_cases hx : X x = 0
    · exact .inl ⟨x, hx, by
        simp [hφ.eq_self_of_field_eq_zero hX.pseudo.contMDiff_field hx]⟩
    have := hψ.height_lt (y := of f x) (by
      rintro (⟨b, hb, e⟩ | e | e)
      exacts [hx (of_injective e ▸ hb), (of_ne x).1 e, (of_ne x).2 e]) hlim
    exact absurd (this : arctan (f x) < -(π / 2)) (neg_pi_div_two_lt_arctan _).not_gt

open Completion in
/-- An orbit comes from a zero or from the lower end. -/
theorem backward_limit (x : M) :
    (∃ a, X a = 0 ∧ Tendsto (fun t => φ t x) atBot (𝓝 a)) ∨
      Tendsto (fun t => φ t x) atBot E.bot := by
  have := Manifold.locallyCompact_of_finiteDimensional (I := 𝓡 n) (M := M)
  have := compactSpace (f := f) hf.isMorse.1.continuous hf.isTame.tendsto_abs
  have hψ := hX.isLyapunovFlow hf hφ
  obtain ⟨p, hp, hrev⟩ := hψ.reverse.exists_tendsto (of f x)
  have hlim : Tendsto (fun t => of f (φ t x)) atBot (𝓝 p) := by
    simpa [comp_def] using hrev.comp tendsto_neg_atBot_atTop
  rcases hp with ⟨a, ha, rfl⟩ | rfl | rfl
  · exact .inl ⟨a, ha, (isOpenEmbedding_of hf.isMorse.1.continuous).isInducing.tendsto_nhds_iff.2
      hlim⟩
  · by_cases hx : X x = 0
    · exact .inl ⟨x, hx, by
        simp [hφ.eq_self_of_field_eq_zero hX.pseudo.contMDiff_field hx]⟩
    have := hψ.reverse.height_lt (y := of f x) (by
      rintro (⟨a, ha, e⟩ | e | e)
      exacts [hx (of_injective e ▸ ha), (of_ne x).1 e, (of_ne x).2 e]) hrev
    exact absurd (neg_lt_neg_iff.1 this : π / 2 < arctan (f x)) (arctan_lt_pi_div_two _).not_gt
  · exact .inr (hf.isTame.tendsto_bot_of hf.isMorse.1.continuous
      ((tendsto_lower_iff hf.isMorse.1.continuous).1 hlim))

/-- An orbit crosses a standard cut exactly if a zero it comes from is below and a zero it goes
to is above. -/
theorem mem_crossed_iff (hh : IsFlowCut X h) (hs : E.IsStdCut h) (x : M) :
    x ∈ IsFlowCut.crossed φ h ↔
      (∀ a, X a = 0 → Tendsto (fun t => φ t x) atBot (𝓝 a) → h a < 0) ∧
        ∀ b, X b = 0 → Tendsto (fun t => φ t x) atTop (𝓝 b) → 0 < h b := by
  have hc := hh.contMDiff.continuous
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨fun a ha hta => (hh.ne_zero_of_field_eq_zero ha).lt_or_gt.resolve_right fun hpos => ?_,
      fun b hb htb => (hh.ne_zero_of_field_eq_zero hb).lt_or_gt.resolve_left fun hneg => ?_⟩
    · obtain ⟨s, hs, hst⟩ := ((((hc.tendsto a).comp hta).eventually
        (eventually_gt_nhds hpos)).and (eventually_lt_atBot t)).exists
      have := hh.pos_of_lt hφ (le_of_lt hs) hst
      linarith
    · obtain ⟨s, hs, hts⟩ := ((((hc.tendsto b).comp htb).eventually
        (eventually_lt_nhds hneg)).and (eventually_gt_atTop t)).exists
      have := hh.pos_of_lt hφ ht.ge hts
      simp only [comp_apply] at hs
      linarith
  · rintro ⟨hA, hB⟩
    obtain ⟨s, hs₀⟩ : ∃ s, h (φ s x) < 0 := by
      rcases hX.backward_limit hf hφ x with ⟨a, ha, hta⟩ | htb
      · exact (((hc.tendsto a).comp hta).eventually (eventually_lt_nhds (hA a ha hta))).exists
      · exact (htb.eventually hs.neg).exists
    obtain ⟨t, ht₀⟩ : ∃ t, 0 < h (φ t x) := by
      rcases hX.forward_limit hf hφ x with ⟨b, hb, htb⟩ | htb
      · exact (((hc.tendsto b).comp htb).eventually (eventually_gt_nhds (hB b hb htb))).exists
      · exact (htb.eventually hs.pos).exists
    exact intermediate_value_univ s t
      (hc.comp (hφ.continuous.comp (continuous_id.prodMk continuous_const))) ⟨hs₀.le, ht₀.le⟩

/-- Standard cuts dividing the zeros in the same way are crossed by the same orbits. -/
theorem crossed_eq {h' : M → ℝ} (hh : IsFlowCut X h) (hs : E.IsStdCut h) (hh' : IsFlowCut X h')
    (hs' : E.IsStdCut h') (hz : ∀ p, X p = 0 → (h p < 0 ↔ h' p < 0)) :
    IsFlowCut.crossed φ h = IsFlowCut.crossed φ h' := by
  have hpos : ∀ p, X p = 0 → (0 < h p ↔ 0 < h' p) := fun p hp => by
    rw [← not_iff_not, not_lt, not_lt, (hh.ne_zero_of_field_eq_zero hp).le_iff_lt,
      (hh'.ne_zero_of_field_eq_zero hp).le_iff_lt, hz p hp]
  ext x
  rw [hX.mem_crossed_iff hf hφ hh hs, hX.mem_crossed_iff hf hφ hh' hs']
  exact and_congr (forall₂_congr fun a ha => imp_congr_right fun _ => hz a ha)
    (forall₂_congr fun b hb => imp_congr_right fun _ => hpos b hb)

end IsGradient

end Ends

end HandleCalculus

end
