/-
Domains of a bordered diagram with given corners and chords.
-/
import Canon.Lemmas.BorderedFloer.CountModule.CurveClasses

/-!
# Domains with corners and chords

The index only sees three things of the class of a curve: its multiplicities on the regions, its
corners at the crossings, and its multiplicities near the puncture, which the chords fix.  They
make sense with negative multiplicities too, as curves with a moving boundary have.

## Main definitions

* `BorderedFloer.IsChordDomain`: the domains with given corners and chords.

## Main results

* `BorderedFloer.IsChordDomain.embeddedIndex_add`: the index of a juxtaposition.
* `BorderedFloer.IsChordDomain.isPeriodicDomain_sub`: two of them differ by a periodic domain.
* `BorderedFloer.exists_finite_chordDomains`: finitely many are non-negative off a set, where the
  periodic domains with this property vanish.
-/

open scoped Real
open Set HeegaardFloer

noncomputable section

namespace BorderedFloer

open FloerAnalysis IndexAdditivity

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- The multiplicities `n` are those of a domain from `x` to `y` with the chords `ρs`. -/
structure IsChordDomain (x y : H.Generator) (n : H.Surface → ℤ)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) : Prop where
  /-- They are constant on the regions. -/
  eq_on_regions : ∀ a ∉ H.alphaSet ∪ H.betaSet,
    ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a
  /-- The chords go up. -/
  lt_of_mem : ∀ ρ ∈ ρs, ∀ c ∈ ρ, c.1 < c.2
  /-- At the puncture they count the chords. -/
  eq_chordCount : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioc (-(2 * π)) 0, (∀ p, t ≠ H.angle p) →
    n (H.endChart.symm ((s : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) =
      EastInfinity.chordCount H ρs t
  /-- They have the corners of a domain from `x` to `y`. -/
  corners : HasCornerJumps n x y

variable {H} {x y w : H.Generator} {n n' : H.Surface → ℤ}
  {ρs σs : List (Finset (Fin (4 * k) × Fin (4 * k)))}

namespace IsChordDomain

/-- **The index of a juxtaposition.** -/
theorem embeddedIndex_add (h : IsChordDomain H x w n ρs) (h' : IsChordDomain H w y n' σs) :
    H.embeddedIndex x y (n + n') (ρs ++ σs) =
      H.embeddedIndex x w n ρs + H.embeddedIndex w y n' σs :=
  embeddedIndex_add_of_jumps h.eq_on_regions h'.eq_on_regions h.lt_of_mem h'.lt_of_mem
    h.eq_chordCount h'.eq_chordCount h.corners h'.corners

/-- Near the puncture the chords fix the multiplicities. -/
theorem eq_of_mem_endChart (h : IsChordDomain H x y n ρs) (h' : IsChordDomain H x y n' ρs)
    {a : H.Surface} (ha : a ∈ H.endChart.source \ H.alphaSet) : n' a = n a := by
  obtain ⟨s, t, hs, ht, rfl, hoff⟩ :=
    EastInfinity.exists_polar ha.1 fun e => ha.2 (e ▸ Or.inl (Or.inl rfl))
  rw [h.eq_chordCount s hs t ht (hoff ha.2), h'.eq_chordCount s hs t ht (hoff ha.2)]

/-- **Two domains with the same corners and chords differ by a periodic domain.** -/
theorem isPeriodicDomain_sub (h : IsChordDomain H x y n ρs) (h' : IsChordDomain H x y n' ρs) :
    H.IsPeriodicDomain (n' - n) := by
  have hconst : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, (n' - n) b = (n' - n) a :=
    fun a ha b hb => by simp [h.eq_on_regions a ha b hb, h'.eq_on_regions a ha b hb]
  refine ⟨fun a ha b hb => hconst a ha.2 b (by rwa [← compl_eq_univ_sdiff] at hb),
    fun a ha => sub_eq_zero.2
      (h.eq_of_mem_endChart h' (DomainFiniteness.baseRay_subset H ha)), fun p hp c hc q hq => ?_⟩
  obtain ⟨Ψ, hΨ, hax, he⟩ := h.corners p hp
  obtain ⟨Ψ', hΨ', hax', he'⟩ := h'.corners p hp
  rw [← CornerChart.alternatingSum_eq_of_isStraightening h'.eq_on_regions one_ne_zero one_ne_zero
    hΨ hΨ' hax hax'] at he'
  have h0 : CornerChart.alternatingSum (n' - n) (CornerChart.onUniv Ψ) = 0 := by
    simp only [CornerChart.alternatingSum, Pi.sub_apply] at he he' ⊢
    linarith
  have hc0 : CornerChart.alternatingSum (n' - n) c = 0 := by
    rcases CornerChart.alternatingSum_eq_or_neg hconst hc
      (CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax) with e | e <;>
    simp [e, h0]
  have hsum : ∀ f : ZMod 4 → ℤ, ∑ i, (-1) ^ i.val * f i = f 0 - f 1 + f 2 - f 3 := fun f => by
    rw [show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    simp only [show (0 : ZMod 4).val = 0 from rfl, show (1 : ZMod 4).val = 1 from rfl,
      show (2 : ZMod 4).val = 2 from rfl, show (3 : ZMod 4).val = 3 from rfl]
    ring
  rw [← hc0, hsum fun i => (n' - n) (q i)]
  have hq' : ∀ i, (n' - n) (q i) = (n' - n) (quadrantPoint c i) := fun i => by
    obtain ⟨z, hz, hzq⟩ := hq i
    rw [← hzq]
    exact CornerChart.apply_eq_quadrantPoint hconst hc hz
  simp only [hq', CornerChart.alternatingSum]

end IsChordDomain

/-- **Finitely many domains.**  If the periodic domains that vanish near the puncture and are
non-negative off a set vanish, the domains with given corners and chords that are non-negative off
this set are finitely many up to their values on the curves. -/
theorem exists_finite_chordDomains {K : Set H.Surface}
    (hadm : ∀ f, H.IsPeriodicDomain f → (∀ a ∈ H.endChart.source \ H.alphaSet, f a = 0) →
      (∀ a ∉ H.alphaSet ∪ H.betaSet ∪ K, 0 ≤ f a) → ∀ a ∉ H.alphaSet ∪ H.betaSet, f a = 0)
    {𝒟 : Set (H.Surface → ℤ)} (h𝒟 : ∀ n ∈ 𝒟, IsChordDomain H x y n ρs)
    (hpos : ∀ n ∈ 𝒟, ∀ a ∉ H.alphaSet ∪ H.betaSet ∪ K, 0 ≤ n a) :
    ∃ s ⊆ 𝒟, s.Finite ∧ ∀ n ∈ 𝒟, ∃ n' ∈ s, EqOn n n' (H.alphaSet ∪ H.betaSet)ᶜ := by
  obtain ⟨B, hBfin, -, hB⟩ := DomainFiniteness.exists_finite_meetsEveryRegion H
  set C := H.alphaSet ∪ H.betaSet
  obtain ⟨B', hB'fin, hB'off, hB'⟩ : ∃ B' : Set H.Surface, B'.Finite ∧ Disjoint B' (C ∪ K) ∧
      ∀ a ∉ C ∪ K, ∃ z ∈ B', z ∈ connectedComponentIn Cᶜ a := by
    choose! g hg using fun z (hz : (connectedComponentIn Cᶜ z \ K).Nonempty) => hz
    refine ⟨g '' {z ∈ B | (connectedComponentIn Cᶜ z \ K).Nonempty},
      (hBfin.subset (sep_subset _ _)).image g, ?_, fun a ha => ?_⟩
    · rw [disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ h
      exact h.elim (connectedComponentIn_subset _ _ (hg z hz.2).1) (hg z hz.2).2
    · obtain ⟨z, hz, hza⟩ := hB a fun h => ha (.inl h)
      have he := connectedComponentIn_eq hza
      have hne : (connectedComponentIn Cᶜ z \ K).Nonempty :=
        ⟨a, he ▸ mem_connectedComponentIn fun h => ha (.inl h), fun h => ha (.inr h)⟩
      exact ⟨g z, ⟨z, ⟨hz, hne⟩, rfl⟩, he ▸ (hg z hne).1⟩
  have : Finite B' := hB'fin.to_subtype
  let res : (H.Surface → ℤ) →+ (B' → ℤ) := AddMonoidHom.mk' (fun f z => f z) fun _ _ => rfl
  set Q : AddSubgroup (H.Surface → ℤ) :=
    FloerAnalysis.periodicDomains univ H.alphaSet H.betaSet (H.endChart.source \ H.alphaSet)
  have hQ : ∀ f ∈ Q, 0 ≤ res f → ∀ a ∉ C, f a = 0 := by
    intro f hf h0
    have hf' := FloerAnalysis.mem_periodicDomains.1 hf
    refine hadm f ⟨hf'.1, fun y hy => hf'.2.1 y (DomainFiniteness.baseRay_subset H hy), hf'.2.2⟩
      hf'.2.1 fun a ha => ?_
    obtain ⟨z, hz, hza⟩ := hB' a ha
    rw [← hf'.1 a ⟨mem_univ _, fun h => ha (.inl h)⟩ z (by rwa [← compl_eq_univ_sdiff])]
    exact h0 ⟨z, hz⟩
  have hsub : ∀ n ∈ 𝒟, ∀ n' ∈ 𝒟, n' - n ∈ Q := fun n hn n' hn' => by
    have h := (h𝒟 n hn).isPeriodicDomain_sub (h𝒟 n' hn')
    exact FloerAnalysis.mem_periodicDomains.2
      ⟨h.1, fun a ha => sub_eq_zero.2 ((h𝒟 n hn).eq_of_mem_endChart (h𝒟 n' hn') ha), h.2.2⟩
  have hfin : (res '' 𝒟).Finite := by
    refine FloerAnalysis.finite_of_sub_mem_of_bounded_below (P := Q.map res) ?_ 0 ?_ ?_
    · rintro _ ⟨f, hf, rfl⟩ h0
      exact funext fun z => hQ f hf h0 z fun h => disjoint_left.1 hB'off z.2 (.inl h)
    · rintro _ ⟨n, hn, rfl⟩ z
      exact hpos n hn z fun h => disjoint_left.1 hB'off z.2 h
    · rintro _ ⟨n, hn, rfl⟩ _ ⟨n', hn', rfl⟩
      exact ⟨n' - n, hsub n hn n' hn', map_sub res _ _⟩
  choose! g hg hgeq using fun D (hD : D ∈ res '' 𝒟) => hD
  refine ⟨g '' (res '' 𝒟), ?_, hfin.image g, fun n hn => ⟨_, mem_image_of_mem g
    (mem_image_of_mem res hn), fun a ha => ?_⟩⟩
  · rintro _ ⟨D, hD, rfl⟩
    exact hg D hD
  have hn' := mem_image_of_mem res hn
  have h := hQ _ (hsub _ (hg _ hn') n hn) (by rw [map_sub, hgeq _ hn', sub_self]) a ha
  exact sub_eq_zero.1 h

end BorderedFloer
