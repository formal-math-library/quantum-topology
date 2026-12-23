/-
The greatest number of one-way Reidemeister moves I and the cuts of a lift.
-/
import Canon.Lemmas.FurtherTheory.RogerYang.Curling.Curl
import Canon.Lemmas.FurtherTheory.RogerYang.Curling.LoopLift
import Canon.Lemmas.Skein.RogerYang.Classical.ArcCurl

/-!
# The greatest number of moves

A curve of a punctured surface and its lift to the upper half-plane have the same curls: a part of
the curve is null-homotopic when the lift comes back to its point.  So the same number of curls can
be taken off both, one after another.

## Main results

* `FurtherTheory.RogerYang.exists_longest_loopCuts`: the moves of a closed curve and of its lift.
* `FurtherTheory.RogerYang.exists_longest_arcCuts`: the moves of an arc and of its lift.
-/

open Set Skein.RogerYang.Classical Teichmuller UpperHalfPlane
open scoped MatrixGroups SetRel

namespace FurtherTheory.RogerYang

section Relation

variable {α β : Type*} {r : SetRel α α} {r' : SetRel β β} {K : α → β → Prop}

/-- If every step of `r` can be followed by a step of `r'`, then so can every sequence of steps. -/
theorem exists_relSeries_of_follow
    (h : ∀ a b a', K a b → a ~[r] a' → ∃ b', b ~[r'] b' ∧ K a' b') (p : RelSeries r) {b : β}
    (hb : K p.head b) : ∃ q : RelSeries r', q.head = b ∧ q.length = p.length := by
  induction p using RelSeries.inductionOn generalizing b with
  | singleton a => exact ⟨RelSeries.singleton r' b, rfl, rfl⟩
  | cons p a hap ih =>
    rw [RelSeries.head_cons] at hb
    obtain ⟨b', hbb', hK⟩ := h _ _ _ hb hap
    obtain ⟨q, hq, hl⟩ := ih hK
    exact ⟨q.cons b (by rwa [hq]), RelSeries.head_cons _ _ _, by
      rw [RelSeries.cons_length, RelSeries.cons_length, hl]⟩

/-- Relations whose steps can be followed by each other have sequences of the same lengths. -/
theorem exists_relSeries_iff_of_follow
    (h : ∀ a b a', K a b → a ~[r] a' → ∃ b', b ~[r'] b' ∧ K a' b')
    (h' : ∀ a b b', K a b → b ~[r'] b' → ∃ a', a ~[r] a' ∧ K a' b') {a : α} {b : β}
    (hab : K a b) (n : ℕ) : (∃ p : RelSeries r, p.head = a ∧ p.length = n) ↔
      ∃ p : RelSeries r', p.head = b ∧ p.length = n := by
  constructor
  · rintro ⟨p, rfl, rfl⟩
    exact exists_relSeries_of_follow h p hab
  · rintro ⟨p, rfl, rfl⟩
    exact exists_relSeries_of_follow (K := fun b a => K a b) (fun _ _ _ => h' _ _ _) p hab

/-- If the number of moves is bounded, the greatest number is attained. -/
theorem exists_length_eq_maxMoves {a : α}
    (hbdd : BddAbove {n | ∃ p : RelSeries r, p.head = a ∧ p.length = n}) :
    ∃ p : RelSeries r, p.head = a ∧ p.length = maxMoves r a ∧
      ∀ q : RelSeries r, q.head = a → q.length ≤ p.length := by
  obtain ⟨p, hp, hn⟩ := Nat.sSup_mem (s := {n | ∃ p : RelSeries r, p.head = a ∧ p.length = n})
    ⟨0, RelSeries.singleton r a, rfl, rfl⟩ hbdd
  exact ⟨p, hp, hn, fun q hq => hn ▸ le_csSup hbdd ⟨q, hq, rfl⟩⟩

end Relation

variable {S Sbar : Type*} [TopologicalSpace S] {ι : S → Sbar} {p : ℍ → S} {k : ℝ → Sbar}
  {c : ℝ → ℍ}

/-- **The moves of a closed curve are the cuts of its lift.** -/
theorem exists_relSeries_loopCurl_iff (hι : Function.Injective ι) (hp : IsCoveringMap p)
    {T : SL(2, ℝ)} (hc : IsCrossingLoop T c) (hk : ∀ u, ι (p (c u)) = k u) (n : ℕ) :
    (∃ p : RelSeries (loopCurl ι), p.head = k ∧ p.length = n) ↔
      ∃ p : RelSeries loopCuts, p.head = c ∧ p.length = n := by
  have key : ∀ {k c}, IsCrossingLoop T c → (∀ u, ι (p (c u)) = k u) → ∀ {s t : ℝ}, s < t →
      (IsNullPart ι k s t ↔ c s = c t) := fun hc hk _ _ hst =>
    exists_nullhomotopic_iff hι hp hst.le hc.continuous.continuousOn fun u _ => hk u
  refine exists_relSeries_iff_of_follow (K := fun k c => IsCrossingLoop T c ∧
    ∀ u, ι (p (c u)) = k u) ?_ ?_ ⟨hc, hk⟩ n
  · rintro k c k' ⟨hc, hk⟩ ⟨s, t, hst, hts, h, e⟩
    obtain rfl : k' = cutLoop k s t := e
    have he := (key hc hk hst).1 h
    exact ⟨cutLoop c s t, ⟨s, t, hst, hts, he, rfl⟩, hc.cut hst hts he, fun u => hk _⟩
  · rintro k c c' ⟨hc, hk⟩ ⟨s, t, hst, hts, he, e⟩
    obtain rfl : c' = cutLoop c s t := e
    exact ⟨cutLoop k s t, ⟨s, t, hst, hts, (key hc hk hst).2 he, rfl⟩, hc.cut hst hts he,
      fun u => hk _⟩

/-- A longest sequence of cuts of the lift of a closed curve. -/
theorem exists_longest_loopCuts (hι : Function.Injective ι) (hp : IsCoveringMap p) {T : SL(2, ℝ)}
    (hc : IsCrossingLoop T c) (hk : ∀ u, ι (p (c u)) = k u)
    (hbdd : BddAbove {n | ∃ p : RelSeries (loopCurl ι), p.head = k ∧ p.length = n}) :
    ∃ q : RelSeries loopCuts, q.head = c ∧ q.length = maxMoves (loopCurl ι) k ∧
      ∀ q' : RelSeries loopCuts, q'.head = c → q'.length ≤ q.length := by
  have h := Set.ext (exists_relSeries_loopCurl_iff hι hp hc hk)
  rw [maxMoves, h]
  exact exists_length_eq_maxMoves (h ▸ hbdd)

/-- **The moves of an arc are the cuts of its lift.** -/
theorem exists_relSeries_arcCurl_iff (hι : Function.Injective ι) (hp : IsCoveringMap p)
    {g₀ g₁ : SL(2, ℝ)} (hc : IsCrossingArc g₀ g₁ c)
    (hk : ∀ u ∈ Ioo (0 : ℝ) 1, ι (p (c u)) = k u) (n : ℕ) :
    (∃ p : RelSeries (arcCurl ι), p.head = k ∧ p.length = n) ↔
      ∃ p : RelSeries arcCuts, p.head = c ∧ p.length = n := by
  have key : ∀ {k c}, IsCrossingArc g₀ g₁ c → (∀ u ∈ Ioo (0 : ℝ) 1, ι (p (c u)) = k u) →
      ∀ {s t : ℝ}, 0 < s → s < t → t < 1 → (IsNullPart ι k s t ↔ c s = c t) :=
    fun hc hk _ _ hs hst ht => by
      have hsub : Icc _ _ ⊆ Ioo (0 : ℝ) 1 := Icc_subset_Ioo hs ht
      exact exists_nullhomotopic_iff hι hp hst.le (hc.continuousOn.mono hsub) fun u hu =>
        hk u (hsub hu)
  refine exists_relSeries_iff_of_follow (K := fun k c => IsCrossingArc g₀ g₁ c ∧
    ∀ u ∈ Ioo (0 : ℝ) 1, ι (p (c u)) = k u) ?_ ?_ ⟨hc, hk⟩ n
  · rintro k c k' ⟨hc, hk⟩ ⟨s, t, hs, hst, ht, h, e⟩
    obtain rfl : k' = cutArc k s t := e
    have he := (key hc hk hs hst ht).1 h
    exact ⟨cutArc c s t, ⟨s, t, hs, hst, ht, he, rfl⟩, hc.cut hs hst ht he, fun u hu =>
      hk _ (cutArcTime_mem_Ioo hs hst ht hu)⟩
  · rintro k c c' ⟨hc, hk⟩ ⟨s, t, hs, hst, ht, he, e⟩
    obtain rfl : c' = cutArc c s t := e
    exact ⟨cutArc k s t, ⟨s, t, hs, hst, ht, (key hc hk hs hst ht).2 he, rfl⟩,
      hc.cut hs hst ht he, fun u hu => hk _ (cutArcTime_mem_Ioo hs hst ht hu)⟩

/-- A longest sequence of cuts of the lift of an arc. -/
theorem exists_longest_arcCuts (hι : Function.Injective ι) (hp : IsCoveringMap p)
    {g₀ g₁ : SL(2, ℝ)} (hc : IsCrossingArc g₀ g₁ c)
    (hk : ∀ u ∈ Ioo (0 : ℝ) 1, ι (p (c u)) = k u)
    (hbdd : BddAbove {n | ∃ p : RelSeries (arcCurl ι), p.head = k ∧ p.length = n}) :
    ∃ q : RelSeries arcCuts, q.head = c ∧ q.length = maxMoves (arcCurl ι) k ∧
      ∀ q' : RelSeries arcCuts, q'.head = c → q'.length ≤ q.length := by
  have h := Set.ext (exists_relSeries_arcCurl_iff hι hp hc hk)
  rw [maxMoves, h]
  exact exists_length_eq_maxMoves (h ▸ hbdd)

end FurtherTheory.RogerYang
