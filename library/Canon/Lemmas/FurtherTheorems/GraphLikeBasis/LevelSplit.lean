/-
Flat framings at several levels: the part at level zero and the closed bands at the other levels.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ClosedVector
import Canon.Lemmas.Skein.BandAnnulus
import Canon.Lemmas.Skein.Relative.Directed

/-!
# Splitting a flat framing by levels

A relative framed link of a thickened surface which lies at finitely many levels and has its framed
points at level zero is a relative framed link at level zero together with closed bands at the other
levels, each of which lies at one level.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_level_split`.
-/

open scoped Manifold ContDiff
open Set Skein

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- **Splitting by levels.**  Let a relative framed link `L` of a thickened surface, with the middle
lines `K`, lie at level zero and at finitely many other levels, its framed points being at level
zero.  Then the part of `L` at level zero is a relative framed link, framing the part of `K` at
level zero, and the rest of `L` consists of closed bands, each at one of the other levels, whose
middle lines are the rest of `K`. -/
theorem exists_level_split {N : Set (F × ℝ)} {S : Set ℝ} (hS : S.Finite)
    {k : ℕ} {ξ : Fin k → ℝ → F × ℝ} (hξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, (ξ i t).2 = 0)
    {L K : Set (F × ℝ)} (h : Directed.IsRelFramingOf ((𝓡 2).prod 𝓘(ℝ, ℝ)) N ξ L K)
    (hL : L ⊆ univ ×ˢ insert 0 S) :
    ∃ (r : ℕ) (c : Fin r → ℝ × ℝ → F × ℝ), IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) c ∧
      (∀ i s t, |t| ≤ 1 → c i (s, t) ∈ interior N) ∧
      (∀ i, ∃ l ∈ S, ∀ s t, |t| ≤ 1 → (c i (s, t)).2 = l) ∧
      L ∩ {q | q.2 ≠ 0} = bandSet c ∧ K ∩ {q | q.2 ≠ 0} = {x | ∃ i s, c i (s, 0) = x} ∧
      Directed.IsRelFramingOf ((𝓡 2).prod 𝓘(ℝ, ℝ)) N ξ (L ∩ univ ×ˢ {0}) (K ∩ univ ×ˢ {0}) := by
  obtain ⟨-, n, m, b, a, hp, rfl, rfl⟩ := h
  have hfin : (insert 0 S).Finite := hS.insert 0
  -- the closed bands and the rectangles are at one level each
  obtain ⟨h, hh, hb⟩ := exists_levels (fun i => (hp.1.1 i).continuous) hfin
    (subset_union_left.trans hL)
  have ha : ∀ j, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, (a j q).2 = 0 := by
    intro j q hq
    have h0R : ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by norm_num
    obtain ⟨i, i', hi⟩ := hp.2.2.2.2.2.2.2.1 j
    have h1 : (a j (0, 0)).2 = 0 := by
      rw [(hi 0 (by norm_num)).1]
      exact hξ i _ (by norm_num)
    rw [← h1]
    exact (isPreconnected_Icc.prod isPreconnected_Icc).constant_of_mapsTo hfin.isDiscrete
      (f := fun q => (a j q).2) (continuous_snd.comp_continuousOn (hp.2.2.1 j).continuousOn)
      (fun q hq => (hL (Or.inr ⟨j, q.1, q.2, hq.1.1, hq.1.2, abs_le.2 hq.2, rfl⟩)).2) hq h0R
  -- the two kinds of closed bands
  let e : Fin (Fintype.card {i // h i ≠ 0}) ≃ {i // h i ≠ 0} := (Fintype.equivFin _).symm
  let e' : Fin (Fintype.card {i // h i = 0}) ≃ {i // h i = 0} := (Fintype.equivFin _).symm
  have hp' : IsRelLinkParam ((𝓡 2).prod 𝓘(ℝ, ℝ)) N ξ (fun i => b (e' i)) a :=
    ⟨hp.1.reindex (Subtype.val_injective.comp e'.injective), fun i => hp.2.1 (e' i), hp.2.2.1,
      hp.2.2.2.1, hp.2.2.2.2.1, fun i => hp.2.2.2.2.2.1 (e' i), hp.2.2.2.2.2.2⟩
  have hL0 : (bandSet b ∪ arcSet a) ∩ univ ×ˢ {0} = bandSet (fun i => b (e' i)) ∪ arcSet a := by
    ext x
    constructor
    · rintro ⟨⟨i, s, t, ht, rfl⟩ | hx, -, hx0⟩
      · exact Or.inl ⟨e'.symm ⟨i, (hb i s t ht).symm.trans hx0⟩, s, t, ht, by simp⟩
      · exact Or.inr hx
    · rintro (⟨i, s, t, ht, rfl⟩ | ⟨j, s, t, hs0, hs1, ht, rfl⟩)
      · exact ⟨Or.inl ⟨_, s, t, ht, rfl⟩, mem_univ _, (hb _ s t ht).trans (e' i).2⟩
      · exact ⟨Or.inr ⟨j, s, t, hs0, hs1, ht, rfl⟩, mem_univ _,
          ha j (s, t) ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩⟩
  refine ⟨_, fun i => b (e i), hp.1.reindex (Subtype.val_injective.comp e.injective),
    fun i => hp.2.1 (e i), fun i => ⟨h (e i), (hh (e i)).resolve_left (e i).2, hb (e i)⟩, ?_, ?_,
    ⟨_, _, _, _, hp', hL0⟩, _, _, _, _, hp', hL0, ?_⟩
  · ext x
    constructor
    · rintro ⟨⟨i, s, t, ht, rfl⟩ | ⟨j, s, t, hs0, hs1, ht, rfl⟩, hx0⟩
      · exact ⟨e.symm ⟨i, fun h => hx0 ((hb i s t ht).trans h)⟩, s, t, ht, by simp⟩
      · exact absurd (ha j (s, t) ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩) hx0
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨Or.inl ⟨_, s, t, ht, rfl⟩, fun hx => (e i).2 ((hb _ s t ht).symm.trans hx)⟩
  · ext x
    constructor
    · rintro ⟨⟨i, s, rfl⟩ | ⟨j, s, hs0, hs1, rfl⟩, hx0⟩
      · exact ⟨e.symm ⟨i, fun h => hx0 ((hb i s 0 (by simp)).trans h)⟩, s, by simp⟩
      · exact absurd (ha j (s, 0) ⟨⟨hs0, hs1⟩, by norm_num⟩) hx0
    · rintro ⟨i, s, rfl⟩
      exact ⟨Or.inl ⟨_, s, rfl⟩, fun hx => (e i).2 ((hb _ s 0 (by simp)).symm.trans hx)⟩
  · ext x
    constructor
    · rintro ⟨⟨i, s, rfl⟩ | hx, -, hx0⟩
      · exact Or.inl ⟨e'.symm ⟨i, (hb i s 0 (by simp)).symm.trans hx0⟩, s, by simp⟩
      · exact Or.inr hx
    · rintro (⟨i, s, rfl⟩ | ⟨j, s, hs0, hs1, rfl⟩)
      · exact ⟨Or.inl ⟨_, s, rfl⟩, mem_univ _, (hb _ s 0 (by simp)).trans (e' i).2⟩
      · exact ⟨Or.inr ⟨j, s, hs0, hs1, rfl⟩, mem_univ _, ha j (s, 0) ⟨⟨hs0, hs1⟩, by norm_num⟩⟩

end FurtherTheorems.GraphLikeBasis
