/-
Standard bases with a gappy vector and no tight one.
-/
import Canon.Lemmas.Greene.Gappy.Above
import Canon.Lemmas.Greene.Gappy.Bridge

/-!
# Standard bases with a gappy vector and no tight one

Section 7 of Greene's paper on the lens space realisation problem: if the lattice orthogonal to a
changemaker is a linear lattice, and its standard basis has a gappy and no tight vector, then the
basis is one of the families of `Gappy.IsGappyShape`.

## Main statements

* `Greene.Gappy.IsGapped.isGappyShape`: Proposition 7.5.
* `Greene.Gappy.exists_isGappyShape`: the same for the supports of a standard basis.
-/

namespace Greene.Gappy

open Finset
open JustRight (Big SmallBelow)
open IsUnbreakableGraph (adj_gap)

namespace IsGapped

variable {supp : ℕ → Finset ℕ} {low : ℕ → ℕ} {g k j n : ℕ} (h : IsGapped supp low g k j n)
include h

/-- Only vectors of norm two between `k + 1` and `g` leave no room after `g` for a vector
supported from `g - 1`. -/
theorem false_of_small_between (hjk : j = k + 2) (hgn : g + 1 ≤ n) (hl : low (g + 1) + 1 = g)
    (hlight : ∀ i, k + 1 < i → i < g → low i + 1 = i) : False := by
  obtain ⟨hgn', hk, hkj, hjg⟩ := h.bounds
  have hjs := hlight j (by omega) hjg
  refine h.graph.no_heavy_run j (g - 1) (k + 1) g (g + 1) (by omega) (by omega) (by omega)
    (fun x hx hxg => ?_) (by omega) (by omega) (by omega)
    ⟨by omega, by omega, h.heavy_succ, j, le_rfl, by omega,
      ((h.adj_iff_below (by omega) (by omega) (by omega) hjg).2
        (JustRight.adj_of_lt (by omega) (Or.inl (by omega)))).symm⟩
    ⟨by omega, hgn', h.heavy_gap, j, le_rfl, by omega, (adj_iff_of_lt hjg).2 ?_⟩
    ⟨by omega, hgn, (h.heavy_iff (by omega) hgn (by omega)).2 (h.big_succ_gap hgn), g - 1,
      by omega, le_rfl, ?_⟩
  · rw [(h.eq_Ico_below x (by omega) (by omega)).2, Nat.card_Ico]
    have := hlight x (by omega) (by omega)
    omega
  · rw [h.pairing_gap (by omega) hjg, if_neg (by omega), if_pos (by omega)]
    omega
  · have := h.adj_low_above (m := g + 1) (by omega) hgn (by
      show 1 ≤ low (g + 1)
      omega)
    rwa [show low (g + 1) = g - 1 by omega] at this

/-- After the forms with `k = s` no vector is supported from `k + 1` next to `v_g`. -/
theorem false_of_big_left (hkb : Big low k) (hgn : g + 1 ≤ n) (hgj : g = j + 1)
    (hl : low (g + 1) = k + 1) (hjk : j = k + 2) : False := by
  obtain ⟨hgn', hk, hkj, hjg⟩ := h.bounds
  have hp : pairing supp g (g + 1) = 0 := by
    rw [h.pairing_gap_above (m := g + 1) (by omega) hgn, if_neg (by omega), if_pos (by omega)]
    omega
  have := h.smallBelow_succ (m := g + 1) (by omega) hgn hl hp k hk (by omega)
  simp only [Big] at hkb
  omega

/-- After the form with `k = 1`, `j = 3` of Lemma 7.3, `v_g` is not followed by a vector supported
from `2`: the claw at `v_2`. -/
theorem false_of_baseShape₂ (hs : IsBaseShape₂ low g k j) (hgn : g + 1 ≤ n) (hgj : g = j + 1)
    (hl : low (g + 1) = 2) : False := by
  obtain ⟨rfl, rfl, h1, h2, h3, -⟩ := hs
  subst hgj
  obtain ⟨hgn', -, -, -⟩ := h.bounds
  have hp : pairing supp (3 + 1) (3 + 1 + 1) = 0 := by
    rw [h.pairing_gap_above (by omega) hgn, if_neg (by omega), if_pos (by omega)]
    omega
  rcases h.graph.no_claw 2 3 (3 + 1) (3 + 1 + 1) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ⟨by omega, hgn'⟩ ⟨by omega, hgn⟩ (by omega) (by omega) (by omega)
      ((h.adj_iff_below (by omega) (by omega) (by omega) (by omega)).2
        (JustRight.adj_of_lt (by omega) (Or.inr ⟨by omega, by omega⟩)))
      (adj_gap h.oneGap h.heavy_succ).2.symm
      (hl ▸ h.adj_low_above (by omega) hgn (by omega)) with e | e | e
  · refine (adj_iff_of_lt (by omega)).1 e ?_
    rw [h.pairing_gap (by omega) (by omega), if_pos (by omega), if_pos (by omega)]
    omega
  · refine (adj_iff_of_lt (by omega)).1 e ?_
    rw [h.pairing_of_ne (by omega) (by omega) hgn (by omega) (by omega), if_pos (by omega)]
    omega
  · exact (adj_iff_of_lt (by omega)).1 e hp

/-- **Greene, Proposition 7.5**, with the two families missing in print. -/
theorem isGappyShape : IsGappyShape low g k j n := by
  obtain ⟨hgn, hk, hkj, hjg⟩ := h.bounds
  rcases hgn.eq_or_lt with hgeq | hlt
  · rcases h.shape_below with s | s | s | s | s | s | s | s
    · exact Or.inl ⟨hgeq, s⟩
    all_goals exact Or.inr (Or.inl ⟨by simp [s], Or.inl hgeq⟩)
  have htail : SmallBetween low (g + 2) (n + 1) := fun i hi hin =>
    h.small_above i hi (by omega)
  rcases h.low_succ_gap_cases hlt with hl | ⟨hgj, hjk, hjs, hsb, hl⟩ | ⟨hgj, hjb, hlk, hl⟩
  · have hT : HasShortTail low g n := Or.inr ⟨hlt, hl, htail⟩
    rcases h.shape_below with s | s | s | s | s | s | s | s
    · obtain ⟨s, -, -, hj, -, -, -, -, hlight⟩ := s
      exact (h.false_of_small_between hj hlt hl fun i hi hig => hlight i (by omega) hig).elim
    all_goals exact Or.inr (Or.inl ⟨by simp [s], hT⟩)
  · have h0 := h.low_succ_of_smallBelow hsb
    have hlj : low (k + 1 + 1) = k + 1 := by
      rw [show k + 1 + 1 = j by omega]
      omega
    rcases hl with hl | hl
    · exact Or.inr (Or.inr (Or.inl ⟨k + 1, by omega, rfl, by omega, by omega, hlt, hsb, h0, hlj,
        by omega, htail⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k + 1, by omega, rfl, by omega, by omega, hlt, hsb,
        h0, hlj, hl, htail⟩)))
  · simp only [Big] at hjb
    rcases h.shape_below with
      ⟨s, -, -, hj, -, -, -, -, hlight⟩ | ⟨s, -, hk', hj, -, -, -, hjs, -, -⟩ |
      ⟨s, hs2, rfl, hj, -, hlow, -, -, -⟩ | ⟨-, hj, -⟩ | ⟨e1, e2, e3, e4, e5, -⟩ |
      ⟨s, hs2, rfl, hj, -, hlow, -, -, -⟩ | hs | ⟨s, -, hk', hj, -, -, -, hjs, -, -⟩
    · have := hlight j (by omega) hjg
      omega
    · rw [← hj] at hjs
      omega
    · exact (h.false_of_big_left (by simp only [Big]; omega) hlt hgj (by omega) (by omega)).elim
    · omega
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e1, hgj, hlt, e2, e3, e4, e5, by omega, htail⟩)))
    · exact (h.false_of_big_left (by simp only [Big]; omega) hlt hgj (by omega) (by omega)).elim
    · have := hs.2.1
      exact (h.false_of_baseShape₂ hs hlt hgj (by omega)).elim
    · rw [← hj] at hjs
      omega

end IsGapped

variable {n : ℕ} {σ : Fin (n + 1) → ℤ}

/-- **Greene, Section 7.** The supports of a standard basis with a gappy and no tight vector of a
changemaker with linear orthogonal lattice form one of the families of `IsGappyShape`. -/
theorem exists_isGappyShape (M : LinearModel σ) (h : IsChangemaker σ)
    (hnt : ∀ x : Idx n, ¬ IsTightAt σ x) (hex : ∃ x, x ≤ n ∧ IsGappyAt (supports σ) x) :
    ∃ g k j, HasOneGap (supports σ) (firstSupport (supports σ)) g k j n ∧
      IsGappyShape (firstSupport (supports σ)) g k j n := by
  have hG := isUnbreakableGraph M h hnt
  obtain ⟨g, k, j, hone, hheavy, hsep⟩ := hG.exists_hasOneGap hex
  exact ⟨g, k, j, hone, IsGapped.isGappyShape ⟨hG, hone, hheavy, hsep⟩⟩

end Greene.Gappy
