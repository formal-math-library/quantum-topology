/-
Few separated points in sequences of finite sets.
-/
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Topology.EMetricSpace.Basic

/-!
# Few separated points

Sequences of points of a set have limits in a space with a countable base.  Then finite sets of
points that are far from each other have boundedly many members.

## Main results

* `FurtherProofs.InstantonKnot.exists_eventually_card_le`
-/

open Set Filter
open scoped Topology ENNReal

namespace FurtherProofs.InstantonKnot

/-- **There are few separated points** if sequences of points are near each other as soon as their
limits are, and the limits lie in a space with a countable base. -/
theorem exists_eventually_card_le {S Z : Type*} [PseudoEMetricSpace Z] [SecondCountableTopology Z]
    {l : Ultrafilter ℕ} {near : ℕ → S → S → Prop} {C : ℕ → Finset S}
    (hC : ∀ n, (C n : Set S).Pairwise fun x y => ¬near n x y) (Φ : (ℕ → S) → Z) {δ : ℝ≥0∞}
    (hδ : 0 < δ) (h : ∀ x y : ℕ → S, (∀ᶠ n in l, x n ∈ C n) → (∀ᶠ n in l, y n ∈ C n) →
      edist (Φ x) (Φ y) < δ → ∃ᶠ n in l, near n (x n) (y n)) :
    ∃ N : ℕ, ∀ᶠ n in l, (C n).card ≤ N := by
  by_contra! H
  -- the points of `C n` are numbered by the first members of sequences of bits
  have key (n : ℕ) : ∃ g : (ℕ → Bool) → S, ∀ i, 2 ^ i ≤ (C n).card →
      (∀ b, g b ∈ C n) ∧ ∀ b b' : ℕ → Bool, (∃ k < i, b k ≠ b' k) → g b ≠ g b' := by
    rcases (C n).card.eq_zero_or_pos with h0 | h0
    · obtain ⟨k, hk⟩ := (H 0).exists
      obtain ⟨s, -⟩ := Finset.card_pos.1 hk
      exact ⟨fun _ => s, fun i hi => absurd (hi.trans_eq h0) (Nat.two_pow_pos i).not_ge⟩
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (α := Fin (Nat.log 2 (C n).card) → Bool) (β := C n)
        (by simpa using Nat.pow_log_le_self 2 h0.ne')
    refine ⟨fun b => f fun k => b k, fun i hi => ⟨fun b => (f _).2, ?_⟩⟩
    rintro b b' ⟨k, hk, hb⟩ hf
    exact hb (congrFun (f.injective (Subtype.ext hf))
      ⟨k, hk.trans_le (Nat.le_log_of_pow_le one_lt_two hi)⟩)
  choose g hg using key
  have hgC (b : ℕ → Bool) : ∀ᶠ n in l, g n b ∈ C n := by
    filter_upwards [H 0] with n hn
    exact (hg n 0 (by simpa using hn)).1 b
  -- the limits of different sequences are far from each other
  have hd : (univ : Set (ℕ → Bool)).PairwiseDisjoint
      fun b => Metric.eball (Φ fun n => g n b) (δ / 2) := by
    intro b _ b' _ hb
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hb
    refine Metric.eball_disjoint ((ENNReal.add_halves δ).trans_le (not_lt.1 fun h1 => ?_))
    obtain ⟨n, h2, h3⟩ := ((h _ _ (hgC b) (hgC b') h1).and_eventually (H (2 ^ (k + 1)))).exists
    have h4 := hg n (k + 1) h3.le
    exact hC n (h4.1 b) (h4.1 b') (h4.2 b b' ⟨k, k.lt_succ_self, hk⟩) h2
  have h1 := hd.countable_of_isOpen (fun _ _ => Metric.isOpen_eball) fun b _ =>
    ⟨_, Metric.mem_eball_self (ENNReal.half_pos hδ.ne')⟩
  have h2 : Cardinal.mk (ℕ → Bool) ≤ Cardinal.aleph0 :=
    Cardinal.mk_le_aleph0_iff.2 (countable_univ_iff.1 h1)
  simp [Cardinal.aleph0_lt_continuum.not_ge] at h2

end FurtherProofs.InstantonKnot
