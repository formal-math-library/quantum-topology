/-
The local states of the pieces of a diagram and the official transfer matrices.
-/
import Canon.Lemmas.Links2.Proofs.KauffmanStateSum.CornerWeight
import Canon.Published2.BorderedKnot.Transfer

/-!
# Local states of a piece and transfer matrices

The proofs about the Kauffman state sum describe a piece of a row diagram by the weight of the local
state that joins a state of the line above it to one of the line below it: `maxStep`, `minStep` and
`crossingStep`.  These are the entries of the official transfer matrices.

## Main results

* `Published2.Links.BorderedKnot.maxStep_eq_maximumMatrix`
* `Published2.Links.BorderedKnot.minStep_eq_minimumMatrix`
* `Published2.Links.BorderedKnot.crossingStep_eq_crossingMatrix`
-/

open Finset

namespace Published2.Links.BorderedKnot

open _root_.BorderedKnot _root_.BorderedKnot.StateSum _root_.Published2.BorderedKnot

variable {R : Type*} [CommRing R] {m k p : ℕ}

open Classical in
/-- Where a generator is an allowed state `a`, which determines the state `f a` on the other side,
there is at most one generator between two states. -/
theorem natCast_card_generators {α β : Type*} {P : α → Prop} (f : Subtype P → β) (a : α) (b : β) :
    (Nat.card {g : Subtype P // f g = b ∧ g.1 = a} : R) = if ∃ h, f ⟨a, h⟩ = b then 1 else 0 := by
  split_ifs with h
  · obtain ⟨h, e⟩ := h
    rw [Nat.card_eq_one_iff_exists.2 ⟨⟨⟨a, h⟩, e, rfl⟩, ?_⟩, Nat.cast_one]
    rintro ⟨⟨a', h'⟩, -, rfl⟩
    rfl
  · rw [Nat.card_eq_zero.2 (.inl ⟨?_⟩), Nat.cast_zero]
    rintro ⟨⟨a', h'⟩, e, rfl⟩
    exact h ⟨h', e⟩

/-! ### Maxima -/

/-- Away from the interval inside a turn, the intervals beside it continue in the same way. -/
theorem mergeInterval_eq_drop {t : ℕ} (ht : t ≠ p + 1) : mergeInterval (p + 1) t = drop p t := by
  unfold mergeInterval drop
  split_ifs <;> omega

/-- **Maxima.**  The entries of the official transfer matrix of a maximum are the weights `maxStep`
of its local states. -/
theorem maxStep_eq_maximumMatrix (hp : p ≤ m) (y : IdemState m k) (x : IdemState (m + 2) (k + 1)) :
    maxStep p y.1 x.1 = maximumMatrix R m k (p + 1) y x := by
  have h : (∃ h : IsAllowedBelowMax m (p + 1) x.1, aboveMaximum x h = y) ↔
      (p + 1 ∈ x.1 ∧ ¬(p ∈ x.1 ∧ p + 2 ∈ x.1)) ∧ y.1 = (x.1.erase (p + 1)).image (drop p) := by
    have himg : (x.1.erase (p + 1)).image (mergeInterval (p + 1)) =
        (x.1.erase (p + 1)).image (drop p) :=
      image_congr fun t ht => mergeInterval_eq_drop (ne_of_mem_erase ht)
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨h.2, himg⟩
    · rintro ⟨h, hy⟩
      exact ⟨⟨⟨by omega, by omega⟩, h⟩, Subtype.ext (himg.trans hy.symm)⟩
  classical
  refine .trans ?_ (natCast_card_generators (fun g => aboveMaximum g.1 g.2) x y).symm
  simp only [maxStep, h]

/-! ### Minima -/

/-- The intervals above a minimum that continue those below it, away from the minimum. -/
theorem mem_image_skip {x : Finset ℕ} (hx : p ∉ x) (t : ℕ) :
    t ∈ x.image (skip p) ↔ (t < p ∧ t ∈ x) ∨ (p + 2 < t ∧ t - 2 ∈ x) := by
  simp only [mem_image, skip]
  constructor
  · rintro ⟨s, hs, rfl⟩
    grind
  · rintro (⟨h, ht⟩ | ⟨h, ht⟩)
    · exact ⟨t, ht, if_pos h⟩
    · exact ⟨t - 2, ht, by grind⟩

/-- The state below a minimum, in terms of the one above it: the interval at the minimum is occupied
when both of those that it continues are. -/
theorem image_mergeInterval_eq_iff {y x : Finset ℕ} (h₁ : p + 1 ∉ y) (h₂ : p ∈ y ∨ p + 2 ∈ y) :
    (y.erase (if p + 2 ∈ y then p + 2 else p)).image (mergeInterval (p + 1)) = x ↔
      ∀ t, t ∈ x ↔ (t < p ∧ t ∈ y) ∨ (p < t ∧ t + 2 ∈ y) ∨ (t = p ∧ p ∈ y ∧ p + 2 ∈ y) := by
  rw [Finset.ext_iff]
  refine forall_congr' fun t => (iff_congr ?_ Iff.rfl).trans Iff.comm
  simp only [mem_image, mergeInterval, mem_erase]
  constructor
  · rintro ⟨s, ⟨hs, hs'⟩, rfl⟩
    grind
  · rintro (⟨h, ht⟩ | ⟨h, ht⟩ | ⟨rfl, h, h'⟩)
    · exact ⟨t, by grind⟩
    · exact ⟨t + 2, by grind⟩
    · exact ⟨t, by grind⟩

/-- The state below a minimum determines the one above it up to the choice of an outer interval. -/
theorem eq_insert_iff {y x : Finset ℕ} :
    ((p + 1 ∉ y ∧ (p ∈ y ∨ p + 2 ∈ y)) ∧
      ∀ t, t ∈ x ↔ (t < p ∧ t ∈ y) ∨ (p < t ∧ t + 2 ∈ y) ∨ (t = p ∧ p ∈ y ∧ p + 2 ∈ y)) ↔
    (p ∈ x ∧ y = insert p (insert (p + 2) ((x.erase p).image (skip p)))) ∨
      (p ∉ x ∧ (y = insert p (x.image (skip p)) ∨ y = insert (p + 2) (x.image (skip p)))) := by
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h⟩
    by_cases hp : p ∈ x
    · refine .inl ⟨hp, ext fun t => ?_⟩
      rw [mem_insert, mem_insert, mem_image_skip (notMem_erase p x), mem_erase, mem_erase, h, h]
      rw [h] at hp
      clear h
      grind
    · refine .inr ⟨hp, ?_⟩
      rcases h₂ with h₂ | h₂
      · refine .inl (ext fun t => ?_)
        rw [mem_insert, mem_image_skip hp, h, h]
        rw [h] at hp
        clear h
        grind
      · refine .inr (ext fun t => ?_)
        rw [mem_insert, mem_image_skip hp, h, h]
        rw [h] at hp
        clear h
        grind
  · rintro (⟨hx, rfl⟩ | ⟨hx, rfl | rfl⟩)
    · refine ⟨?_, fun t => ?_⟩ <;>
        simp only [mem_insert, mem_image_skip (notMem_erase p x), mem_erase] <;> grind
    · refine ⟨?_, fun t => ?_⟩ <;> simp only [mem_insert, mem_image_skip hx] <;> grind
    · refine ⟨?_, fun t => ?_⟩ <;> simp only [mem_insert, mem_image_skip hx] <;> grind

/-- **Minima.**  The entries of the official transfer matrix of a minimum are the weights `minStep`
of its local states. -/
theorem minStep_eq_minimumMatrix (hp : p + 2 ≤ m) (y : IdemState m k)
    (x : IdemState (m - 2) (k - 1)) :
    minStep p y.1 x.1 = minimumMatrix R m k (p + 1) y x := by
  have h : (∃ h : IsPreferred m (p + 1) y.1, belowMinimum y h = x) ↔
      ((p + 1 ∉ y.1 ∧ (p ∈ y.1 ∨ p + 2 ∈ y.1)) ∧ ∀ t, t ∈ x.1 ↔
        (t < p ∧ t ∈ y.1) ∨ (p < t ∧ t + 2 ∈ y.1) ∨ (t = p ∧ p ∈ y.1 ∧ p + 2 ∈ y.1)) := by
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨h.2, (image_mergeInterval_eq_iff h.2.1 h.2.2).1 rfl⟩
    · rintro ⟨h, hx⟩
      exact ⟨⟨⟨by omega, by omega⟩, h⟩, Subtype.ext ((image_mergeInterval_eq_iff h.1 h.2).2 hx)⟩
  classical
  rw [minimumMatrix, Matrix.of_apply]
  simp only [and_comm (a := _ = y)]
  refine .trans ?_ (natCast_card_generators (fun g => belowMinimum g.1 g.2) y x).symm
  simp only [minStep, h, eq_insert_iff]

/-! ### Crossings -/

/-- The entries of the official transfer matrix of a crossing are the weights `crossingStep` of its
local states, for the weights of the corners in the proofs. -/
theorem crossingStep_eq_crossingMatrix_cornerWeight {i : ℕ} (hi : 1 ≤ i) (him : i + 1 ≤ m) (u : Rˣ)
    (a b cp : Bool) (y x : IdemState m k) : crossingStep u i a b cp y.1 x.1 =
      crossingMatrix (fun q => (cornerWeight u a b cp q : R)) m k i y x := by
  classical
  rw [← sum_corner_eq_crossingStep u hi, ← sum_filter, crossingMatrix, Matrix.of_apply]
  refine (sum_bij (fun g _ => g.corner) (fun g hg => ?_) (fun g hg g' hg' h => ?_)
    (fun q hq => ?_) fun _ _ => rfl).symm
  · obtain ⟨rfl, rfl⟩ := (mem_filter.1 hg).2
    exact mem_filter.2 ⟨mem_univ _, g.2.2, rfl⟩
  · exact Subtype.ext (Prod.ext h ((mem_filter.1 hg).2.1.trans (mem_filter.1 hg').2.1.symm))
  · obtain ⟨hq, hx⟩ := (mem_filter.1 hq).2
    exact ⟨⟨(q, y), ⟨hi, him⟩, hq⟩, mem_filter.2 ⟨mem_univ _, rfl, Subtype.ext hx⟩, rfl⟩

/-- **Crossings.**  The entries of the official transfer matrix of a crossing, with the factors that
the official contributions of the corners give for the upward strands `S` below it, are the weights
`crossingStep` of its local states. -/
theorem crossingStep_eq_crossingMatrix {i : ℕ} (hi : 1 ≤ i) (him : i + 1 ≤ m) (u : Rˣ)
    (S : Finset ℕ) (cp : Bool) (y x : IdemState m k) :
    crossingStep u i (decide (i + 1 ∈ S)) (decide (i ∈ S)) cp y.1 x.1 =
      crossingMatrix (fun q => KauffmanStateSum.cornerFactor u S i cp q) m k i y x := by
  rw [crossingStep_eq_crossingMatrix_cornerWeight hi him]
  simp only [KauffmanStateSum.cornerWeight_eq]

end Published2.Links.BorderedKnot
