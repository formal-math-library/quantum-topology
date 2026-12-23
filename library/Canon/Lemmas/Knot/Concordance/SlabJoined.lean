/-
Points of the parameter plane joined inside a slab of a height function.
-/
import Canon.Lemmas.Knot.Concordance.MorseHeight
import Canon.Lemmas.Knot.Concordance.LevelLink

/-!
# Points joined inside a slab

The relation `Knot.SlabJoined g a b p q` says that two points of the parameter plane are joined,
up to a deck translation, by a path along which the height `g` stays between `a` and `b`.  This
file collects its formal properties: it is reflexive on the slab, symmetric and transitive for a
height which is invariant under the deck translations, monotone in the slab, insensitive to a
deck translation of its second point, and it holds between two points of one lift of a level link.

## Main results

* `Knot.SlabJoined.refl`, `Knot.SlabJoined.symm`, `Knot.SlabJoined.trans`
* `Knot.SlabJoined.mono`, `Knot.SlabJoined.of_forall_mem`
* `Knot.SlabJoined.add_deck_right`
* `Knot.SlabJoined.of_path`: a path inside the slab joins its end points.
* `Knot.IsLevelLink.slabJoined`: two points of one lift of a level link are joined inside every
  slab which contains the level.
-/

open Set
open scoped Manifold

noncomputable section

namespace Knot

namespace SlabJoined

variable {g g' : ℝ × ℝ → ℝ} {a b a' b' : ℝ} {p q r : ℝ × ℝ}

/-- A path inside the slab joins its end points. -/
theorem of_path {δ : ℝ → ℝ × ℝ} (hδ : Continuous δ) (h : ∀ r ∈ Icc (0 : ℝ) 1, g (δ r) ∈ Icc a b)
    (h0 : δ 0 = p) (h1 : δ 1 = q) : SlabJoined g a b p q :=
  ⟨δ, hδ, h, h0, 0, by rw [h1, deck_zero, add_zero]⟩

/-- A point of the slab is joined to itself. -/
theorem refl (hp : g p ∈ Icc a b) : SlabJoined g a b p p :=
  of_path continuous_const (fun _ _ => hp) rfl rfl

/-- Two points joined inside a slab are joined inside every larger slab. -/
theorem mono (h : SlabJoined g a b p q) (ha : a' ≤ a) (hb : b ≤ b') : SlabJoined g a' b' p q := by
  obtain ⟨δ, hδ, hmem, h0, k, hk⟩ := h
  exact ⟨δ, hδ, fun r hr => ⟨ha.trans (hmem r hr).1, (hmem r hr).2.trans hb⟩, h0, k, hk⟩

/-- Two points joined inside a slab of `g` are joined inside the slab of another height `g'`
which takes values in `[a', b']` wherever `g` takes values in `[a, b]`. -/
theorem of_forall_mem (h : SlabJoined g a b p q)
    (hg : ∀ x, g x ∈ Icc a b → g' x ∈ Icc a' b') : SlabJoined g' a' b' p q := by
  obtain ⟨δ, hδ, hmem, h0, k, hk⟩ := h
  exact ⟨δ, hδ, fun r hr => hg _ (hmem r hr), h0, k, hk⟩

/-- The second point may be moved by a deck translation. -/
theorem add_deck_right (h : SlabJoined g a b p q) (l : ℤ) : SlabJoined g a b p (q + deck l) := by
  obtain ⟨δ, hδ, hmem, h0, k, hk⟩ := h
  refine ⟨δ, hδ, hmem, h0, k - l, ?_⟩
  rw [hk, add_assoc, ← deck_add, add_sub_cancel]

/-- Being joined inside a slab is symmetric, for a height invariant under the deck
translations. -/
theorem symm (hg : ∀ x (k : ℤ), g (x + deck k) = g x) (h : SlabJoined g a b p q) :
    SlabJoined g a b q p := by
  obtain ⟨δ, hδ, hmem, h0, k, hk⟩ := h
  refine ⟨fun r => δ (1 - r) + deck (-k), (hδ.comp (continuous_const.sub continuous_id)).add
    continuous_const, fun r hr => ?_, ?_, -k, ?_⟩
  · rw [hg]
    exact hmem (1 - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
  · show δ (1 - 0) + deck (-k) = q
    rw [sub_zero, hk, deck_neg, add_neg_cancel_right]
  · show δ (1 - 1) + deck (-k) = p + deck (-k)
    rw [sub_self, h0]

/-- Being joined inside a slab is transitive, for a height invariant under the deck
translations. -/
theorem trans (hg : ∀ x (k : ℤ), g (x + deck k) = g x) (h : SlabJoined g a b p q)
    (h' : SlabJoined g a b q r) : SlabJoined g a b p r := by
  obtain ⟨δ, hδ, hmem, h0, k, hk⟩ := h
  obtain ⟨δ', hδ', hmem', h0', k', hk'⟩ := h'
  refine ⟨fun x => if x ≤ 1 / 2 then δ (2 * x) else δ' (2 * x - 1) + deck k, ?_, fun x hx => ?_, ?_,
    k' + k, ?_⟩
  · refine Continuous.if_le (hδ.comp (continuous_const.mul continuous_id))
      ((hδ'.comp ((continuous_const.mul continuous_id).sub continuous_const)).add continuous_const)
      continuous_id continuous_const fun x hx => ?_
    rw [hx]
    norm_num
    rw [hk, h0']
  · show g (if x ≤ 1 / 2 then δ (2 * x) else δ' (2 * x - 1) + deck k) ∈ Icc a b
    split_ifs with hx2
    · exact hmem _ ⟨by linarith [hx.1], by linarith⟩
    · rw [hg]
      exact hmem' _ ⟨by linarith [not_le.1 hx2], by linarith [hx.2]⟩
  · show (if (0 : ℝ) ≤ 1 / 2 then δ (2 * 0) else δ' (2 * 0 - 1) + deck k) = p
    rw [if_pos (by norm_num), mul_zero, h0]
  · show (if (1 : ℝ) ≤ 1 / 2 then δ (2 * 1) else δ' (2 * 1 - 1) + deck k) = r + deck (k' + k)
    rw [if_neg (by norm_num)]
    norm_num
    rw [hk', deck_add, add_assoc]

end SlabJoined

/-- Two points of one lift of a level link are joined inside every slab which contains the
level. -/
theorem IsLevelLink.slabJoined {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E × ℝ} {c : ℝ} {n : ℕ} {L : Link 𝓘(ℝ, E) E n} {γ : Fin n → ℝ → ℝ × ℝ}
    (h : IsLevelLink F c L γ) {a b : ℝ} (hc : c ∈ Icc a b) (i : Fin n) (s t : ℝ) :
    SlabJoined (fun p => (F p).2) a b (γ i s) (γ i t) := by
  refine SlabJoined.of_path (δ := fun x => γ i (s + x * (t - s))) ?_ (fun x _ => ?_) ?_ ?_
  · exact (h.contDiff i).continuous.comp (by fun_prop)
  · show (F (γ i (s + x * (t - s)))).2 ∈ Icc a b
    rw [h.snd_apply]
    exact hc
  · show γ i (s + 0 * (t - s)) = γ i s
    rw [zero_mul, add_zero]
  · show γ i (s + 1 * (t - s)) = γ i t
    rw [one_mul, add_sub_cancel]

end Knot
