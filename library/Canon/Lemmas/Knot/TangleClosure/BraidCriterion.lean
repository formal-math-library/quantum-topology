import Canon.Lemmas.Knot.TangleClosure.FromIsotopy

/-!
# Braids among the balanced tangles

A balanced tangle is a braid exactly when it consists of arcs along which the height has no critical
point.

## Main result

* `Knot.BalancedTangle.isBraid_iff`.
-/

namespace Knot.BalancedTangle

open Set

variable {n c : ℕ}

/-- **Braids by the height.** A balanced tangle is a braid if and only if it has no closed component
and the height has no critical point along any of its arcs. -/
theorem isBraid_iff (T : BalancedTangle n c) :
    T.IsBraid ↔ c = 0 ∧ ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (deriv (T.arc i) t).2 ≠ 0 := by
  refine ⟨fun h => ⟨h.circle_isEmpty, h.2.1⟩, fun ⟨hc, h⟩ => ?_⟩
  subst hc
  refine ⟨fun u hu => ?_, h, fun j => j.elim0⟩
  have hd : ∀ i t, HasDerivAt (fun s => (T.arc i s).2) (deriv (T.arc i) t).2 t := fun i t =>
    ((T.arc_contDiff i).differentiable (by simp) t).hasDerivAt.snd
  have hcont : ∀ i, Continuous fun s => (T.arc i s).2 := fun i =>
    continuous_snd.comp (T.arc_contDiff i).continuous
  have hlt : ∀ i, ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a < b →
      (T.arc i a).2 ≠ (T.arc i b).2 := fun i a ha b hb hab e => by
    obtain ⟨x, hx, hx'⟩ := exists_hasDerivAt_eq_zero hab (hcont i).continuousOn e fun x _ => hd i x
    exact h i x ⟨ha.1.trans hx.1.le, hx.2.le.trans hb.2⟩ hx'
  have hinj : ∀ i, InjOn (fun s => (T.arc i s).2) (Icc 0 1) := fun i a ha b hb e => by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hab | hab
    · exact hlt i a ha b hb hab e
    · exact hlt i b hb a ha hab e.symm
  have hex : ∀ i, ∃ t ∈ Icc (0 : ℝ) 1, (T.arc i t).2 = u := fun i => by
    have hu' : u ∈ uIcc (T.arc i 0).2 (T.arc i 1).2 := by
      have h01 := hlt i 0 (by simp) 1 (by simp) one_pos
      have h0 := (T.arc_zero_mem i).2
      have h1 := (T.arc_one_mem i).2
      rw [mem_insert_iff, mem_singleton_iff] at h0 h1
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rw [h0, h1] at h01 ⊢
      · exact absurd rfl h01
      · rwa [uIcc_of_le zero_le_one]
      · rwa [uIcc_of_ge zero_le_one]
      · exact absurd rfl h01
    obtain ⟨t, ht, e⟩ := intermediate_value_uIcc (hcont i).continuousOn hu'
    exact ⟨t, by rwa [uIcc_of_le zero_le_one] at ht, e⟩
  choose s hs hsu using hex
  have hset : {p ∈ T.carrier | p.2 = u} = range fun i => T.arc i (s i) := by
    rw [carrier_eq_iUnion]
    ext p
    constructor
    · rintro ⟨hp, rfl⟩
      obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
      exact ⟨i, congrArg (T.arc i) (hinj i (hs i) ht (hsu i))⟩
    · rintro ⟨i, rfl⟩
      exact ⟨mem_iUnion.2 ⟨i, s i, hs i, rfl⟩, hsu i⟩
  rw [hset, ← image_univ, Function.Injective.encard_image, encard_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  exact fun i j e => (T.arc_injective i j _ (hs i) _ (hs j) e).1

end Knot.BalancedTangle
