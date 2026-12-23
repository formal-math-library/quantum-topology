import Canon.Combinatorics.NoncrossingPartition
import Canon.Lemmas.GarsideBaxter.DualBraid.Components
import Canon.Lemmas.Graph.Transfer.Dual

/-!
# Elementary moves on noncrossing partitions

For two neighbouring points `i` and `j` on the circle, merging their blocks and taking `i` out of
its block keep a partition noncrossing. The number of classes is strictly monotone, and each
move changes it by one at most.

* `GarsideBaxter.DualBraid.isNoncrossing_merge`: merging across an edge of the polygon.
* `GarsideBaxter.DualBraid.eq_of_le_of_numClasses_le`: a refinement with no more classes is equal.
* `GarsideBaxter.DualBraid.merge_detach`: putting a point back into its block.
-/

namespace GarsideBaxter.DualBraid

open Graph.Transfer (merge detach IsAlone)

variable {α : Type*} {n : ℕ}

/-- Merging does not depend on the order of the two points. -/
theorem merge_comm (r : Setoid α) (a b : α) : merge r a b = merge r b a :=
  Setoid.ext fun x y => by
    simp only [Graph.Transfer.merge_apply]
    tauto

/-- Taking a point out of its block refines the partition. -/
theorem detach_le (r : Setoid α) (i : α) : detach r i ≤ r := by
  rintro x y (rfl | ⟨-, -, h⟩)
  exacts [r.refl x, h]

/-- A refinement in which a point is alone lies below the partition with the point taken out. -/
theorem le_detach {q r : Setoid α} {i : α} (hle : q ≤ r) (hi : IsAlone q i) : q ≤ detach r i := by
  intro x y hxy
  by_cases h : x = y
  · exact Or.inl h
  refine Or.inr ⟨fun hx => h ?_, fun hy => h ?_, hle hxy⟩
  · exact hx.trans (hi y (q.symm (hx ▸ hxy))).symm
  · exact (hi x (hy ▸ hxy)).trans hy.symm

/-- Putting a point back into the block of one of its mates gives the partition back. -/
theorem merge_detach {r : Setoid α} {i k : α} (hne : k ≠ i) (h : r i k) :
    merge (detach r i) i k = r := by
  refine le_antisymm (merge_le (detach_le r i) h) fun x y hxy => ?_
  rcases eq_or_ne x y with rfl | hne'
  · exact Setoid.refl' _ x
  rcases eq_or_ne x i with rfl | hx
  · exact Or.inr (Or.inl ⟨Setoid.refl' _ _, Or.inr ⟨hne, hne'.symm, r.trans (r.symm h) hxy⟩⟩)
  rcases eq_or_ne y i with rfl | hy
  · exact Or.inr (Or.inr ⟨Or.inr ⟨hx, hne, r.trans hxy h⟩, Setoid.refl' _ _⟩)
  · exact Or.inl (Or.inr ⟨hx, hy, hxy⟩)

/-- A refinement with no more classes is equal. -/
theorem eq_of_le_of_numClasses_le [Finite α] {r p : Setoid α} (h : r ≤ p)
    (hn : numClasses r ≤ numClasses p) : r = p := by
  let f : Quotient r → Quotient p := Quotient.map' id fun _ _ hxy => h hxy
  have hf : Function.Surjective f := fun q => by
    induction q using Quotient.inductionOn' with | _ x
    exact ⟨Quotient.mk r x, rfl⟩
  have hb : Function.Bijective f := Nat.bijective_iff_surjective_and_card f |>.2
    ⟨hf, le_antisymm hn (numClasses_anti h)⟩
  exact le_antisymm h fun x y hxy =>
    Quotient.exact (hb.1 (a₁ := Quotient.mk r x) (a₂ := Quotient.mk r y) (Quotient.sound hxy))

/-- The discrete partition is noncrossing. -/
theorem isNoncrossing_bot : (⊥ : Setoid (Fin n)).IsNoncrossing := fun _ _ _ _ hab hbc _ hac _ =>
  absurd (hac : _ = _) (hab.trans hbc).ne

/-- Merging the blocks of two neighbours on the circle keeps a partition noncrossing. -/
theorem isNoncrossing_merge {p : Setoid (Fin n)} (hp : p.IsNoncrossing) {i j : Fin n}
    (hij : (i.val + 1) % n = j.val ∨ (j.val + 1) % n = i.val) :
    (merge p i j).IsNoncrossing := by
  have wrap : ∀ i j : Fin n, i.val + 1 = n → j.val = 0 → (merge p i j).IsNoncrossing := by
    intro i j hi hj a b c d hab hbc hcd hac hbd
    rw [Graph.Transfer.merge_apply] at hac hbd ⊢
    have hs : ∀ {x y}, p x y → p y x := fun h => p.symm h
    have ht : ∀ {x y z}, p x y → p y z → p x z := fun h h' => p.trans h h'
    grind [Setoid.IsNoncrossing]
  have key : ∀ i j : Fin n, (i.val + 1) % n = j.val → (merge p i j).IsNoncrossing := by
    intro i j h
    rcases Nat.lt_or_ge (i.val + 1) n with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at h
      exact Graph.Transfer.IsNoncrossing.merge hp h
    · have hi : i.val + 1 = n := by have := i.isLt; omega
      rw [hi, Nat.mod_self] at h
      exact wrap i j hi h.symm
  rcases hij with h | h
  exacts [key i j h, merge_comm p j i ▸ key j i h]

end GarsideBaxter.DualBraid
