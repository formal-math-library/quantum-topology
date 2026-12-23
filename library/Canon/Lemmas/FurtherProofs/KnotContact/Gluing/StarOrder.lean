/-
The order of the punctures of a building of two levels.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Star

/-!
# The order of the punctures of a building

Discs hang at some punctures of an upper disc.  The punctures that remain are ordered by the
punctures of the upper disc from which they come, and by their places on the lower discs.  A product
over the punctures that remain, taken in this order, is a product over the punctures of the upper
disc.

## Main results

* `KnotContact.Gluing.exists_order`: this order.
-/

open Set

namespace KnotContact.Gluing

variable {ι : Type*} {k : ℕ} {k' n' : ι → ℕ} {p : ι → Fin k} {E : ∀ i, MarkedDisc (k' i) (n' i)}

/-- The punctures that remain at a puncture of the upper disc. -/
private theorem exists_list (hp : p.Injective) (hE : ∀ i, StrictMono (E i).point) (i : Fin k) :
    ∃ b : List (StarIndex p k'), b.Pairwise (fun x y => starPoint p E x < starPoint p E y) ∧
      (∀ x, x ∈ b ↔ source p k' x = i) ∧
      ∀ {W : Type} [Monoid W] (l : StarIndex p k' → W) (v : Fin k → W),
        (∀ i, v (p i) = (List.ofFn fun x => l (.inr ⟨i, x⟩)).prod) → (∀ i, v i.1 = l (.inl i)) →
        (b.map l).prod = v i := by
  by_cases hi : i ∈ range p
  · obtain ⟨i, rfl⟩ := hi
    refine ⟨List.ofFn fun x => .inr ⟨i, x⟩, List.pairwise_ofFn.2 fun x y h => hE i h, ?_,
      fun l v hv _ => ?_⟩
    · rintro (⟨x, hx⟩ | ⟨i', x⟩)
      · simpa [source] using fun h => hx ⟨i, h.symm⟩
      · simp only [List.mem_ofFn, Sum.inr.injEq, source, Sum.elim_inr, hp.eq_iff]
        refine ⟨?_, ?_⟩
        · rintro ⟨_, h⟩
          exact (congrArg Sigma.fst h).symm
        · rintro rfl
          exact ⟨x, rfl⟩
    · rw [hv, List.map_ofFn]
      rfl
  · refine ⟨[.inl ⟨i, hi⟩], List.pairwise_singleton _ _, ?_, fun l v _ hv => ?_⟩
    · rintro (⟨x, hx⟩ | ⟨i', x⟩)
      · simp [source]
      · simpa [source] using fun h => hi ⟨i', h⟩
    · simpa using (hv ⟨i, hi⟩).symm

/-- The order of the punctures that remain.  If each value at a puncture of the upper disc is the
product of the values at the punctures below it, the product in this order is that over the
punctures of the upper disc. -/
theorem exists_order (hp : p.Injective) (hE : ∀ i, StrictMono (E i).point) :
    ∃ (K : ℕ) (j : Fin K ≃ StarIndex p k'),
      (∀ x y, x < y → source p k' (j x) < source p k' (j y) ∨
        source p k' (j x) = source p k' (j y) ∧ starPoint p E (j x) < starPoint p E (j y)) ∧
      ∀ {W : Type} [Monoid W] (l : StarIndex p k' → W) (v : Fin k → W),
        (∀ i, v (p i) = (List.ofFn fun x => l (.inr ⟨i, x⟩)).prod) → (∀ i, v i.1 = l (.inl i)) →
        (List.ofFn fun x => l (j x)).prod = (List.ofFn v).prod := by
  classical
  choose b hb hmem hprod using exists_list (k' := k') hp hE
  have h1 : ((List.finRange k).flatMap b).Pairwise fun x y => source p k' x < source p k' y ∨
      source p k' x = source p k' y ∧ starPoint p E x < starPoint p E y := by
    refine List.pairwise_flatMap.2 ⟨fun i _ => (hb i).imp_of_mem fun hx hy h => .inr
      ⟨((hmem i _).1 hx).trans ((hmem i _).1 hy).symm, h⟩, ?_⟩
    refine (List.pairwise_lt_finRange k).imp fun h x hx y hy => .inl ?_
    rwa [(hmem _ x).1 hx, (hmem _ y).1 hy]
  have h2 : ((List.finRange k).flatMap b).Nodup := h1.imp fun h => by
    rintro rfl
    exact h.elim (lt_irrefl _) fun h => lt_irrefl _ h.2
  have h3 (x : StarIndex p k') : x ∈ (List.finRange k).flatMap b :=
    List.mem_flatMap.2 ⟨_, List.mem_finRange _, (hmem _ x).2 rfl⟩
  refine ⟨_, h2.getEquivOfForallMemList _ h3, fun x y h => List.pairwise_iff_get.1 h1 x y h,
    fun l v hv hv' => ?_⟩
  have h4 := (List.map_ofFn (f := ((List.finRange k).flatMap b).get) (g := l)).symm.trans
    (congrArg (List.map l) (List.ofFn_get _))
  refine (congrArg List.prod h4).trans ?_
  rw [List.map_flatMap, List.flatMap, List.prod_flatten, List.map_map, List.ofFn_eq_map]
  exact congrArg List.prod (List.map_congr_left fun i _ => hprod i l v hv hv')

end KnotContact.Gluing
