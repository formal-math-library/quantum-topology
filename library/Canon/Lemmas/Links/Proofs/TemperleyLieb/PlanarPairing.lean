import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.Close
import Canon.Skein.Spider.TemperleyLieb

/-!
# Planar pairings of points in blocks

A crossingless matching of `n` points on a line, `Spider.CrossinglessMatching n`, is an involution
without fixed points and without crossings. `Canon.QHolonomicity.Loops.IsPlanarPairing s blk p g`
says this of a map `g` on a finite set `s` whose points lie in blocks and are ordered within each
block by their positions `p`. So such a map is a crossingless matching in each block.

## Main results

* `Published.Links.PlanarPairing.isPlanarPairing_iff`: a map is a planar pairing in the blocks
  exactly when it is a crossingless matching of the points of each block, in the order of their
  positions.
* `Published.Links.PlanarPairing.exists_isPlanarPairing`: every choice of crossingless matchings for
  the blocks comes from a planar pairing.
* `Published.Links.PlanarPairing.isPlanarPairing_univ_iff`: with one block, the planar pairings of
  the points `0, …, n - 1` are the crossingless matchings.
-/

open Canon.QHolonomicity.Loops Spider

namespace Published.Links.PlanarPairing

variable {Y ι : Type*} {s : Finset Y} {blk : Y → ι} {p : Y → ℤ} {g : Y → Y}

/-- **Planar pairings are crossingless matchings in each block.** A map `g` is a planar pairing of
the points of `s` in their blocks, `Canon.QHolonomicity.Loops.IsPlanarPairing`, exactly when for
each block the points can be listed in the order of their positions, as `e 0, …, e (n - 1)`, and
`g` is given on this list by a crossingless matching, `Spider.CrossinglessMatching`. -/
theorem isPlanarPairing_iff : IsPlanarPairing s blk p g ↔
    ∀ b, ∃ (n : ℕ) (e : Fin n → Y) (m : CrossinglessMatching n), StrictMono (p ∘ e) ∧
      Set.range e = {x | x ∈ s ∧ blk x = b} ∧ g ∘ e = e ∘ m.partner := by
  classical
  constructor
  · intro hg b
    let t : Finset Y := s.filter fun x => blk x = b
    have ht : ∀ {x}, x ∈ t ↔ x ∈ s ∧ blk x = b := Finset.mem_filter
    have hpt : ∀ {x}, x ∈ t → ∀ {y}, y ∈ t → p x = p y → x = y := fun hx _ hy h =>
      hg.injOn _ (ht.1 hx).1 _ (ht.1 hy).1 ((ht.1 hx).2.trans (ht.1 hy).2.symm) h
    choose e het hep using fun i : Fin (t.image p).card =>
      Finset.mem_image.1 ((t.image p).orderEmbOfFin_mem rfl i)
    have hmono : StrictMono (p ∘ e) := by
      rw [show p ∘ e = (t.image p).orderEmbOfFin rfl from funext hep]
      exact OrderEmbedding.strictMono _
    have hsurj : ∀ x ∈ t, ∃ i, e i = x := fun x hx => by
      obtain ⟨i, hi⟩ : p x ∈ Set.range ((t.image p).orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_image_of_mem p hx
      exact ⟨i, hpt (het i) hx ((hep i).trans hi)⟩
    have hinj : Function.Injective e := hmono.injective.of_comp
    choose m hm using fun i => hsurj (g (e i)) <|
      ht.2 ⟨hg.mem _ (ht.1 (het i)).1, (hg.blk_eq _ (ht.1 (het i)).1).trans (ht.1 (het i)).2⟩
    refine ⟨_, e, ⟨m, fun i => hinj ?_, fun i hi => ?_, fun i j h => ?_⟩, hmono, ?_,
      funext fun i => (hm i).symm⟩
    · rw [hm, hm, hg.apply_apply _ (ht.1 (het i)).1]
    · exact hg.ne _ (ht.1 (het i)).1 (by rw [← hm, hi])
    · refine hg.noncrossing _ (ht.1 (het i)).1 _ (ht.1 (het j)).1
        ((ht.1 (het i)).2.trans (ht.1 (het j)).2.symm) ?_
      rw [← hm, ← hm]
      exact ⟨hmono h.1, hmono h.2.1, hmono h.2.2⟩
    · ext x
      exact ⟨fun ⟨i, hi⟩ => hi ▸ ht.1 (het i), fun hx => hsurj x (ht.2 hx)⟩
  · intro h
    have key : ∀ x ∈ s, ∃ (n : ℕ) (e : Fin n → Y) (m : CrossinglessMatching n) (i : Fin n),
        StrictMono (p ∘ e) ∧ Set.range e = {y | y ∈ s ∧ blk y = blk x} ∧
          (∀ j, g (e j) = e (m.partner j)) ∧ e i = x := fun x hx => by
      obtain ⟨n, e, m, he, hr, hm⟩ := h (blk x)
      obtain ⟨i, hi⟩ : x ∈ Set.range e := hr ▸ ⟨hx, rfl⟩
      exact ⟨n, e, m, i, he, hr, congrFun hm, hi⟩
    constructor
    · intro x hx
      obtain ⟨n, e, m, i, he, hr, hm, rfl⟩ := key x hx
      have : g (e i) ∈ Set.range e := hm i ▸ ⟨_, rfl⟩
      exact (hr ▸ this).1
    · intro x hx
      obtain ⟨n, e, m, i, he, hr, hm, rfl⟩ := key x hx
      rw [hm, hm, m.involutive]
    · intro x hx h
      obtain ⟨n, e, m, i, he, hr, hm, rfl⟩ := key x hx
      rw [hm] at h
      exact m.ne_self i (he.injective.of_comp h)
    · intro x hx
      obtain ⟨n, e, m, i, he, hr, hm, rfl⟩ := key x hx
      have : g (e i) ∈ Set.range e := hm i ▸ ⟨_, rfl⟩
      exact (hr ▸ this).2
    · intro x hx y hy hb hp
      obtain ⟨n, e, m, i, he, hr, hm, rfl⟩ := key x hx
      obtain ⟨j, rfl⟩ : y ∈ Set.range e := hr ▸ ⟨hy, hb.symm⟩
      rw [he.injective hp]
    · intro x hx y hy hb h
      obtain ⟨n, e, m, i, he, hr, hm, rfl⟩ := key x hx
      obtain ⟨j, rfl⟩ : y ∈ Set.range e := hr ▸ ⟨hy, hb.symm⟩
      rw [hm, hm] at h
      exact m.noncrossing i j ⟨he.lt_iff_lt.1 h.1, he.lt_iff_lt.1 h.2.1, he.lt_iff_lt.1 h.2.2⟩

/-- **Every choice of crossingless matchings gives a planar pairing.** Let the points of each block
of `s` be listed in the order of their positions, and let a crossingless matching be given for each
block. Then some planar pairing is given by these matchings on the lists. -/
theorem exists_isPlanarPairing {n : ι → ℕ} {e : ∀ b, Fin (n b) → Y}
    (he : ∀ b, StrictMono (p ∘ e b)) (hs : ∀ b, Set.range (e b) = {x | x ∈ s ∧ blk x = b})
    (m : ∀ b, CrossinglessMatching (n b)) :
    ∃ g, IsPlanarPairing s blk p g ∧ ∀ b, g ∘ e b = e b ∘ (m b).partner := by
  have key : ∀ x, ∃ y, ∀ b i, e b i = x → y = e b ((m b).partner i) := fun x => by
    by_cases hx : ∃ b i, e b i = x
    · obtain ⟨b, i, rfl⟩ := hx
      refine ⟨e b ((m b).partner i), fun b' i' h => ?_⟩
      have hb : ∀ b i, blk (e b i) = b := fun b i =>
        (hs b ▸ Set.mem_range_self i : e b i ∈ {x | x ∈ s ∧ blk x = b}).2
      obtain rfl : b' = b := by rw [← hb b' i', h, hb]
      rw [(he b').injective.of_comp h]
    · exact ⟨x, fun b i h => absurd ⟨b, i, h⟩ hx⟩
  choose g hg using key
  have hg' : ∀ b, g ∘ e b = e b ∘ (m b).partner := fun b => funext fun i => hg _ b i rfl
  exact ⟨g, isPlanarPairing_iff.2 fun b => ⟨n b, e b, m b, he b, hs b, hg' b⟩, hg'⟩

/-- **Planar pairings in one block.** A map of `Fin n` to itself is a planar pairing of its points in
one block exactly when it is the map of a crossingless matching. -/
theorem isPlanarPairing_univ_iff {n : ℕ} {g : Fin n → Fin n} :
    IsPlanarPairing Finset.univ (fun _ => ()) (fun i : Fin n => (i : ℤ)) g ↔
      ∃ m : CrossinglessMatching n, m.partner = g := by
  refine ⟨fun h => ⟨⟨g, fun i => h.apply_apply i (Finset.mem_univ i), fun i =>
    h.ne i (Finset.mem_univ i), fun i j hij => h.noncrossing i (Finset.mem_univ i) j
      (Finset.mem_univ j) rfl (by simpa using hij)⟩, rfl⟩, ?_⟩
  rintro ⟨m, rfl⟩
  exact ⟨fun _ _ => Finset.mem_univ _, fun i _ => m.involutive i, fun i _ => m.ne_self i,
    fun _ _ => rfl, fun i _ j _ _ h => Fin.ext (by simpa using h),
    fun i _ j _ _ h => m.noncrossing i j (by simpa using h)⟩

end Published.Links.PlanarPairing
