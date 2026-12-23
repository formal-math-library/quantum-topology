import Canon.Lemmas.FurtherTheory.SurfaceDual.Graphs

/-!
# Surfaces as fillings

A finite complex of dimension two is a filling of a complex of closed curves when the links of its
vertices are connected and each edge lies in two triangles, or in one if it belongs to the curves.

## Main results

* `FurtherTheory.SurfaceDual.isFilling_two`: the filling.
-/

open Finset Pachner DefectTQFT

namespace FurtherTheory.SurfaceDual

variable {V : Type*} [DecidableEq V] {B K : Set (Finset V)}

/-- The vertices that span a face with a given one. -/
def cofaces (K : Set (Finset V)) (e : Finset V) : Set V := {z | z ∉ e ∧ insert z e ∈ K}

/-- The neighbours in the link of a vertex are the cofaces of the edge. -/
theorem neighbours_link {x y : V} (h : y ≠ x) :
    neighbours (link K {x}) y = cofaces K {x, y} := by
  ext z
  simp only [neighbours, cofaces, mem_link, Set.mem_ofPred_eq, disjoint_singleton_left, mem_insert,
    mem_singleton, not_or]
  have e : ({x} ∪ {y, z} : Finset V) = insert z {x, y} := by
    ext; simp; tauto
  rw [e]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨Ne.symm h2.2, h1⟩, h3⟩,
    fun ⟨h1, h2⟩ => ⟨h1.2, ⟨h.symm, Ne.symm h1.1⟩, h2⟩⟩

/-- The link of a face of codimension one. -/
theorem mem_link_iff (hK : IsFiniteComplex K) {e : Finset V} (he : e ∈ K)
    (hcard : ∀ t ∈ K, t.card ≤ e.card + 1) {t : Finset V} :
    t ∈ link K e ↔ t.card ≤ 1 ∧ ∀ z ∈ t, z ∈ cofaces K e := by
  constructor
  · rintro ⟨hd, hm⟩
    refine ⟨?_, fun z hz => ⟨disjoint_right.1 hd hz, hK.mem_of_subset hm
      (insert_subset (mem_union_right _ hz) subset_union_left)⟩⟩
    have := hcard _ hm
    rw [card_union_of_disjoint hd] at this
    omega
  · rintro ⟨h1, h⟩
    rcases t.eq_empty_or_nonempty with rfl | hne
    · exact (hK.link he).empty_mem
    · obtain ⟨z, rfl⟩ := card_eq_one.1 (h1.antisymm hne.card_pos)
      obtain ⟨h2, h3⟩ := h z (mem_singleton_self z)
      exact ⟨disjoint_singleton_right.2 h2, by rwa [union_comm, ← insert_eq]⟩

/-- The link of a face with two cofaces consists of these. -/
theorem link_eq_boundary (hK : IsFiniteComplex K) {e : Finset V} (he : e ∈ K)
    (hcard : ∀ t ∈ K, t.card ≤ e.card + 1) {a b : V} (hab : a ≠ b) (h2 : cofaces K e = {a, b}) :
    link K e = boundary {a, b} := by
  ext t
  have : t.card ≤ 1 ↔ t.card < ({a, b} : Finset V).card := by rw [card_pair hab, Nat.lt_succ_iff]
  rw [mem_link_iff hK he hcard, h2, this]
  refine ⟨fun ⟨h1, h⟩ => ⟨fun z hz => by simpa using h z hz, fun hs => h1.not_ge (card_le_card hs)⟩,
    fun h => ⟨card_lt_card h, fun z hz => by simpa using (mem_boundary.1 h).1 hz⟩⟩

/-- The link of a face of the greatest dimension. -/
theorem link_eq_empty (hK : IsFiniteComplex K) {e : Finset V} (he : e ∈ K)
    (hcard : ∀ t ∈ K, t.card ≤ e.card) : link K e = {∅} := by
  ext t
  refine ⟨fun ⟨hd, hm⟩ => card_eq_zero.1 ?_, fun h => h ▸ (hK.link he).empty_mem⟩
  have := hcard _ hm
  rw [card_union_of_disjoint hd] at this
  omega

/-- The complex of the empty face is the boundary of a point. -/
theorem isSphere_zero [Nonempty V] : IsSphere 0 ({∅} : Set (Finset V)) := by
  obtain ⟨x⟩ := ‹Nonempty V›
  convert isSphere_boundary (card_singleton x) using 1
  ext t
  exact ssubset_singleton_iff.symm

/-- **A surface is a filling of its boundary.** -/
theorem isFilling_two [Infinite V] (hK : IsFiniteComplex K) (hB : IsFiniteComplex B) (hBK : B ⊆ K)
    (hcard : ∀ t ∈ K, t.card ≤ 3) (hcardB : ∀ t ∈ B, t.card ≤ 2)
    (hlink : ∀ x, {x} ∈ K → IsGraph (link K {x}))
    (hne : ∀ x, {x} ∈ K → (vertexSet (link K {x})).Nonempty)
    (h2 : ∀ e ∈ K, e.card = 2 → e ∉ B → (cofaces K e).ncard = 2)
    (h1 : ∀ e ∈ B, e.card = 2 → (cofaces K e).ncard = 1)
    (hB2 : ∀ x, {x} ∈ B → (cofaces B {x}).ncard = 2) : IsFilling 2 B K where
  isFiniteComplex := hK
  isFiniteComplex_bound := hB
  bound_subset := hBK
  card_le := hcard
  isSphere_link t ht htB := by
    have := hcard t ht
    have ht0 : t.card ≠ 0 := fun h => htB (card_eq_zero.1 h ▸ hB.empty_mem)
    obtain h | h | h : t.card = 1 ∨ t.card = 2 ∨ t.card = 3 := by omega
    · obtain ⟨x, rfl⟩ := card_eq_one.1 h
      refine (hlink x ht).isSphere (hne x ht) fun y hy => ?_
      have hyx : y ≠ x := fun e => disjoint_singleton_left.1 hy.1 (by simp [e])
      rw [neighbours_link hyx]
      exact h2 _ hy.2 (card_pair hyx.symm) fun hm => htB (hB.mem_of_subset hm (by simp))
    · obtain ⟨a, b, hab, e⟩ := Set.ncard_eq_two.1 (h2 t ht h htB)
      rw [link_eq_boundary hK ht (by simpa [h] using hcard) hab e, h]
      exact isSphere_boundary (card_pair hab)
    · rw [link_eq_empty hK ht (by simpa [h] using hcard), h]
      exact isSphere_zero
  isSphere_link_bound t ht hne' := by
    have := hcardB t ht
    obtain h | h : t.card = 1 ∨ t.card = 2 := by have := hne'.card_pos; omega
    · obtain ⟨x, rfl⟩ := card_eq_one.1 h
      obtain ⟨a, b, hab, e⟩ := Set.ncard_eq_two.1 (hB2 x ht)
      rw [link_eq_boundary hB ht (by simpa using hcardB) hab e]
      exact ⟨by simp, isSphere_boundary (card_pair hab)⟩
    · rw [link_eq_empty hB ht (by simpa [h] using hcardB), h]
      exact ⟨le_rfl, isSphere_zero⟩
  coneable_link t ht hne' := by
    have := hcardB t ht
    obtain h | h : t.card = 1 ∨ t.card = 2 := by have := hne'.card_pos; omega
    · obtain ⟨x, rfl⟩ := card_eq_one.1 h
      obtain ⟨a, b, hab, e⟩ := Set.ncard_eq_two.1 (hB2 x ht)
      have hmem : ∀ {z}, {z} ∈ link K {x} → z ≠ x := fun hz e =>
        disjoint_singleton_left.1 hz.1 (by simp [e])
      have hend : ∀ {z}, z ∈ cofaces B {x} → {z} ∈ link K {x} ∧
          (neighbours (link K {x}) z).ncard = 1 := fun {z} hz => by
        have hzx : z ≠ x := by simpa using hz.1
        have hm : ({x, z} : Finset V) ∈ B := pair_comm z x ▸ hz.2
        exact ⟨⟨by simpa using hzx.symm, hBK hm⟩,
          (neighbours_link hzx).symm ▸ h1 _ hm (card_pair hzx.symm)⟩
      rw [link_eq_boundary hB ht (by simpa using hcardB) hab e]
      have ha := hend (z := a) (by simp [e])
      have hb := hend (z := b) (by simp [e])
      refine (hlink x (hBK ht)).exists_keepChain ha.1 hb.1 ha.2 hb.2 fun z hz hza hzb => ?_
      rw [neighbours_link (hmem hz)]
      refine h2 _ hz.2 (card_pair (hmem hz).symm) fun hm => ?_
      have : z ∈ cofaces B {x} := ⟨by simpa using hmem hz, pair_comm x z ▸ hm⟩
      rw [e] at this
      exact this.elim hza hzb
    · obtain ⟨u, e⟩ := Set.ncard_eq_one.1 (h1 t ht h)
      rw [link_eq_empty hB ht (by simpa [h] using hcardB)]
      refine ⟨u, fun s hs => hs ▸ notMem_empty u, ?_⟩
      suffices link K t = coneOn u {∅} from this ▸ .refl
      ext s
      rw [mem_link_iff hK (hBK ht) (by simpa [h] using hcard), e, mem_coneOn]
      constructor
      · rintro ⟨-, hs⟩
        exact eq_empty_of_forall_notMem fun z hz => (mem_erase.1 hz).1 (hs z (mem_erase.1 hz).2)
      · intro (hs : s.erase u = ∅)
        have hs' : s ⊆ {u} := fun z hz => by
          by_contra hn
          exact notMem_empty z (hs ▸ mem_erase.2 ⟨fun e => hn (mem_singleton.2 e), hz⟩)
        exact ⟨(card_le_card hs').trans_eq (card_singleton u), fun z hz => by simpa using hs' hz⟩

end FurtherTheory.SurfaceDual
