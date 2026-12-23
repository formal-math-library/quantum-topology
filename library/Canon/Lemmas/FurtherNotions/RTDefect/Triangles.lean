/-
Triangles of labelled surfaces and the order of their vertices.
-/
import Canon.Lemmas.DefectTQFT.Bord.Cofaces
import Canon.Lemmas.DefectTQFT.Bord.StarEdge

/-!
# Ordered triangles

The orientation of a triangle of a labelled surface is a sign for every order of its vertices.  It
is carried along with other names of the vertices, and when an edge is cut at a new vertex the new
triangles have the orders of the old ones.

## Main definitions

* `FurtherNotions.RTDefect.IsTri S δ a b c`: the order of the vertices of a triangle has the sign `δ`.

## Main results

* `FurtherNotions.RTDefect.IsTri.image`: triangles with other names of their vertices.
* `FurtherNotions.RTDefect.IsTri.starRenaming`: triangles after an edge is cut.
-/

open Finset DefectTQFT DefectTQFT.StratifiedComplex

universe u

namespace FurtherNotions.RTDefect

section Triangle

variable {L : Fin 4 → Type u} {S S' : StratifiedComplex L 1} {δ : ℤˣ} {a b c : ℕ}

/-- `a`, `b` and `c` are the vertices of a triangle whose order has the sign `δ`. -/
def IsTri (S : StratifiedComplex L 1) (δ : ℤˣ) (a b c : ℕ) : Prop :=
  [a, b, c].Nodup ∧ {a, b, c} ∈ S.faces ∧
    S.orient {a, b, c} * shuffleSign {a} {b} * shuffleSign {a, b} {c} = δ

/-- Exchange of the last two vertices. -/
theorem IsTri.swap (h : IsTri S δ a b c) : IsTri S (-δ) a c b := by
  obtain ⟨hn, hf, rfl⟩ := h
  have hab : a ≠ b := by rintro rfl; simp at hn
  have hac : a ≠ c := by rintro rfl; simp at hn
  have hbc : b ≠ c := by rintro rfl; simp at hn
  refine ⟨by simp [hab, hac, hbc.symm], pair_comm b c ▸ hf, ?_⟩
  rw [pair_comm c b, shuffleSign_insert_left (s := {c}) (by simpa using hac),
    shuffleSign_insert_left (s := {b}) (by simpa using hab), shuffleSign_singleton_swap hbc]
  simp only [mul_neg, neg_mul, neg_neg]
  ac_rfl

/-- Cyclic exchange of the vertices. -/
theorem IsTri.rotate (h : IsTri S δ a b c) : IsTri S δ c a b := by
  obtain ⟨hn, hf, rfl⟩ := h
  have hab : a ≠ b := by rintro rfl; simp at hn
  have hac : a ≠ c := by rintro rfl; simp at hn
  have hbc : b ≠ c := by rintro rfl; simp at hn
  have hs : ({c, a, b} : Finset ℕ) = {a, b, c} := by
    rw [insert_comm, pair_comm c b]
  refine ⟨by simp [hab, hac.symm, hbc.symm], hs ▸ hf, ?_⟩
  rw [hs, shuffleSign_insert_left (s := {a}) (by simpa using hac.symm),
    shuffleSign_insert_left (s := {b}) (by simpa using hab), shuffleSign_singleton_swap hbc,
    shuffleSign_singleton_swap hac]
  simp only [mul_neg, neg_mul, neg_neg]
  ac_rfl

/-- Triangles around a vertex, one after the other. -/
theorem isChain_isTri : ∀ {l : List ℕ}, (a :: l).Nodup →
    l.IsChain (fun u w => {a, u, w} ∈ S.faces ∧
      S.orient {a, u, w} * shuffleSign {a} {u} * shuffleSign {a, u} {w} = δ) →
    l.IsChain (IsTri S δ a)
  | [], _, _ => .nil
  | [_], _, _ => .singleton _
  | b :: c :: l, hn, h => by
    rw [List.isChain_cons_cons] at h ⊢
    refine ⟨⟨hn.sublist (by simp), h.1⟩, isChain_isTri (hn.sublist (by simp)) h.2⟩

/-- Triangles are of full dimension. -/
theorem IsTri.isTop (h : IsTri S δ a b c) : S.IsTop {a, b, c} := by
  obtain ⟨hn, hf, -⟩ := h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (mem_faces.1 hf)
  have h₁ := S.card_le hy
  have h₂ : ({a, b, c} : Finset ℕ).card = 3 :=
    card_eq_three.2 ⟨_, _, _, hn.1.1, hn.1.2, hn.2.1, rfl⟩
  exact ⟨y, hy, by omega⟩

variable {f : ℕ → ℕ}

/-- The sign of a pair with other names. -/
theorem relabelSign_pair (h : a ≠ b) (hf : f a ≠ f b) :
    relabelSign f {a, b} * shuffleSign {f b} {f a} = shuffleSign {b} {a} := by
  have := relabelSign_insert (f := f) (v := a) (u := {b}) (by simpa using h)
    (by simpa [Set.injOn_insert, h] using hf)
  rwa [image_singleton, show relabelSign f {b} = 1 by simp [relabelSign, filter_singleton],
    mul_one] at this

/-- A triangle with other names of its vertices has the same order. -/
theorem IsTri.image (h : IsTri S δ a b c) (hf : Set.InjOn f ({a, b, c} : Finset ℕ))
    (hs : {f a, f b, f c} ∈ S'.faces)
    (ho : S'.orient {f a, f b, f c} = S.orient {a, b, c} * relabelSign f {a, b, c}) :
    IsTri S' δ (f a) (f b) (f c) := by
  obtain ⟨hn, -, rfl⟩ := h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  obtain ⟨⟨hab, hac⟩, hbc, -⟩ := hn
  refine ⟨?_, hs, ?_⟩
  · simpa using ⟨⟨hf.ne (by simp) (by simp) hab, hf.ne (by simp) (by simp) hac⟩,
      hf.ne (by simp) (by simp) hbc⟩
  · have hc : ({a, b, c} : Finset ℕ) = insert c {b, a} := by
      rw [insert_comm c, pair_comm c, insert_comm]
    have h₁ := relabelSign_insert (f := f) (v := c) (u := {b, a})
      (by simp [Ne.symm hac, Ne.symm hbc]) (hc ▸ hf)
    have h₂ := relabelSign_pair (f := f) (Ne.symm hab) (hf.ne (by simp) (by simp) (Ne.symm hab))
    rw [image_insert, image_singleton, ← hc] at h₁
    rw [ho, pair_comm (f a), mul_assoc, mul_assoc, mul_left_comm (relabelSign _ _), h₁, ← h₂,
      pair_comm a]
    ac_rfl

end Triangle

variable {n : ℕ} {c : ℕ} {L : Fin (n + 1) → Type u} {S : StratifiedComplex L c} {a b w : ℕ}

/-- A top simplex comes from one before the edge is cut. -/
theorem starRenaming_image {s : Finset ℕ} (hs : (S.starEdge a b w).IsTop s) :
    let f := starRenaming a b w s
    Set.InjOn f s ∧ S.label (s.image f) = (S.starEdge a b w).label s ∧
      S.orient (s.image f) = (S.starEdge a b w).orient s * relabelSign f s := by
  intro f
  have hfid {x : ℕ} (hx : x ≠ w) : f x = x := if_neg hx
  have h₁ : ¬ {a, b} ⊆ s := (mem_faces_starEdge.1 hs.mem_faces).1
  have h₂ : (S.starEdge a b w).label s = S.label (starParent a b w s) := if_neg h₁
  by_cases hw : w ∈ s
  · have h₃ : Set.InjOn f s := by
      have key {y : ℕ} (hy : y ∈ s) : f w ≠ y := by
        rintro rfl
        by_cases ha : a ∈ s
        · rw [show f w = b from (if_pos rfl).trans (if_pos ha)] at hy
          exact h₁ (insert_subset ha (singleton_subset_iff.2 hy))
        · rw [show f w = a from (if_pos rfl).trans (if_neg ha)] at hy
          exact ha hy
      intro x hx y hy h
      rcases eq_or_ne x w with hx' | hx' <;> rcases eq_or_ne y w with hy' | hy'
      · exact hx'.trans hy'.symm
      · exact absurd (hx' ▸ h.trans (hfid hy')) (key hy)
      · exact absurd (hy' ▸ h.symm.trans (hfid hx')) (key hx)
      · rwa [hfid hx', hfid hy'] at h
    have h₄ : s.image f = starParent a b w s := by
      refine eq_of_subset_of_card_le (image_subset_iff.2 fun x hx => ?_) ?_
      · rw [starParent, if_pos hw]
        rcases eq_or_ne x w with rfl | hx'
        · refine mem_union_right _ ?_
          simp only [f, starRenaming, if_true]
          split_ifs <;> simp
        · rw [hfid hx']
          exact mem_union_left _ (mem_erase.2 ⟨hx', hx⟩)
      · rw [card_image_of_injOn h₃, (isTop_starParent hs).2]
    exact ⟨h₃, by rw [h₄, h₂], by
      rw [h₄, orient_starEdge_of_mem hs hw, mul_assoc, Int.units_mul_self, mul_one]⟩
  · have h : Set.EqOn f id s := fun x hx => hfid (ne_of_mem_of_not_mem hx hw)
    have h' : s.image f = s := by rw [image_congr h, image_id]
    exact ⟨h.injOn_iff.2 (Set.injOn_id _), by rw [h', h₂, starParent_of_notMem hw], by
      rw [h', orient_starEdge_of_notMem hs hw, relabelSign_congr h, relabelSign_id, mul_one]⟩

/-- A triangle comes from one before the edge is cut. -/
theorem IsTri.starRenaming {L : Fin 4 → Type u} {S : StratifiedComplex L 1} {δ : ℤˣ} {x y z : ℕ}
    (h : IsTri (S.starEdge a b w) δ x y z) :
    let f := starRenaming a b w {x, y, z}
    IsTri S δ (f x) (f y) (f z) := by
  intro f
  obtain ⟨h₁, h₂, h₃⟩ := starRenaming_image h.isTop
  rw [image_insert, image_insert, image_singleton] at h₂ h₃
  exact h.image h₁ (mem_faces.2 (h₂ ▸ mem_faces.1 h.2.1)) h₃

end FurtherNotions.RTDefect
