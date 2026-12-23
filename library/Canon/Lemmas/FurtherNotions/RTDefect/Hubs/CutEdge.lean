/-
The neighbours of the vertices of a sphere at which an edge is cut.
-/
import Canon.Lemmas.DefectTQFT.Bord.StarEdge
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Signs

/-!
# Neighbours after an edge is cut

An edge of a decorated sphere is cut at a new vertex.  The triangles at this vertex come from those
at the edge, with the same orientation.  So around the other vertices the neighbours remain in their
order, up to the new vertex.

## Main results

* `FurtherNotions.RTDefect.IsTri.of_starEdge_left`, `FurtherNotions.RTDefect.IsTri.of_starEdge`: the
  triangles.
* `FurtherNotions.RTDefect.IsStar.of_starEdge_left`, `FurtherNotions.RTDefect.IsStar.of_starEdge`: the
  neighbours of the other vertices.
-/

open Finset DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect

universe u

namespace FurtherNotions.RTDefect

variable {L : Fin 4 → Type u} {S : StratifiedComplex L 1} {a b w : ℕ} {δ : ℤˣ} {v x y z : ℕ}
  {l : List ℕ}

/-- Triangles at an end of the edge. -/
theorem IsTri.of_starEdge_left (ha : a ≠ w) (h : IsTri (S.starEdge a b w) δ a y z) :
    IsTri S δ a (if y = w then b else y) (if z = w then b else z) := by
  simpa [StratifiedComplex.starRenaming, ha] using h.starRenaming

/-- Triangles away from the new vertex. -/
theorem IsTri.of_starEdge (h : IsTri (S.starEdge a b w) δ x y z) (hx : x ≠ w) (hy : y ≠ w)
    (hz : z ≠ w) : IsTri S δ x y z := by
  simpa [StratifiedComplex.starRenaming, hx, hy, hz] using h.starRenaming

/-- Triangles at the new vertex and a vertex away from the edge. -/
theorem IsTri.of_starEdge_new (hab : a ≠ b) (ha : a ≠ w) (hva : v ≠ a) (hvb : v ≠ b)
    (h : IsTri (S.starEdge a b w) δ v w z) :
    z = a ∧ IsTri S δ v b a ∨ z = b ∧ IsTri S δ v a b := by
  have hn := h.1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  have h' := h.starRenaming
  simp only [StratifiedComplex.starRenaming, mem_insert, mem_singleton, if_neg hn.1.1,
    if_neg (Ne.symm hn.2.1), if_true, hva.symm, ha, false_or] at h'
  by_cases hz : a = z
  · rw [if_pos hz, ← hz] at h'
    exact .inl ⟨hz.symm, h'⟩
  · rw [if_neg hz] at h'
    by_cases hz' : z = b
    · exact .inr ⟨hz', hz' ▸ h'⟩
    · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (mem_faces.1 (mem_faces_starEdge.1 h.2.1).2)
      have h₁ := S.card_le hc
      have h₂ : ({v, z, a, b} : Finset ℕ) ⊆ starParent a b w {v, w, z} := by
        rw [starParent, if_pos (by simp)]
        simp [insert_subset_iff, hn.1.1, Ne.symm hn.2.1]
      have h₃ : ({v, z, a, b} : Finset ℕ).card = 4 := by
        simp [hn.1.2, hva, hvb, Ne.symm hz, hz', hab]
      have := card_le_card h₂
      omega

/-- Simplices away from the new vertex keep their orientations. -/
theorem orient_starEdge {s : Finset ℕ} (hs : s ∈ (S.starEdge a b w).faces) (hw : w ∉ s) :
    (S.starEdge a b w).orient s = S.orient s := by
  by_cases h : (S.starEdge a b w).IsTop s
  · exact orient_starEdge_of_notMem h hw
  · have hl : (S.starEdge a b w).label s = S.label s :=
      (if_neg (mem_faces_starEdge.1 hs).1).trans (by rw [starParent_of_notMem hw])
    rw [(S.starEdge a b w).orient_eq_one s fun c hc hc' => h ⟨c, hc, hc'⟩,
      S.orient_eq_one s fun c hc hc' => h ⟨c, hl.trans hc, hc'⟩]

/-- An edge in a wall has the direction from before the edge is cut. -/
theorem endSign_starEdge (hxy : x ≠ y) {c : L 2}
    (h : (S.starEdge a b w).label {x, y} = some ⟨2, c⟩) :
    let f := starRenaming a b w {x, y}
    endSign (S.starEdge a b w) (x, y) = endSign S (f x, f y) := by
  intro f
  obtain ⟨h₁, -, h₃⟩ := starRenaming_image ⟨_, h, by rw [card_pair hxy]; rfl⟩
  rw [image_insert, image_singleton] at h₃
  exact (endSign_image hxy (h₁.ne (by simp) (by simp) hxy) h₃).symm

/-- At an end of the edge the new vertex stands for the other end. -/
theorem IsStar.of_starEdge_left (hab : a ≠ b) (he : {a, b} ∈ S.faces) (hw : w ∉ S.vertices)
    (h : IsStar (S.starEdge a b w) a l) (hc : Cycle.Chain (IsTri (S.starEdge a b w) 1 a) l) :
    IsStar S a (l.map fun u => if u = w then b else u) := by
  have ha : a ≠ w := by
    rintro rfl
    exact hw (mem_vertices_of_mem he (by simp))
  have hb : b ∉ l := fun hb => (mem_faces_starEdge.1 ((h.2.1 b).1 hb).2).1 subset_rfl
  have hne {t : ℕ} (ht : {a, t} ∈ S.faces) : t ≠ w := by
    rintro rfl
    exact hw (mem_vertices_of_mem ht (by simp))
  have hl {t : ℕ} (ht : t ≠ w) (htb : t ≠ b) : t ∈ l ↔ t ≠ a ∧ {a, t} ∈ S.faces := by
    rw [h.2.1, mem_faces_starEdge, starParent_of_notMem (by simp [ha.symm, ht.symm])]
    simp [insert_subset_iff, hab.symm, htb.symm]
  have hwl : w ∈ l := by
    rw [h.2.1, mem_faces_starEdge, starParent, if_pos (by simp), pair_comm a w,
      erase_insert (by simpa using ha.symm), singleton_union, insert_idem]
    exact ⟨ha.symm, by simp [insert_subset_iff, hab.symm, hne he], he⟩
  refine ⟨h.1.map_on fun x hx y hy h => ?_, fun u => ?_, ?_⟩
  · split_ifs at h with h₁ h₂ h₂
    · exact h₁.trans h₂.symm
    · exact absurd (h ▸ hy) hb
    · exact absurd (h ▸ hx) hb
    · exact h
  · rw [List.mem_map]
    constructor
    · rintro ⟨t, ht, rfl⟩
      split_ifs with h₁
      · exact ⟨hab.symm, he⟩
      · exact (hl h₁ fun h => hb (h ▸ ht)).1 ht
    · intro hu
      by_cases h₁ : u = b
      · exact ⟨w, hwl, by simp [h₁]⟩
      · exact ⟨u, (hl (hne hu.2) h₁).2 hu, if_neg (hne hu.2)⟩
  · rw [← Cycle.map_coe, Cycle.chain_map]
    exact hc.imp fun y z h => (h.of_starEdge_left ha).2

/-- Related elements of a cycle. -/
theorem _root_.Cycle.Chain.imp_of_mem {α : Type*} {r r' : α → α → Prop} {l : List α}
    (h : Cycle.Chain r (l : Cycle α)) (H : ∀ a ∈ l, ∀ b ∈ l, r a b → r' a b) :
    Cycle.Chain r' (l : Cycle α) := by
  rw [chain_coe_iff] at h ⊢
  exact ⟨h.1.imp_of_mem_imp fun {a b} ha hb => H a ha b hb, fun x hx y hy =>
    H x (List.mem_of_mem_getLast? hx) y (List.mem_of_mem_head? hy) (h.2 x hx y hy)⟩

/-- Away from the edge the new vertex is left out. -/
theorem IsStar.of_starEdge (hab : a ≠ b) (he : {a, b} ∈ S.faces) (hw : w ∉ S.vertices)
    (hva : v ≠ a) (hvb : v ≠ b) (hvw : v ≠ w)
    (h : IsStar (S.starEdge a b w) v l) (hc : Cycle.Chain (IsTri (S.starEdge a b w) 1 v) l) :
    IsStar S v (l.filter (· ≠ w)) := by
  have ha : a ≠ w := by
    rintro rfl
    exact hw (mem_vertices_of_mem he (by simp))
  have hR {x y : ℕ} (h : IsTri S 1 v x y) : {v, x, y} ∈ S.faces ∧
      S.orient {v, x, y} * shuffleSign {v} {x} * shuffleSign {v, x} {y} = 1 := h.2
  refine ⟨h.1.filter _, fun u => ?_, ?_⟩
  · rw [List.mem_filter, decide_eq_true_eq]
    by_cases hu : u = w
    · simp only [hu, ne_eq, not_true_eq_false, and_false, false_iff, not_and]
      exact fun _ h => hw (mem_vertices_of_mem h (by simp))
    · rw [h.2.1, mem_faces_starEdge, starParent_of_notMem (by simp [hvw.symm, Ne.symm hu])]
      have : ¬ {a, b} ⊆ ({v, u} : Finset ℕ) := fun h => by
        simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, hva.symm,
          hvb.symm, false_or] at h
        exact hab (h.1.trans h.2.symm)
      simp [this, hu]
  · by_cases hwl : w ∈ l
    · obtain ⟨s, t, rfl⟩ := List.append_of_mem hwl
      have hr : (s ++ w :: t).IsRotated (w :: (t ++ s)) := List.isRotated_append
      have hn := List.nodup_cons.1 (hr.nodup_iff.1 h.1)
      have hl : (s ++ w :: t).filter (· ≠ w) = s ++ t := by
        simp only [List.mem_append, not_or] at hn
        rw [List.filter_append, List.filter_cons_of_neg (by simp),
          List.filter_eq_self.2 fun x hx => by simpa using ne_of_mem_of_not_mem hx hn.1.2,
          List.filter_eq_self.2 fun x hx => by simpa using ne_of_mem_of_not_mem hx hn.1.1]
      rw [hl, Cycle.coe_eq_coe.2 (List.isRotated_append (l := s) (l' := t)), chain_coe_iff]
      rw [Cycle.coe_eq_coe.2 hr, Cycle.chain_coe_cons, List.isChain_cons, List.isChain_append] at hc
      refine ⟨hc.2.1.imp_of_mem_imp fun x y hx hy h => hR (h.of_starEdge hvw
        (ne_of_mem_of_not_mem hx hn.1) (ne_of_mem_of_not_mem hy hn.1)), fun x hx y hy => ?_⟩
      have h₁ := (hc.1 y (List.mem_head?_append_of_mem_head? hy)).of_starEdge_new hab ha hva hvb
      have h₂ := (hc.2.2.2 x hx w (by simp)).swap.of_starEdge_new hab ha hva hvb
      rcases h₁ with ⟨rfl, h₁⟩ | ⟨rfl, h₁⟩ <;> rcases h₂ with ⟨rfl, h₂⟩ | ⟨rfl, h₂⟩
      · exact absurd (h₁.2.2.symm.trans h₂.2.2) (by decide)
      · exact hR h₁
      · exact hR h₁
      · exact absurd (h₁.2.2.symm.trans h₂.2.2) (by decide)
    · have hl : l.filter (· ≠ w) = l := List.filter_eq_self.2 fun x hx => by
        simpa using ne_of_mem_of_not_mem hx hwl
      rw [hl]
      exact hc.imp_of_mem fun x hx y hy h => hR (h.of_starEdge hvw (ne_of_mem_of_not_mem hx hwl)
        (ne_of_mem_of_not_mem hy hwl))

/-- The walls at the new vertex are those of the edge that is cut. -/
theorem isWallEdge_starEdge_iff (hab : a ≠ b) (he : {a, b} ∈ S.faces) (hw : w ∉ S.vertices) :
    IsWallEdge (S.starEdge a b w) w x ↔
      (x = a ∨ x = b) ∧ ∃ c, S.label {a, b} = some ⟨2, c⟩ := by
  have ha : a ≠ w := fun h => hw (h ▸ mem_vertices_of_mem he (by simp))
  have hb : b ≠ w := fun h => hw (h ▸ mem_vertices_of_mem he (by simp))
  have hl (hx : w ≠ x) : (S.starEdge a b w).label {w, x} = S.label {x, a, b} := by
    rw [label_starEdge, starLabel, if_neg, starParent, if_pos (by simp),
      erase_insert (by simpa using hx), singleton_union]
    simp only [insert_subset_iff, mem_insert, mem_singleton, singleton_subset_iff, ha, hb, false_or]
    exact fun h => hab (h.1.trans h.2.symm)
  constructor
  · rintro ⟨hx, c, hc⟩
    rw [hl hx] at hc
    have hx : x ∈ ({a, b} : Finset ℕ) := by
      by_contra hx
      have := S.card_le hc
      rw [card_insert_of_notMem hx, card_pair hab] at this
      exact absurd this (by norm_num)
    rw [insert_eq_of_mem hx] at hc
    exact ⟨by simpa using hx, c, hc⟩
  · rintro ⟨hx, c, hc⟩
    have hx' : w ≠ x := by rcases hx with rfl | rfl <;> [exact ha.symm; exact hb.symm]
    exact ⟨hx', c, by rw [hl hx', insert_eq_of_mem (by simpa using hx), hc]⟩

end FurtherNotions.RTDefect
