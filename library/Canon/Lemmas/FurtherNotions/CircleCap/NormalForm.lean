/-
Normal forms of a surface at an edge and at two corners of a disc.
-/
import Canon.Lemmas.FurtherNotions.CircleCap.Cut

/-!
# Normal forms of a surface

Up to order, rotation and reversal, an edge that joins two discs of a stable surface is the first
item and the discs are the next two, read from its ends; and a disc with two marked corners is the
first item, cut into two words.

## Main results

* `FurtherNotions.CircleCap.exists_isSame_edge`, `FurtherNotions.CircleCap.exists_isSame_chord`.
-/

universe w u

namespace FurtherNotions.CircleCap

open Equiv Perm ChainFactorization ChainFactorization.CellItem List

variable {K : Type w} [CommRing K] {L : Type u} {d : ℤ} {α β : OpenClosedBoundary L}
  {l : CellList α β} {a b c : ℕ}

/-- Without outgoing circles every slot lies on a disc. -/
theorem exists_disc (hβ : β.numClosed = 0) (ha : a ∈ l.slots) :
    ∃ w, disc w ∈ l ∧ a ∈ w.map Prod.fst := by
  obtain ⟨z, hz, rfl⟩ := mem_map.1 ha
  obtain ⟨x, hx, hz⟩ := mem_flatMap.1 hz
  cases x with
  | disc w => exact ⟨w, hx, mem_map_of_mem hz⟩
  | annulus c => exact (Fin.cast hβ c).elim0
  | _ => simp [word] at hz

/-- A slot with another opposite slot has an edge. -/
theorem exists_edge (hl : l.IsNodal) (ha : l.opposite a ≠ a) :
    edge a (l.opposite a) ∈ l ∨ edge (l.opposite a) a ∈ l := by
  have ha' : a ∈ l.slots := by
    by_contra h
    exact ha (opposite_apply_of_notMem hl h)
  obtain ⟨x, hx, hax⟩ := hl.exists_end ha'
  have key {c : ℕ} (h : x.ends = [c]) :
      edge a (l.opposite a) ∈ l ∨ edge (l.opposite a) a ∈ l :=
    absurd (hl.opposite_eq_self hx (a := a) (by simpa [h, eq_comm] using hax)) ha
  cases x with
  | edge p q =>
    obtain ⟨h₁, h₂⟩ := hl.opposite_edge hx
    rcases List.mem_pair.1 hax with rfl | rfl
    · exact Or.inl (h₁ ▸ hx)
    · exact Or.inr (h₂ ▸ hx)
  | closedIn | openIn | openOut => exact key rfl
  | _ => simp [ends] at hax

/-- Discs of a stable surface joined to another disc have at least three slots. -/
theorem three_le_length (hl : l.IsNodal) (hs : l.IsStable) (hβ : β.numClosed = 0)
    {w : List (ℕ × Option L)} (hw : disc w ∈ l) (ha : a ∈ w.map Prod.fst)
    (ha' : l.opposite a ∉ w.map Prod.fst) : 3 ≤ w.length := by
  by_contra h
  rcases hs w hw (by omega) (l.opposite a) a
    (exists_edge hl fun e => ha' (by rwa [e])).symm ha with h | ⟨-, c, -⟩
  · exact ha' h
  · exact (Fin.cast hβ c).elim0

/-- Reading a disc from one of its slots. -/
theorem exists_isSame_disc {pre post : CellList α β} {w : List (ℕ × Option L)}
    (hl : CellList.IsNodal (pre ++ disc w :: post)) (ha : a ∈ w.map Prod.fst) :
    ∃ la v, v.length + 1 = w.length ∧
      IsSame K d (pre ++ disc w :: post) (pre ++ disc ((a, la) :: v) :: post) := by
  obtain ⟨⟨a, la⟩, hz, rfl⟩ := mem_map.1 ha
  obtain ⟨u, v, rfl⟩ := append_of_mem hz
  exact ⟨la, v ++ u, by simp; omega, .rotate hl⟩

/-- Words with at least two letters. -/
theorem exists_eq_cons_cons {E : Type*} {v : List E} (h : 2 ≤ v.length) :
    ∃ x x' A, v = x :: x' :: A := by
  match v with
  | x :: x' :: A => exact ⟨x, x', A, rfl⟩
  | [] | [_] => simp at h

/-- An item may be moved to the front. -/
theorem exists_perm_cons {x : CellItem L _ _ _ _} (hx : x ∈ l) :
    ∃ R : CellList α β, l.Perm (x :: R) ∧ ∀ y ∈ l, y ≠ x → y ∈ R := by
  classical
  exact ⟨_, perm_cons_erase hx, fun y hy h => (mem_erase_of_ne h).2 hy⟩

/-- **The normal form at an edge** that joins two discs of a stable surface. -/
theorem exists_isSame_edge (hl : l.IsNodal) (hs : l.IsStable) (hβ : β.numClosed = 0)
    (ha : ¬ l.next.SameCycle a (l.opposite a)) : ∃ la lb x x' y y' A B, ∃ R : CellList α β,
      IsSame K d l (joined a (l.opposite a) la lb (x :: x' :: A) (y :: y' :: B) R) := by
  set b := l.opposite a with hb
  have hba : b ≠ a := fun e => ha (e ▸ .refl _ _)
  have hab : l.opposite b = a := by rw [hb, opposite_opposite hl]
  have has : a ∈ l.slots := by
    by_contra h
    exact hba (opposite_apply_of_notMem hl h)
  obtain ⟨w, hw, haw⟩ := exists_disc hβ has
  obtain ⟨w', hw', hbw'⟩ := exists_disc hβ (hl.opposite_mem_slots has)
  have hbw : b ∉ w.map Prod.fst := fun h => ha ((sameCycle_next_iff hl.nodup_slots hw haw).2 h)
  have haw' : a ∉ w'.map Prod.fst := fun h =>
    ha ((sameCycle_next_iff hl.nodup_slots hw' hbw').2 h).symm
  have hww : disc w' ≠ (disc w : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen)
      (Fin β.numOpen)) := by
    rintro ⟨⟩
    exact haw' haw
  have h₁ := three_le_length hl hs hβ hw haw hbw
  have h₂ := three_le_length hl hs hβ hw' hbw' (by rwa [hab])
  -- the edge in front
  obtain ⟨R, hR, hR'⟩ : ∃ R : CellList α β, IsSame K d l (edge a b :: R) ∧
      ∀ v, disc v ∈ l → disc v ∈ R := by
    rcases exists_edge hl hba with he | he
    · obtain ⟨R, p, hR⟩ := exists_perm_cons he
      exact ⟨R, .perm hl p, fun v hv => hR _ hv (by simp)⟩
    · obtain ⟨R, p, hR⟩ := exists_perm_cons he
      exact ⟨R, (IsSame.perm hl p).trans (.reverse (pre := []) (hl.of_perm p)),
        fun v hv => hR _ hv (by simp)⟩
  obtain ⟨R₁, p₁, h₃⟩ := exists_perm_cons (hR' w hw)
  obtain ⟨R₂, p₂, -⟩ := exists_perm_cons (h₃ _ (hR' w' hw') hww)
  have h₄ := hR.trans (.perm hR.right ((p₁.trans (p₂.cons _)).cons _))
  obtain ⟨la, v, hv, h₅⟩ := exists_isSame_disc (K := K) (d := d) (pre := [edge a b])
    h₄.right haw
  obtain ⟨lb, v', hv', h₆⟩ := exists_isSame_disc (K := K) (d := d)
    (pre := [edge a b, disc ((a, la) :: v)]) h₅.right hbw'
  obtain ⟨x, x', A, rfl⟩ := exists_eq_cons_cons (v := v) (by omega)
  obtain ⟨y, y', B, rfl⟩ := exists_eq_cons_cons (v := v') (by omega)
  exact ⟨la, lb, x, x', y, y', A, B, R₂, (h₄.trans h₅).trans h₆⟩

/-- **The normal form at two corners** of one disc that are no neighbours. -/
theorem exists_isSame_chord (hl : l.IsNodal) (hβ : β.numClosed = 0)
    (h : l.next.SameCycle b c) (hbc : b ≠ c) (hb : l.next b ≠ c) (hc : l.next c ≠ b) :
    ∃ lb lc y' x' A B, ∃ R : CellList α β,
      IsSame K d l (disc ((c, lc) :: x' :: A ++ (b, lb) :: y' :: B) :: R) := by
  have hbs : b ∈ l.slots := by
    by_contra h'
    exact hbc (h.eq_of_left (CellList.next_apply_of_notMem h'))
  obtain ⟨w, hw, hbw⟩ := exists_disc hβ hbs
  have hcw := (sameCycle_next_iff hl.nodup_slots hw hbw).1 h
  obtain ⟨R, p, -⟩ := exists_perm_cons hw
  obtain ⟨lc, v, hv, h₁⟩ := exists_isSame_disc (K := K) (d := d) (pre := []) (hl.of_perm p) hcw
  have h₂ := (IsSame.perm hl p).trans h₁
  have hn := h₂.right.nodup_slots
  have hD : disc ((c, lc) :: v) ∈ (disc ((c, lc) :: v) :: R : CellList α β) := mem_cons_self
  rw [← h₂.next_eq] at h hb hc
  have hbv := (sameCycle_next_iff hn hD (by simp [word])).1 h.symm
  obtain ⟨⟨b, lb⟩, hz, rfl⟩ := mem_map.1 ((mem_cons.1 hbv).resolve_left hbc)
  obtain ⟨A, B, rfl⟩ := append_of_mem hz
  obtain ⟨x, A, rfl⟩ : ∃ x A', A = x :: A' := by
    match A with
    | x :: A => exact ⟨x, A, rfl⟩
    | [] => exact absurd (CellList.next_of_infix hn hD (.refl _)
        (infix_double (A := []) (C := B) rfl)) hc
  obtain ⟨y, B, rfl⟩ : ∃ y B', B = y :: B' := by
    match B with
    | y :: B => exact ⟨y, B, rfl⟩
    | [] => exact absurd (CellList.next_of_infix hn hD (.refl _)
        (infix_wrap (a := (b, lb)) (b := (c, lc)) (X := (c, lc) :: x :: A)
          (T := x :: A ++ [(b, lb)]) rfl rfl)) hb
  exact ⟨lb, lc, y, x, A, B, R, h₂⟩

end FurtherNotions.CircleCap
