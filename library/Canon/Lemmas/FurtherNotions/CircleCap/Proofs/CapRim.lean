/-
The rim of the new interval in a capped surface.
-/
import Canon.Lemmas.FurtherNotions.CircleCap.Proofs.CapTerms

/-!
# The rim of a capped surface

## Main results

* `FurtherNotions.CircleCap.hasRim_pair`: two discs around the circle of an interval.
* `FurtherNotions.CircleCap.hasRim_single`: one disc around it.
-/

universe u

namespace FurtherNotions.CircleCap

open Equiv Perm ChainFactorization ChainFactorization.CellItem ChainFactorization.CellList

variable {L : Type u} {α β : OpenClosedBoundary L}

section Permutations

variable {σ τ : Perm ℕ} {s x q z : ℕ}

/-- A boundary circle is any set closed under going around it. -/
theorem mem_of_mem_rim {S : Set ℕ} (hS : ∀ z, z ∈ S ↔ σ (τ z) ∈ S) (hs : s ∈ S)
    (h : z ∈ rim σ τ s) : z ∈ S :=
  (rel_of_sameCycle (R := fun x y => x ∈ S ↔ y ∈ S) ⟨fun _ => .rfl, fun h => h.symm,
    fun h h' => h.trans h'⟩ hS h).1 hs

/-- A boundary circle with three corners. -/
theorem mem_rim_three (h₁ : σ (τ s) = x) (h₂ : σ (τ x) = q) (h₃ : σ (τ q) = s) :
    z ∈ rim σ τ s ↔ z = s ∨ z = x ∨ z = q := by
  have hx : x ∈ rim σ τ s := h₁ ▸ next_mem_rim_iff.2 self_mem_rim
  refine ⟨mem_of_mem_rim (S := {z | z = s ∨ z = x ∨ z = q}) (fun z => ⟨?_, ?_⟩) (.inl rfl), ?_⟩
  · rintro (rfl | rfl | rfl) <;> simp [h₁, h₂, h₃]
  · rintro (h | h | h)
    · exact .inr (.inr (τ.injective (σ.injective (h.trans h₃.symm))))
    · exact .inl (τ.injective (σ.injective (h.trans h₁.symm)))
    · exact .inr (.inl (τ.injective (σ.injective (h.trans h₂.symm))))
  · rintro (rfl | rfl | rfl)
    exacts [self_mem_rim, hx, h₂ ▸ next_mem_rim_iff.2 hx]

/-- A boundary circle with two corners. -/
theorem mem_rim_two (h₁ : σ (τ s) = x) (h₂ : σ (τ x) = s) : z ∈ rim σ τ s ↔ z = s ∨ z = x := by
  refine ⟨mem_of_mem_rim (S := {z | z = s ∨ z = x}) (fun z => ⟨?_, ?_⟩) (.inl rfl), ?_⟩
  · rintro (rfl | rfl) <;> simp [h₁, h₂]
  · rintro (h | h)
    · exact .inr (τ.injective (σ.injective (h.trans h₂.symm)))
    · exact .inl (τ.injective (σ.injective (h.trans h₁.symm)))
  · rintro (rfl | rfl)
    exacts [self_mem_rim, h₁ ▸ next_mem_rim_iff.2 self_mem_rim]

end Permutations

/-- Three steps around a disc with at least four slots. -/
theorem next_three_ne {l : CellList α β} (hn : l.slots.Nodup) {x : CellItem L _ _ _ _}
    (hx : x ∈ l) {a : ℕ} (ha : a ∈ x.word.map Prod.fst) (h4 : 4 ≤ x.word.length) :
    l.next (l.next (l.next a)) ≠ a := by
  have hw : (x.word.map Prod.fst).Nodup := by
    rw [slots_eq_flatten, List.nodup_flatten] at hn
    exact hn.1 _ (List.mem_map.2 ⟨x, hx, rfl⟩)
  have h₁ := (sameCycle_next_iff (b := l.next a) hn hx ha).1 ⟨1, by rw [zpow_one]⟩
  have h₂ := (sameCycle_next_iff (b := l.next (l.next a)) hn hx h₁).1 ⟨1, by rw [zpow_one]⟩
  rw [next_apply_of_mem_word hn hx h₂, next_apply_of_mem_word hn hx h₁,
    next_apply_of_mem_word hn hx ha]
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have h₃ := List.formPerm_pow_apply_getElem _ hw 3 i hi
  rw [pow_succ, pow_two, Perm.mul_apply, Perm.mul_apply] at h₃
  rw [h₃, Ne, hw.getElem_inj_iff, List.length_map]
  rw [List.length_map] at hi
  intro h
  rcases Nat.lt_or_ge (i + 3) x.word.length with h' | h'
  · rw [Nat.mod_eq_of_lt h'] at h
    omega
  · rw [Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt (by omega)] at h
    omega

variable {o : Fin β.numOpen} {s x y p q : ℕ} {ls lx ly lp lq : Option L} {w : ℕ × Option L}
  {P B R : List (ℕ × Option L)} {post m : CellList α β}

/-- The neighbours of the interval in its disc. -/
theorem next_of_disc (hn : m.slots.Nodup) (hm : disc ((s, ls) :: (x, lx) :: (B ++ [(y, ly)])) ∈ m) :
    m.next s = x ∧ m.next y = s :=
  ⟨next_of_infix hn hm (.refl _) (infix_double (A := []) (a := (s, ls)) (b := (x, lx)) rfl),
    next_of_infix hn hm (.refl _) (infix_wrap (a := (y, ly)) (b := (s, ls))
      (X := (s, ls) :: (x, lx) :: B) rfl rfl)⟩

/-- **Two discs around the circle** of an interval, joined by two edges. -/
theorem hasRim_pair (hm : m = disc ((s, ls) :: (x, lx) :: (B ++ [(y, ly)])) ::
      disc (w :: (P ++ (p, lp) :: (q, lq) :: R)) :: edge x p :: edge y q :: openOut o s :: post)
    (h : m.IsNodal) (hs : m.IsStable) :
    HasRim m o s ∧ (P = [] → R = [] → IsCritical m.next m.opposite s) ∧
      (P ++ R ≠ [] → ∃ c, IsPivot m.next m.opposite s q c) := by
  have hn := h.nodup_slots
  have hn' := hn
  rw [hm] at hn'
  simp only [CellList.slots, List.flatMap_cons, word, List.map_append, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append] at hn'
  have hD : disc ((s, ls) :: (x, lx) :: (B ++ [(y, ly)])) ∈ m := by simp [hm]
  have hD' : disc (w :: (P ++ (p, lp) :: (q, lq) :: R)) ∈ m := by simp [hm]
  obtain ⟨h₁, h₂⟩ := next_of_disc hn hD
  have h₃ : m.next p = q := next_of_infix hn hD' (.refl _)
    (infix_double (A := w :: P) (a := (p, lp)) (b := (q, lq)) (C := R) rfl)
  obtain ⟨h₄, h₄'⟩ := h.opposite_edge (a := x) (b := p) (by simp [hm])
  obtain ⟨h₅, h₅'⟩ := h.opposite_edge (a := y) (b := q) (by simp [hm])
  have h₆ : m.opposite s = s := h.opposite_eq_self (x := openOut o s) (by simp [hm]) rfl
  have hxy : x ≠ y := by rintro rfl; simp at hn'
  have hsx : s ≠ x := by rintro rfl; simp at hn'
  have hxp : x ≠ p := by rintro rfl; simp at hn'
  have hq : q ∉ s :: x :: (B.map Prod.fst ++ [y]) := by
    have hn'' : ((s :: x :: (B.map Prod.fst ++ [y])) ++ (w.1 :: (P.map Prod.fst ++ p :: q ::
        (R.map Prod.fst ++ (post.flatMap word).map Prod.fst)))).Nodup := by simpa using hn'
    exact fun hq => List.disjoint_of_nodup_append hn'' hq (by simp)
  have hsq : s ≠ q := fun e => hq (by simp [e])
  have hyq : y ≠ q := fun e => hq (by simp [e])
  have hrim {z : ℕ} : z ∈ rim m.next m.opposite s ↔ z = s ∨ z = x ∨ z = q :=
    mem_rim_three (by rw [h₆, h₁]) (by rw [h₄, h₃]) (by rw [h₅', h₂])
  have hleave : m.next x ∉ rim m.next m.opposite s := by
    rw [hrim]
    rintro (e | e | e)
    · exact hxy (m.next.injective (e.trans h₂.symm))
    · exact hsx (m.next.injective (h₁.trans e.symm))
    · exact hxp (m.next.injective (e.trans h₃.symm))
  have hcol : IsCollared m.next m.opposite s := by
    refine ⟨h₁.symm ▸ hleave, fun z hz hz' => ?_⟩
    rcases hrim.1 hz with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr h₁.symm
    · refine absurd ?_ hq
      simpa [word] using (sameCycle_next_iff hn hD (by simp [word])).1 hz'
  refine ⟨⟨h, hs, by simp [hm], h₆, fun z hz hz' => ?_, x, hrim.2 (by simp), hleave⟩, ?_, ?_⟩
  · rcases hrim.1 hz with rfl | rfl | rfl
    · rfl
    · exact absurd (h₄.symm.trans hz').symm hxp
    · exact absurd (h₅'.symm.trans hz') hyq
  · rintro rfl rfl
    have h₇ : m.next q = w.1 := next_of_infix hn hD' (.refl _)
      (infix_wrap (a := (q, lq)) (b := w) (X := [w, (p, lp)]) rfl rfl)
    have h₈ : m.next w.1 = p := next_of_infix hn hD' (.refl _)
      (infix_double (A := []) (a := w) (b := (p, lp)) rfl)
    refine ⟨hcol, .inr ?_⟩
    rw [h₁, h₄, h₃, h₇, h₈, h₃, h₅', h₂]
    exact ⟨rfl, rfl⟩
  · intro hPR
    refine ⟨m.next.symm p, .inner hcol (by rw [h₁, h₄, h₃]) hsq.symm
      (by rw [h₁, h₄, apply_symm_apply]) ?_⟩
    refine next_three_ne hn hD' (by simp [word]) ?_
    have := List.length_pos_iff.2 hPR
    simp only [word, List.length_append, List.length_cons] at this ⊢
    omega

/-- **One disc around the circle** of an interval, joined to itself by an edge. -/
theorem hasRim_single (hm : m = disc ((s, ls) :: (x, lx) :: (B ++ [(y, ly)])) :: edge x y ::
      openOut o s :: post) (h : m.IsNodal) (hs : m.IsStable) :
    HasRim m o s ∧ IsCritical m.next m.opposite s := by
  have hn := h.nodup_slots
  have hn' := hn
  rw [hm] at hn'
  simp only [CellList.slots, List.flatMap_cons, word, List.map_append, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append] at hn'
  have hD : disc ((s, ls) :: (x, lx) :: (B ++ [(y, ly)])) ∈ m := by simp [hm]
  obtain ⟨h₁, h₂⟩ := next_of_disc hn hD
  obtain ⟨h₄, -⟩ := h.opposite_edge (a := x) (b := y) (by simp [hm])
  have h₆ : m.opposite s = s := h.opposite_eq_self (x := openOut o s) (by simp [hm]) rfl
  have hxy : x ≠ y := by rintro rfl; simp at hn'
  have hsx : s ≠ x := by rintro rfl; simp at hn'
  have hrim {z : ℕ} : z ∈ rim m.next m.opposite s ↔ z = s ∨ z = x :=
    mem_rim_two (by rw [h₆, h₁]) (by rw [h₄, h₂])
  have hleave : m.next x ∉ rim m.next m.opposite s := by
    rw [hrim]
    rintro (e | e)
    · exact hxy (m.next.injective (e.trans h₂.symm))
    · exact hsx (m.next.injective (h₁.trans e.symm))
  refine ⟨⟨h, hs, by simp [hm], h₆, fun z hz hz' => ?_, x, hrim.2 (by simp), hleave⟩,
    ⟨h₁.symm ▸ hleave, fun z hz _ => h₁.symm ▸ hrim.1 hz⟩, .inl (by rw [h₁, h₄, h₂])⟩
  rcases hrim.1 hz with rfl | rfl
  · rfl
  · exact absurd (h₄.symm.trans hz').symm hxy

end FurtherNotions.CircleCap
