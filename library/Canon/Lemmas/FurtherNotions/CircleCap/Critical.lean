/-
Normal forms of the surfaces without partner in the pairing at a rim.
-/
import Canon.Lemmas.FurtherNotions.CircleCap.Partner
import Canon.Lemmas.FurtherNotions.CircleCap.CutRim

/-!
# Surfaces without partner

In a surface without partner the boundary circle lies inside one disc, or between one disc and a
triangle.

## Main results

* `FurtherNotions.CircleCap.exists_isSame_critical`: the two normal forms.
-/

universe w u

noncomputable section

namespace FurtherNotions.CircleCap

open Equiv Perm ChainFactorization ChainFactorization.CellItem List

variable {K : Type w} [CommRing K] {L : Type u} {d : ℤ} {α β : OpenClosedBoundary L}
  {l : CellList α β} {a s : ℕ} {o : Fin β.numOpen}

/-- An edge in front. -/
theorem exists_isSame_cons_edge (hl : l.IsNodal) (ha : l.opposite a ≠ a) : ∃ R : CellList α β,
    IsSame K d l (edge a (l.opposite a) :: R) ∧ ∀ x ∈ l, a ∉ x.ends → x ∈ R := by
  rcases exists_edge hl ha with he | he
  · obtain ⟨R, p, hR⟩ := exists_perm_cons he
    exact ⟨R, .perm hl p, fun x hx hax => hR x hx (by rintro rfl; simp [ends] at hax)⟩
  · obtain ⟨R, p, hR⟩ := exists_perm_cons he
    exact ⟨R, (IsSame.perm hl p).trans (.reverse (pre := []) (hl.of_perm p)),
      fun x hx hax => hR x hx (by rintro rfl; simp [ends] at hax)⟩

/-- A disc with at least three slots, read from the slot `s`, ends with the slot before `s`. -/
theorem exists_isSame_last {pre post : CellList α β} {w : List (ℕ × Option L)}
    (hl : CellList.IsNodal (pre ++ disc w :: post)) (hs : s ∈ w.map Prod.fst) {x y : ℕ}
    (hx : CellList.next (pre ++ disc w :: post) s = x)
    (hy : CellList.next (pre ++ disc w :: post) y = s) (hxs : x ≠ s) (hxy : x ≠ y) :
    ∃ ls lx ly B, IsSame K d (pre ++ disc w :: post)
      (pre ++ disc ((s, ls) :: (x, lx) :: (B ++ [(y, ly)])) :: post) := by
  obtain ⟨ls, v, -, h⟩ := exists_isSame_disc (K := K) (d := d) hl hs
  have hn := h.right.nodup_slots
  have hD : disc ((s, ls) :: v) ∈ pre ++ disc ((s, ls) :: v) :: post := by simp
  rw [← h.next_eq] at hx hy
  match v with
  | [] =>
    rw [CellList.next_of_infix hn hD (.refl _) (infix_wrap (X := []) rfl rfl)] at hx
    exact absurd hx.symm hxs
  | (x₁, lx) :: v =>
    rw [CellList.next_of_infix hn hD (.refl _) (infix_double (A := []) rfl)] at hx
    obtain rfl : x₁ = x := hx
    rcases eq_nil_or_concat' v with rfl | ⟨B, ⟨y₁, ly⟩, rfl⟩
    · refine absurd ?_ hxy
      refine (CellList.next (pre ++ disc [(s, ls), (x₁, lx)] :: post)).injective ?_
      rw [hy, CellList.next_of_infix hn hD (.refl _)
        (infix_wrap (a := (x₁, lx)) (b := (s, ls)) (X := [(s, ls)]) rfl rfl)]
    · obtain rfl : y₁ = y := by
        refine (CellList.next
          (pre ++ disc ((s, ls) :: (x₁, lx) :: (B ++ [(y₁, ly)])) :: post)).injective ?_
        rw [hy, CellList.next_of_infix hn hD (.refl _) (infix_wrap (a := (y₁, ly)) (b := (s, ls))
          (X := (s, ls) :: (x₁, lx) :: B) rfl rfl)]
      exact ⟨ls, lx, ly, B, h⟩

/-- The brane before a slot of a disc. -/
theorem labelBefore_eq (hl : l.IsNodal) {A C : List (ℕ × Option L)} {a b : ℕ × Option L}
    (h : disc (A ++ a :: b :: C) ∈ l) : l.labelBefore b.1 = a.2 := by
  rw [← CellList.next_of_infix hl.nodup_slots h (.refl _) (infix_double rfl),
    CellList.labelBefore_next, CellList.labelAfter_eq hl.nodup_slots h (v := a.2) (by simp [word])]

/-- **The circle of a surface without partner** lies inside one disc, or between one disc and a
triangle. -/
theorem exists_isSame_critical {b : L} (h₁ : β.src o = b) (h₂ : β.tgt o = b) (hβ : β.numClosed = 0)
    (hl : HasRim l o s) (hc : IsCritical l.next l.opposite s) :
    (∃ x y lx B, ∃ R : CellList α β, IsSame K d l
      (disc ((s, some b) :: (x, lx) :: (B ++ [(y, some b)])) :: edge x y :: openOut o s :: R)) ∨
    ∃ x x' y y' w lw lB B, ∃ R : CellList α β, IsSame K d l
      (disc [(w, lw), (x', some b), (y', lB)] ::
        disc ((s, some b) :: (x, lw) :: (B ++ [(y, some b)])) :: edge x x' :: edge y y' ::
          openOut o s :: R) := by
  have hS := hl.isNodal
  have hs := hl.isAlone.opposite_self
  have hτ := opposite_opposite hS
  obtain ⟨v, hv, hsv⟩ := exists_disc hβ hl.mem_slots
  have hx : l.next s ∈ rim l.next l.opposite s := next_self_mem_rim hs
  have hxs : l.next s ≠ s := fun e => hc.isCollared.1 (by rw [e, e]; exact self_mem_rim)
  have hxx : l.opposite (l.next s) ≠ l.next s := fun e => hxs (hl.isAlone.eq_of_opposite _ hx e)
  obtain ⟨R₁, e₁, hR₁⟩ := exists_isSame_cons_edge (K := K) (d := d) hS hxx
  have ho₁ := hR₁ _ hl.openOut_mem (by simpa [ends] using hxs)
  have hv₁ := hR₁ _ hv (by simp [ends])
  -- the branes at the interval
  have key {x y : ℕ} {ls lx ly : Option L} {B : List (ℕ × Option L)} {l' : CellList α β}
      (h' : l'.IsNodal) (ho : openOut o s ∈ l')
      (hD : disc ((s, ls) :: (x, lx) :: (B ++ [(y, ly)])) ∈ l') : ls = some b ∧ ly = some b := by
    obtain ⟨h₃, h₄⟩ := h'.openOut_labels o s ho
    rw [CellList.labelAfter_eq h'.nodup_slots hD (v := ls) (by simp [word]), h₁] at h₄
    have := labelBefore_eq_lastBrane h' (z := (s, ls)) (by simp) hD
    rw [h₃, h₂] at this
    exact ⟨h₄, by simpa [lastBrane, getLast?_cons] using this.symm⟩
  by_cases h₀ : l.next (l.opposite (l.next s)) = s
  · obtain ⟨R₂, p₂, hR₂⟩ := exists_perm_cons hv₁
    obtain ⟨R₃, p₃, -⟩ := exists_perm_cons (hR₂ _ ho₁ (by simp))
    have e₂ := e₁.trans (.perm e₁.right (l' := disc v :: edge (l.next s) (l.opposite (l.next s)) ::
      openOut o s :: R₃) (((p₂.trans (p₃.cons _)).cons _).trans (Perm.swap _ _ _)))
    obtain ⟨ls, lx, ly, B, e₃⟩ := exists_isSame_last (K := K) (d := d) (pre := []) (x := l.next s)
      (y := l.opposite (l.next s)) e₂.right hsv (DFunLike.congr_fun e₂.next_eq s)
      ((DFunLike.congr_fun e₂.next_eq _).trans h₀) hxs hxx.symm
    obtain ⟨rfl, rfl⟩ := key e₃.right (by simp) mem_cons_self
    exact Or.inl ⟨_, _, lx, B, R₃, e₂.trans e₃⟩
  · obtain ⟨h, h'⟩ := hc.eq.resolve_left h₀
    generalize hx₁ : l.next s = x at *
    generalize hx₂ : l.opposite x = x' at *
    generalize hy₁ : l.next x' = y' at *
    generalize hw₁ : l.next y' = w at *
    generalize hy₂ : l.opposite y' = y at *
    have hy : y' ∈ rim l.next l.opposite s := by rw [← hy₁, ← hx₂, next_mem_rim_iff]; exact hx
    have hyy : y ≠ y' := fun e => h₀ (hl.isAlone.eq_of_opposite _ hy (hy₂.trans e))
    have hx' : x' ∉ rim l.next l.opposite s := by
      rw [← hx₂, opposite_mem_rim_iff hτ, ← hx₁]
      exact hc.isCollared.1
    have hw : l.next w = x' := l.next.injective (h.trans hy₁.symm)
    have hxy : x ≠ y := fun e => hc.isCollared.1 (by rw [hx₁, e, h']; exact self_mem_rim)
    have hsy : ¬ l.next.SameCycle s y' := fun e => by
      rcases hc.isCollared.2 _ hy e with e | e
      · exact h₀ e
      · have : x' = s := l.next.injective (hy₁.trans e)
        exact hxs (by rw [← hτ x, hx₂, this, hs])
    have hyx : y' ≠ x := fun e => hsy ⟨1, by rw [zpow_one, hx₁, e]⟩
    have hyx' : y' ≠ x' := fun e => hx' (e ▸ hy)
    have hy₃ : l.opposite y = y' := by rw [← hy₂, hτ]
    obtain ⟨t, ht, hyt⟩ := exists_disc hβ (a := y') (by
      by_contra h₃
      exact hyy (hy₂.symm.trans (opposite_apply_of_notMem hS h₃)))
    have hwt := (sameCycle_next_iff hS.nodup_slots ht hyt).1 ⟨1, by rw [zpow_one, hw₁]⟩
    have htv : disc t ≠ (disc v : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen)
        (Fin β.numOpen)) := by
      rintro ⟨⟩
      exact hsy ((sameCycle_next_iff hS.nodup_slots hv hsv).2 hyt)
    obtain ⟨R₂, e₂, hR₂⟩ := exists_isSame_cons_edge (K := K) (d := d) (a := y) e₁.right
      (by rw [e₁.opposite_eq, hy₃]; exact hyy.symm)
    rw [e₁.opposite_eq, hy₃] at e₂
    obtain ⟨R₃, p₃, hR₃⟩ := exists_perm_cons (hR₂ _ (mem_cons_of_mem _ (hR₁ _ ht (by simp [ends])))
      (by simp [ends]))
    obtain ⟨R₄, p₄, hR₄⟩ := exists_perm_cons (hR₃ _ (hR₂ _ (mem_cons_of_mem _ hv₁)
      (by simp [ends])) htv.symm)
    obtain ⟨R₅, p₅, hR₅⟩ := exists_perm_cons (hR₄ _ (hR₃ _ (hR₂ _ mem_cons_self (by
      simp only [ends, mem_cons, not_mem_nil, or_false, not_or]
      exact ⟨hxy.symm, fun e => hyx (by rw [← hy₃, e, ← hx₂, hτ])⟩)) (by simp)) (by simp))
    obtain ⟨R₆, p₆, -⟩ := exists_perm_cons (hR₅ _ (hR₄ _ (hR₃ _ (hR₂ _ (mem_cons_of_mem _ ho₁) (by
      simp only [ends, mem_singleton]
      exact fun e => h₀ (by rw [← hy₃, e, hs]))) (by simp)) (by simp)) (by simp))
    have e₃ := (e₁.trans e₂).trans (.perm e₂.right (l' := disc t :: disc v :: edge x x' ::
      edge y y' :: openOut o s :: R₆) (((p₃.trans ((p₄.trans ((p₅.trans (p₆.cons _)).cons _)).cons
        _)).cons _).trans (perm_middle (l₁ := [disc t, disc v, edge x x'])).symm))
    obtain ⟨lw, lx', lB, B', e₄⟩ := exists_isSame_last (K := K) (d := d) (pre := []) (x := x')
      (y := y') e₃.right hwt ((DFunLike.congr_fun e₃.next_eq w).trans hw)
      ((DFunLike.congr_fun e₃.next_eq y').trans hw₁)
      (fun e => hyx' (by rw [← hy₁]; exact (congrArg _ e).trans hw)) hyx'.symm
    have e₅ := e₃.trans e₄
    have hn := e₅.right.nodup_slots
    obtain rfl : B' = [] := by
      match B' with
      | [] => rfl
      | z :: B' =>
        have := CellList.next_of_infix hn mem_cons_self (.refl _)
          (infix_double (a := (x', lx')) (b := z) (A := [(w, lw)]) (C := B' ++ [(y', lB)]) rfl)
        have hz := this.symm.trans ((DFunLike.congr_fun e₅.next_eq x').trans hy₁)
        simp [CellList.slots, word, hz] at hn
    obtain ⟨ls, lx, ly, B, e₆⟩ := exists_isSame_last (K := K) (d := d)
      (pre := [disc [(w, lw), (x', lx'), (y', lB)]]) (x := x) (y := y) e₅.right hsv
      ((DFunLike.congr_fun e₅.next_eq s).trans hx₁)
      ((DFunLike.congr_fun e₅.next_eq y).trans (hy₂ ▸ h')) hxs hxy
    have e₇ := e₅.trans e₆
    obtain ⟨rfl, rfl⟩ := key e₇.right (by simp) (mem_cons_of_mem _ mem_cons_self)
    have hn := e₇.right.nodup_slots
    obtain ⟨h₃, h₄⟩ := e₇.right.edge_labels x x' (by simp)
    rw [CellList.labelAfter_eq hn (mem_cons_of_mem _ mem_cons_self) (v := lx) (by simp [word]),
      labelBefore_eq e₇.right (A := []) (a := (w, lw)) (b := (x', lx')) mem_cons_self] at h₃
    rw [CellList.labelAfter_eq hn mem_cons_self (v := lx') (by simp [word]),
      labelBefore_eq e₇.right (A := []) (a := (s, some b)) (b := (x, lx))
        (mem_cons_of_mem _ mem_cons_self)] at h₄
    subst h₃ h₄
    exact Or.inr ⟨x, x', y, y', w, lx, lB, B, R₆, e₇⟩

end FurtherNotions.CircleCap

end
