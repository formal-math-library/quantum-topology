/-
Automorphisms of the order of a simply connected one-manifold.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafTurns
import Mathlib.Algebra.Order.Group.End

/-!
# Automorphisms of leaf orders

An automorphism of a leaf order without fixed point moves some point along a path that leaves the
point and arrives at its image in the same direction.  The path may turn in between; if it does for
one point, no point is comparable with its image, and the automorphism *alternates*.

## Main definitions

* `LeafOrder.Alternates g`: no point is comparable with its image under `g`.

## Main statements

* `LeafOrder.exists_nested`: the point can be chosen among the fixed points of an automorphism that
  commutes with the given one.
-/

namespace FurtherProofs.GraphManifold.LeafOrder

universe u

variable {L : Type u} [PartialOrder L] {l m p q t x y z w : L} {n k : ℕ}

theorem Zigzag.map (g : L ≃o L) (h : Zigzag n x y) : Zigzag n (g x) (g y) := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact .step (h.imp (g.monotone ·) (g.monotone ·)) ih

theorem Facing.map (g : L ≃o L) (h : Facing p q) : Facing (g p) (g q) := by
  obtain ⟨h, t, ht, h'⟩ := h
  refine ⟨g.injective.ne h, g t, g.lt_iff_lt.2 ht, fun w hw => ?_⟩
  obtain ⟨w, rfl⟩ := g.surjective w
  rw [g.lt_iff_lt, g.lt_iff_lt, h' w (g.le_iff_le.1 hw)]

theorem Zigzag.toDual (h : Zigzag n x y) :
    Zigzag n (OrderDual.toDual x) (OrderDual.toDual y) := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact .step (Or.symm h) ih

theorem Zigzag.ofDual {x y : Lᵒᵈ} (h : Zigzag n x y) :
    Zigzag n (OrderDual.ofDual x) (OrderDual.ofDual y) := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact .step (Or.symm h) ih

variable [IsLeafOrder L]

theorem above_map (g : L ≃o L) : Above (g l) (g m) ↔ Above l m := by
  refine (above_iff_mem (U := {m | Above (g l) (g m)}) ⟨fun m h => ?_, fun m h => ?_, ?_⟩).symm
  · exact above_of_lt (g.lt_iff_lt.2 h)
  · exact not_above_of_le (g.monotone h)
  · exact fun a b h h' => above_congr (g.monotone h) (by simpa using h')

theorem below_map (g : L ≃o L) : Below (g l) (g m) ↔ Below l m :=
  and_congr g.injective.ne_iff (not_congr (above_map g))

theorem Nested.map (g : L ≃o L) (h : Nested x y) : Nested (g x) (g y) :=
  ⟨(above_map g).2 h.1, (below_map g).2 h.2⟩

theorem Turn.map (g : L ≃o L) (h : Turn x m p q) : Turn (g x) (g m) (g p) (g q) :=
  ⟨g.monotone h.le, (above_map g).2 h.above, h.facing.map g, mt (above_map g).1 h.not_above⟩

/-- A point that is moved sideways can be replaced by one that is moved along an axis, or by one
where the path turns: either the path turns only there, or its part between the first and the last
turn is shorter and begins downwards. -/
theorem exists_nested_or_zigzag (g a : L ≃o L) (hag : ∀ y, a (g y) = g (a y)) (hax : a x = x)
    (hn : Zigzag n x (g x)) (hmin : ∀ k < n, ¬ Zigzag k x (g x)) (h₁ : Above x (g x))
    (h₂ : Above (g x) x) : ∃ s, a s = s ∧
      (Nested s (g s) ∨ Nested (g s) s ∨ (x ≤ s ∧ Facing s (g s)) ∨
        (∃ t, x ≤ t ∧ s ≤ t) ∧ Below s (g s) ∧ ∃ k, k + 2 ≤ n ∧ Zigzag k s (g s)) := by
  obtain ⟨p, p', hp⟩ := exists_turn_of_above h₁ fun h => not_above_of_le h h₂
  obtain ⟨q, q', hq⟩ := exists_turn_of_above h₂ fun h => not_above_of_le h h₁
  obtain ⟨hap, hap'⟩ : a p = p ∧ a p' = p' := by
    have h := hp.map a
    rw [hag, hax] at h
    exact h.unique hp
  obtain ⟨haq, haq'⟩ : a q = q ∧ a q' = q' := by
    have h := hq.map a
    rw [hag, hax] at h
    exact h.unique hq
  have hgx : g x ≤ g p := g.monotone hp.le
  by_cases hpq : g p = q
  · by_cases hqp' : q = p'
    · exact ⟨p, hap, .inr (.inr (.inl ⟨hp.le, hpq.trans hqp' ▸ hp.facing⟩))⟩
    have hpx : Above p' x := hp.facing.symm.above_of_not_above (not_above_of_le hp.le)
    have hqlt : ¬ q < p' := fun h => h.not_ge (hq.le_of_above (hq.le.trans h.le) hpx)
    have hbelow {t} (ht : q < t) : Below p' t := by
      refine ⟨fun e => hqlt (e ▸ ht), fun h => ?_⟩
      have hq' : ¬ Above p' q := fun h => by
        have h₃ := (le_and_lt_of_cmp (.inl hq.le) hp.not_above h).2
        obtain ⟨w, -, hw, hwq⟩ := hp.facing.symm.exists_le h₃
        exact not_above_of_le (hp.le.trans (hw.le.trans hwq)) hq.above
      exact hqlt ((le_and_lt_of_cmp (.inl ht.le) hq' h).1.lt_of_ne hqp')
    have hfac : Facing q (g p') := hpq ▸ hp.facing.map g
    have hbp : Below p' (g p') := by
      obtain ⟨-, t, ht, h⟩ := hfac
      exact (hbelow ht).mono ((h t le_rfl).1 ht).le
    by_cases hpq' : g p' = q'
    · obtain ⟨k, hk, h⟩ := (hp.eq_or_zigzag hq hn hmin).resolve_left hqp'
      obtain ⟨-, t, ht, h'⟩ := hp.facing
      exact ⟨p', hap', .inr (.inr (.inr ⟨⟨t, hp.le.trans ht.le, ((h' t le_rfl).1 ht).le⟩, hbp, k,
        hk, hpq' ▸ h⟩))⟩
    have hgx' : Above (g p') x :=
      (hq.facing.symm.trans hfac (Ne.symm hpq')).symm.above_of_not_above hq.not_above
    exact ⟨p', hap', .inr (.inl ⟨(above_iff_of_below hbp hpx).1 hgx', hbp⟩)⟩
  by_cases h : Above (g p) x
  · obtain ⟨y, rfl⟩ := g.surjective q
    have hpy : p < y := g.lt_iff_lt.1 ((hq.le_of_above hgx h).lt_of_ne hpq)
    have hy : Above (g y) y := hq.above.mono (hp.le.trans hpy.le)
    refine ⟨y, g.injective ((hag y).symm.trans haq), .inr (.inl ⟨hy, hy.ne.symm, fun h' => ?_⟩)⟩
    have hy' : ¬ Above y (g x) := fun h => hpy.not_ge (hp.le_of_above (hp.le.trans hpy.le) h)
    exact not_above_of_le (le_and_lt_of_cmp (.inl hq.le) hy' h').2.le hy
  · have h' : Above p (g p) := hp.above.mono hgx
    refine ⟨p, hap, .inl ⟨h', h'.ne.symm, fun h'' => ?_⟩⟩
    exact not_above_of_le (le_and_lt_of_cmp (.inl hp.le) h h'').2.le h'

open OrderDual in
theorem nested_toDual : Nested (toDual x) (toDual y) ↔ Nested y x := by
  rw [Nested, above_toDual, below_toDual, and_comm, Nested]

open OrderDual in
/-- An automorphism `g` moves some point along a path that leaves the point and arrives at its image
in the same direction, or it exchanges points that are not separated, or it has a fixed point.  The
point can be chosen among the fixed points of an automorphism `a` that commutes with `g`. -/
theorem exists_nested (g a : L ≃o L) (hag : ∀ y, a (g y) = g (a y)) (hax : a x = x) :
    ∃ s, a s = s ∧ (g s = s ∨ Nested s (g s) ∨ Nested (g s) s ∨ Facing s (g s) ∨
      Facing (toDual s) (toDual (g s))) := by
  obtain ⟨n, hn⟩ := exists_zigzag x (g x)
  induction n using Nat.strong_induction_on generalizing x with | _ n ih
  by_cases hmin : ∀ k < n, ¬ Zigzag k x (g x)
  swap
  · push Not at hmin
    obtain ⟨k, hk, h⟩ := hmin
    exact ih k hk hax h
  rcases eq_or_above_or_below x (g x) with h₁ | h₁ | h₁
  · exact ⟨x, hax, .inl h₁⟩
  · rcases eq_or_above_or_below (g x) x with h₂ | h₂ | h₂
    · exact ⟨x, hax, .inl h₂.symm⟩
    · obtain ⟨s, hs, h | h | ⟨-, h⟩ | ⟨-, -, k, hk, h⟩⟩ :=
        exists_nested_or_zigzag g a hag hax hn hmin h₁ h₂
      · exact ⟨s, hs, .inr (.inl h)⟩
      · exact ⟨s, hs, .inr (.inr (.inl h))⟩
      · exact ⟨s, hs, .inr (.inr (.inr (.inl h)))⟩
      · exact ih k (by omega) hs h
    · exact ⟨x, hax, .inr (.inl ⟨h₁, h₂⟩)⟩
  · rcases eq_or_above_or_below (g x) x with h₂ | h₂ | h₂
    · exact ⟨x, hax, .inl h₂.symm⟩
    · exact ⟨x, hax, .inr (.inr (.inl ⟨h₂, h₁⟩))⟩
    · obtain ⟨s, hs, h | h | ⟨-, h⟩ | ⟨-, -, k, hk, h⟩⟩ :=
        exists_nested_or_zigzag (x := toDual x) (n := n)
          g.dual a.dual hag hax hn.toDual (fun k hk h => hmin k hk h.ofDual)
          (above_toDual (m := g x) |>.2 h₁) (above_toDual (l := g x) |>.2 h₂)
      · exact ⟨s, hs, .inr (.inr (.inl (nested_toDual.1 h)))⟩
      · exact ⟨s, hs, .inr (.inl (nested_toDual.1 h))⟩
      · exact ⟨s, hs, .inr (.inr (.inr (.inr h)))⟩
      · exact ih k (by omega) hs h.ofDual

/-- Near a point that faces its image, points are comparable with their images. -/
theorem Facing.exists_cmp {g a : L ≃o L} (h : Facing p (g p)) (ha : a p = p) :
    ∃ t, Cmp t (a t) ∧ Cmp t (g t) := by
  obtain ⟨-, u, hu, h⟩ := h
  have hgu : p < g.symm u := g.lt_symm_apply.2 ((h u le_rfl).1 hu)
  have hau : p < a.symm u := a.lt_symm_apply.2 (ha.trans_lt hu)
  obtain ⟨v, hv, hvu, hvg⟩ := IsLeafOrder.exists_le_le hu hgu
  obtain ⟨t, ht, htv, hta⟩ := IsLeafOrder.exists_le_le hv hau
  have htu : t ∈ Set.Icc p u := ⟨ht.le, htv.trans hvu⟩
  have hgt : g t ≤ u := g.le_symm_apply.1 (htv.trans hvg)
  refine ⟨t, cmp_of_mem_Icc htu ⟨?_, a.le_symm_apply.1 hta⟩, cmp_of_mem_Icc htu ⟨?_, hgt⟩⟩
  · exact ha.ge.trans (a.monotone ht.le)
  · exact ((h _ hgt).2 (g.lt_iff_lt.2 ht)).le

/-- No point is comparable with its image under `g`. -/
def Alternates (g : L ≃o L) : Prop := ∀ x, ¬ Cmp x (g x)

/-- A zigzag of `n` intervals passes at most `n` points of a nested sequence without comparable
neighbours. -/
theorem Zigzag.not_above {s : ℤ → L} (hs : ∀ k, Nested (s k) (s (k + 1)))
    (hno : ∀ k, ¬ s k ≤ s (k + 1)) (h : Zigzag n x y) {i : ℤ} (hi : ¬ Above (s i) x) :
    ¬ Above (s (i + n)) y := by
  induction h generalizing i with
  | refl => rwa [Nat.cast_zero, add_zero]
  | @step n x y z h _ ih =>
    rw [Nat.cast_succ, add_comm (n : ℤ) 1, ← add_assoc]
    refine ih fun h' => ?_
    have h₁ := le_and_lt_of_cmp h hi ((hs i).above h')
    have h₂ := le_and_lt_of_cmp h (fun h => hi ((hs i).above h)) h'
    rcases cmp_of_mem_Icc ⟨h₁.1, h₁.2.le⟩ ⟨h₂.1, h₂.2.le⟩ with h | h
    exacts [hno i h, not_above_of_le h (hs i).1]

/-- Every point lies between two neighbours of such a sequence. -/
theorem exists_above_and_not {s : ℤ → L} (hs : ∀ k, Nested (s k) (s (k + 1)))
    (hno : ∀ k, ¬ s k ≤ s (k + 1)) (x : L) : ∃ k, Above (s k) x ∧ ¬ Above (s (k + 1)) x := by
  obtain ⟨n, hn⟩ := exists_zigzag (s 0) x
  have h₁ : ¬ Above (s n) x := by simpa using hn.not_above hs hno not_above_self
  have h₂ : Above (s (-n - 1)) x := by
    by_contra h
    have h' := hn.symm.not_above hs hno h
    rw [sub_add_eq_add_sub, neg_add_cancel, zero_sub] at h'
    exact h' (hs (-1)).1
  by_contra! h
  exact h₁ (Int.leInduction h₂ (fun k _ hk => h k hk) n (by omega))

/-- If `g` moves one point along a path with turns, then it alternates. -/
theorem alternates_of_nested {g : L ≃o L} (h : Nested x (g x)) (hx : ¬ x ≤ g x) :
    Alternates g := by
  intro y hy
  have hs (k : ℤ) : (g ^ (k + 1)) x = (g ^ k) (g x) := by rw [zpow_add_one]; rfl
  have hs' (k : ℤ) : (g ^ (k + 1)) x = g ((g ^ k) x) := by rw [add_comm, zpow_one_add]; rfl
  have hno (k : ℤ) : ¬ (g ^ k) x ≤ (g ^ (k + 1)) x := by rwa [hs, (g ^ k).le_iff_le]
  obtain ⟨k, hk, hk'⟩ := exists_above_and_not (s := fun k => (g ^ k) x)
    (fun k => (hs k).symm ▸ h.map (g ^ k)) hno y
  have h₁ : Above ((g ^ (k + 1)) x) (g y) := by rwa [hs', above_map]
  have h₂ := le_and_lt_of_cmp hy hk' h₁
  refine hno (k + 1) (h₂.2.le.trans ?_)
  rw [hs' (k + 1)]
  exact g.monotone h₂.1

end FurtherProofs.GraphManifold.LeafOrder
