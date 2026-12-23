/-
The events of letters in a window of neighbouring strands.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidSixSurfaces

/-!
# Events in a window

Where the strands of a window have renamed colours, the events of two renamed colours at letters
there are those on the strands of the window, the rank of a strand counted from the strands of its
colour before the window; other colours have none.

* `GlFoam.Vinyl.rankEvents_window`, `GlFoam.Vinyl.rankEvents_window_eq_nil`: the events.
* `GlFoam.Vinyl.rankEvents_succ_of_injective`: one rank where the colours differ.
-/

namespace GlFoam

namespace Vinyl

variable {k k' a : ℕ} {C D : Type*} [DecidableEq C] {α β : Type*} (g : α → β)

/-- The number of strands of colour `i` before the position `a`. -/
def windowRank (i : C) (a : ℕ) (z : Fin k → C) : ℕ :=
  (Finset.univ.filter fun q : Fin k => (q : ℕ) < a ∧ z q = i).card

/-- There are at most `a` strands before the position `a`. -/
theorem windowRank_le (i : C) (a : ℕ) (z : Fin k → C) : windowRank i a z ≤ a := by
  refine (Finset.card_le_card_of_injOn (fun q : Fin k => (q : ℕ)) (t := Finset.range a)
    (fun q hq => ?_) fun _ _ _ _ e => Fin.ext e).trans (Finset.card_range a).le
  simpa using (Finset.mem_filter.1 hq).2.1

/-- The letters of a window keep the strands before it. -/
theorem windowRank_crossLevel (i : C) (x : ℕ) (b : Bool) (z : Fin k → C) :
    windowRank i a (crossLevel (a + x) b z) = windowRank i a z := by
  refine congrArg Finset.card (Finset.ext fun q => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr_right fun hq => by
    rw [crossLevel_apply_of_ne (by omega) (by omega)]

/-- With different colours on the strands every event has the first rank. -/
theorem rankEvents_succ_of_injective (i j : C) (r : ℕ) :
    ∀ (L : List (ℕ × α)) (y : Fin k → C) (bs : List Bool), Function.Injective y →
      rankEvents i j (r + 1) L y bs = []
  | [], _, _, _ => rfl
  | x :: L, y, bs, hy => by
    have no : ∀ z : Fin k → C, Function.Injective z →
        ¬ (IsPositiveAt i j x.1 z ∧ strandRank i x.1 z = r + 1) := by
      rintro z hz ⟨⟨ha, -, hi⟩, hr⟩
      obtain ⟨q, hq⟩ := Finset.card_pos.1 (show 0 < strandRank i x.1 z by omega)
      obtain ⟨-, hlt, e⟩ := Finset.mem_filter.1 hq
      obtain rfl := hz (e.trans hi.symm)
      simp at hlt
    have hz : Function.Injective (crossLevel x.1 (bs.headD false) y) := by
      unfold crossLevel
      split_ifs
      exacts [hy.comp (Equiv.injective _), hy, hy]
    simp only [rankEvents, letterEvents, no y hy, no _ hz, if_false, List.nil_append,
      rankEvents_succ_of_injective i j r L _ _ hz]

variable [DecidableEq D] {win : Fin k' → Fin k} (hwin : ∀ q, (win q : ℕ) = a + q) {f : D → C}

include hwin

/-- Strand ranks in the window. -/
theorem strandRank_window (hf : Function.Injective f) {u : D} {y : Fin k' → D} {z : Fin k → C}
    (hz : z ∘ win = f ∘ y) {x : ℕ} (hx : x + 1 < k') :
    strandRank (f u) (a + x) z = windowRank (f u) a z + strandRank u x y := by
  have hinj : Function.Injective win := fun q q' e => Fin.ext (by
    have := congrArg Fin.val e
    rw [hwin, hwin] at this
    omega)
  rw [strandRank, windowRank, strandRank,
    ← Finset.card_map ⟨win, hinj⟩ (s := Finset.univ.filter fun q : Fin k' =>
      (q : ℕ) < x + 1 ∧ y q = u), ← Finset.card_union_of_disjoint]
  · congr 1
    ext q
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hq, e⟩
      by_cases hlt : (q : ℕ) < a
      · exact .inl ⟨hlt, e⟩
      · have hq' : win ⟨(q : ℕ) - a, by omega⟩ = q := Fin.ext (by rw [hwin]; simp only; omega)
        refine .inr ⟨_, ⟨by simp only; omega, hf ?_⟩, hq'⟩
        exact (congrFun hz _).symm.trans ((congrArg z hq').trans e)
    · rintro (⟨hq, e⟩ | ⟨q', ⟨hq', rfl⟩, rfl⟩)
      · exact ⟨by omega, e⟩
      · exact ⟨by rw [hwin]; omega, congrFun hz q'⟩
  · rw [Finset.disjoint_left]
    intro q hq hq'
    simp only [Finset.mem_map, Finset.mem_filter, Function.Embedding.coeFn_mk] at hq hq'
    obtain ⟨q', -, rfl⟩ := hq'
    have := hwin q'
    omega

/-- **The events in the window.** -/
theorem rankEvents_window (hf : Function.Injective f) (u v : D) (r : ℕ) :
    ∀ (L : List (ℕ × α)), (∀ x ∈ L.map Prod.fst, x + 1 < k') → ∀ (y : Fin k' → D)
      (z : Fin k → C), z ∘ win = f ∘ y → ∀ bs : List Bool,
      rankEvents (f u) (f v) r (L.map fun x => (a + x.1, g x.2)) z bs =
        if windowRank (f u) a z ≤ r then mapEvents (Prod.map g id)
          (rankEvents u v (r - windowRank (f u) a z) L y bs) else []
  | [], _, _, _, _, _ => by simp [rankEvents, mapEvents]
  | x :: L, hL, y, z, hz, bs => by
    have hx : x.1 + 1 < k' := hL x.1 (by simp)
    have hz' : crossLevel (a + x.1) (bs.headD false) z ∘ win =
        f ∘ crossLevel x.1 (bs.headD false) y := by
      rw [crossLevel_comp_window hwin hx, hz, comp_crossLevel]
    have ih := rankEvents_window hf u v r L (fun x' hx' => hL x' (List.mem_cons_of_mem _ hx')) _ _
      hz' bs.tail
    have hpos : ∀ {y : Fin k' → D} {z : Fin k → C}, z ∘ win = f ∘ y →
        (IsPositiveAt (f u) (f v) (a + x.1) z ↔ IsPositiveAt u v x.1 y) := fun {y z} e => by
      rw [isPositiveAt_window hwin _ _ hx, e]
      simp [IsPositiveAt, hf.eq_iff]
    rw [windowRank_crossLevel] at ih
    simp only [List.map_cons, rankEvents, ih]
    simp only [letterEvents, hpos hz, hpos hz', strandRank_window hwin hf hz hx,
      strandRank_window hwin hf hz' hx, windowRank_crossLevel]
    by_cases hr : windowRank (f u) a z ≤ r
    · have e : ∀ s, (windowRank (f u) a z + s = r ↔ s = r - windowRank (f u) a z) := fun s => by
        omega
      simp only [if_pos hr, e, mapEvents, List.map_append]
      congr 1
      split_ifs <;> rfl
    · have e : ∀ s, ¬ windowRank (f u) a z + s = r := fun s => by omega
      simp [hr, e]

omit [DecidableEq D] in
/-- **Other colours have no events in the window.** -/
theorem rankEvents_window_eq_nil {i j : C} (hij : i ∉ Set.range f ∨ j ∉ Set.range f) (r : ℕ) :
    ∀ (L : List (ℕ × α)), (∀ x ∈ L.map Prod.fst, x + 1 < k') → ∀ (y : Fin k' → D)
      (z : Fin k → C), z ∘ win = f ∘ y → ∀ bs : List Bool,
      rankEvents i j r (L.map fun x => (a + x.1, g x.2)) z bs = []
  | [], _, _, _, _, _ => rfl
  | x :: L, hL, y, z, hz, bs => by
    have hx : x.1 + 1 < k' := hL x.1 (by simp)
    have hz' : crossLevel (a + x.1) (bs.headD false) z ∘ win =
        f ∘ crossLevel x.1 (bs.headD false) y := by
      rw [crossLevel_comp_window hwin hx, hz, comp_crossLevel]
    have no : ∀ {y : Fin k' → D} {z : Fin k → C}, z ∘ win = f ∘ y →
        ¬ IsPositiveAt i j (a + x.1) z := fun {y z} e hp => by
      rw [isPositiveAt_window hwin _ _ hx, e] at hp
      obtain ⟨_, ej, ei⟩ := hp
      exact hij.elim (fun h => h ⟨_, ei⟩) fun h => h ⟨_, ej⟩
    simp only [List.map_cons, rankEvents, letterEvents, no hz, no hz', false_and, if_false,
      List.nil_append, rankEvents_window_eq_nil hij r L
        (fun x' hx' => hL x' (List.mem_cons_of_mem _ hx')) _ _ hz' bs.tail]

end Vinyl

end GlFoam
