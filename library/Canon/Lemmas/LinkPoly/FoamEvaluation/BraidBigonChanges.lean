/-
The changes of colours round the two cycles of a bigon.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidBigonColouring

/-!
# Changes round a bigon

A colouring of the resolution with the last row smoothed changes by the colour on the right of
the bigon to one of the collapsed web; one with two thick edges does so as well.  Two colourings
change to one of the collapsed web exactly if the second is the first with an exchange or none.

* `GlFoam.BraidDrawing.IsBigon.thickness_changes`: the thicknesses along the two cycles.
* `GlFoam.BraidDrawing.IsBigon.exists_changes`: the colouring of the collapsed web.
* `GlFoam.BraidDrawing.IsBigon.eq_of_changes`: the converse.
-/

namespace GlFoam

namespace BraidDrawing

variable {m : ℕ} {w : List (Fin (m - 1) × Bool)} {N : ℕ} {c c' : Fin w.length}
  {r r' : (diagram w).State}

/-- The flow of a walk with different pieces on one of its steps. -/
theorem walkFlow_of_mem {l : List ((diagram w).Piece × Bool)}
    (hinj : Function.Injective fun j => (walkOf w c l j).1) {x : (diagram w).Piece} {b : Bool}
    (hx : (x, b) ∈ (ladderPiece w c 5, false) :: l) :
    (diagram w).walkFlow (walkOf w c l) x = bif b then 1 else -1 := by
  obtain ⟨j, hj⟩ := List.get_of_mem hx
  have e : walkOf w c l j = (x, b) := hj
  simpa [e] using (diagram w).walkFlow_apply (w := walkOf w c l) hinj j

/-- A walk has no flow on a piece that is not in it. -/
theorem walkFlow_eq_zero {l : List ((diagram w).Piece × Bool)} {x : (diagram w).Piece}
    (hx : ∀ s ∈ (ladderPiece w c 5, false) :: l, s.1 ≠ x) :
    (diagram w).walkFlow (walkOf w c l) x = 0 :=
  (diagram w).walkFlow_of_notMem fun j =>
    hx _ (List.get_mem ((ladderPiece w c 5, false) :: l) j)

/-- The two values between the rows after an exchange. -/
theorem middleSwap_first {K : Type*} (hc : c < c') (s : Bool)
    (a : Fin (w.length + 1) → Fin m → K) :
    middleSwap w c c' s a c.succ (lo w c) =
        (bif s then a c.succ (hi w c) else a c.succ (lo w c)) ∧
      middleSwap w c c' s a c.succ (hi w c) =
        (bif s then a c.succ (lo w c) else a c.succ (hi w c)) := by
  have : c.1 + 1 ≤ c'.1 := hc
  cases s <;> simp [middleSwap, this]

namespace IsBigon

variable (h : IsBigon w r r' c c')

include h

/-- The steps of the two walks are on different pieces. -/
theorem injective_walks :
    Function.Injective (fun j => (walkOf w c (digonSteps w c c') j).1) ∧
      Function.Injective fun j => (walkOf w c (moveSteps w c c') j).1 :=
  ⟨h.injective_walk (mid := [(ladderPiece w c' 4, false)]) (ks := [4]) rfl (by simp) (by simp)
    (by simp),
  h.injective_walk (mid := [(ladderPiece w c' 2, true), (ladderPiece w c' 5, true),
    (ladderPiece w c' 3, false)]) (ks := [2, 5, 3]) rfl (by simp) (by simp) (by simp)⟩

/-- **Thicknesses along the cycles.** -/
theorem thickness_changes (x : (diagram w).Piece) :
    (x ∈ leftSide w c c' → collapsed w c c' r' x = (diagram w).pieceThickness r x + 1 ∧
      collapsed w c c' r' x = (diagram w).pieceThickness r' x + 1) ∧
    (x ∈ rightSide w c c' ∨ x = ladderPiece w c 5 →
      (diagram w).pieceThickness r x = collapsed w c c' r' x + 1 ∧
        (diagram w).pieceThickness r' x = collapsed w c c' r' x + 1) ∧
    (x = ladderPiece w c' 2 ∨ x = ladderPiece w c' 5 →
      collapsed w c c' r' x = (diagram w).pieceThickness r x + 1 ∧
        collapsed w c c' r' x = (diagram w).pieceThickness r' x) ∧
    (x = ladderPiece w c' 3 → (diagram w).pieceThickness r x = collapsed w c c' r' x + 1 ∧
      collapsed w c c' r' x = (diagram w).pieceThickness r' x) ∧
    (x = ladderPiece w c' 4 → collapsed w c c' r' x = (diagram w).pieceThickness r x ∧
      (diagram w).pieceThickness r' x = collapsed w c c' r' x + 1) ∧
    (x ∉ leftSide w c c' → x ∉ rightSide w c c' → x ≠ ladderPiece w c 5 →
      (∀ k : Fin 8, k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 → x ≠ ladderPiece w c' k) →
        collapsed w c c' r' x = (diagram w).pieceThickness r x ∧
          collapsed w c c' r' x = (diagram w).pieceThickness r' x) := by
  obtain ⟨hd, hm⟩ := h.injective_walks
  have e₁ := h.collapsed_eq x
  have e₂ := h.collapsed_eq_move x
  have memd : ∀ b, ((b = true ∧ x ∈ leftSide w c c') ∨
      (b = false ∧ (x = ladderPiece w c 5 ∨ x = ladderPiece w c' 4 ∨ x ∈ rightSide w c c'))) →
      (diagram w).walkFlow (walkOf w c (digonSteps w c c')) x = bif b then 1 else -1 := by
    rintro b (⟨rfl, hx⟩ | ⟨rfl, rfl | rfl | hx⟩)
    all_goals refine walkFlow_of_mem hd ?_
    all_goals simp_all [digonSteps, mem_roundSteps]
  have memm : ∀ b, ((b = true ∧ (x ∈ leftSide w c c' ∨ x = ladderPiece w c' 2 ∨
        x = ladderPiece w c' 5)) ∨
      (b = false ∧ (x = ladderPiece w c 5 ∨ x = ladderPiece w c' 3 ∨ x ∈ rightSide w c c'))) →
      (diagram w).walkFlow (walkOf w c (moveSteps w c c')) x = bif b then 1 else -1 := by
    rintro b (⟨rfl, hx | rfl | rfl⟩ | ⟨rfl, rfl | rfl | hx⟩)
    all_goals refine walkFlow_of_mem hm ?_
    all_goals simp_all [moveSteps, mem_roundSteps]
  have side : x ∈ leftSide w c c' ∨ x ∈ rightSide w c c' →
      (diagram w).pieceThickness r x = 1 ∧ (diagram w).pieceThickness r' x = 1 :=
    fun hx => ⟨h.thickness_side (.inl rfl) hx, h.thickness_side (.inr rfl) hx⟩
  have not_side : ∀ k : Fin 8, (k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) → x = ladderPiece w c' k →
      ¬ (x ∈ leftSide w c c' ∨ x ∈ rightSide w c c') := by
    intro k hk hxk hx
    obtain ⟨t₁, t₂⟩ := side hx
    subst hxk
    rcases hk with rfl | rfl | rfl | rfl <;>
      simp [thickness_ladderPiece, h.last, h.last'] at t₁ t₂
  have zero : ∀ l : List ((diagram w).Piece × Bool), ∀ k : Fin 8,
      (k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) → x = ladderPiece w c' k →
      (∀ s ∈ l, s.1 ≠ x) →
      (diagram w).walkFlow (walkOf w c (roundSteps w c c' l)) x = 0 := by
    intro l k hk hxk hl
    refine walkFlow_eq_zero fun s hs => ?_
    rcases List.mem_cons.1 hs with rfl | hs
    · subst hxk
      exact fun e => h.ne ((ladderPiece_inj w).1 e).1
    rcases mem_roundSteps.1 hs with ⟨-, hs⟩ | hs | ⟨-, hs⟩
    · exact fun e => not_side k hk hxk (.inl (e ▸ hs))
    · exact hl s hs
    · exact fun e => not_side k hk hxk (.inr (e ▸ hs))
  refine ⟨fun hx => ?_, fun hx => ?_, fun hx => ?_, fun hx => ?_, fun hx => ?_, ?_⟩
  · rw [memd true (.inl ⟨rfl, hx⟩)] at e₁
    rw [memm true (.inl ⟨rfl, .inl hx⟩)] at e₂
    simp only [cond_true] at e₁ e₂
    omega
  · rw [memd false (.inr ⟨rfl, hx.elim (fun e => .inr (.inr e)) .inl⟩)] at e₁
    rw [memm false (.inr ⟨rfl, hx.elim (fun e => .inr (.inr e)) .inl⟩)] at e₂
    simp only [cond_false] at e₁ e₂
    omega
  · rw [memm true (.inl ⟨rfl, .inr hx⟩)] at e₂
    rw [digonSteps] at e₁
    rcases hx with hx | hx
    · rw [zero _ 2 (by simp) hx (by simp [hx, ladderPiece_inj w])] at e₁
      simp only [cond_true] at e₂
      omega
    · rw [zero _ 5 (by simp) hx (by simp [hx, ladderPiece_inj w])] at e₁
      simp only [cond_true] at e₂
      omega
  · rw [memm false (.inr ⟨rfl, .inr (.inl hx)⟩)] at e₂
    rw [digonSteps, zero _ 3 (by simp) hx (by simp [hx, ladderPiece_inj w])] at e₁
    simp only [cond_false] at e₂
    omega
  · rw [memd false (.inr ⟨rfl, .inr (.inl hx)⟩)] at e₁
    rw [moveSteps, zero _ 4 (by simp) hx (by simp [hx, ladderPiece_inj w])] at e₂
    simp only [cond_false] at e₁
    omega
  · intro hL hR h5 hk
    have off : ∀ l : List ((diagram w).Piece × Bool), (∀ s ∈ l, ∃ k : Fin 8,
        (k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) ∧ s.1 = ladderPiece w c' k) →
        (diagram w).walkFlow (walkOf w c (roundSteps w c c' l)) x = 0 := by
      intro l hl
      refine walkFlow_eq_zero fun s hs => ?_
      rcases List.mem_cons.1 hs with rfl | hs
      · exact Ne.symm h5
      rcases mem_roundSteps.1 hs with ⟨-, hs⟩ | hs | ⟨-, hs⟩
      · exact fun e => hL (e ▸ hs)
      · obtain ⟨k, hk', e⟩ := hl s hs
        exact fun e' => hk k hk' (e'.symm.trans e)
      · exact fun e => hR (e ▸ hs)
    rw [digonSteps, off _ (by simp)] at e₁
    rw [moveSteps, off _ (by simp)] at e₂
    omega

/-- **The colouring of the collapsed web.**  It comes from the colouring with one thick edge and
from both with two by adding the colour on the right of the bigon round the cycle. -/
theorem exists_changes (a : LevelColouring w N r) :
    ∃ κ, (diagram w).IsPieceColouring (collapsed w c c' r') κ ∧
      (diagram w).IsPigmentChange (a.1 c.succ (lo w c)) ((diagram w).pieceThickness r)
        (collapsed w c c' r') (pieceColour w N r a.1) κ ∧
      ∀ s, (diagram w).IsPigmentChange ((h.bigonEquiv (a, s)).1 c.succ (lo w c))
        ((diagram w).pieceThickness r') (collapsed w c c' r')
        (pieceColour w N r' (h.bigonEquiv (a, s)).1) κ := by
  classical
  have hcc : c.1 < c'.1 := h.lt
  obtain ⟨hL, hR⟩ : (∀ x ∈ leftSide w c c', pieceColour w N r a.1 x = {a.1 c.succ (hi w c)}) ∧
      ∀ x ∈ rightSide w c c', pieceColour w N r a.1 x = {a.1 c.succ (lo w c)} :=
    ⟨fun x => (h.pieceColour_side (.inl rfl) a).1, fun x => (h.pieceColour_side (.inl rfl) a).2⟩
  have hne := h.ne_colours (.inl rfl) a
  have elast : ∀ {q}, q = lo w c ∨ q = hi w c → a.1 c'.castSucc q = a.1 c.succ q :=
    fun hq => h.level_eq (.inl rfl) a hq hcc le_rfl
  have esucc : a.1 c'.succ = a.1 c'.castSucc := by
    have := a.2.2 c'
    rwa [if_neg (by simp [h.last])] at this
  have elo : a.1 c'.castSucc (lo w c') = a.1 c.succ (lo w c) := by
    rw [h.lo_eq, elast (.inl rfl)]
  have ehi : a.1 c'.castSucc (hi w c') = a.1 c.succ (hi w c) := by
    rw [h.hi_eq, elast (.inr rfl)]
  obtain ⟨κ, hκ, hc⟩ := DrawnDiagram.exists_pigmentChange
    ((diagram w).isThinning_pieceThickness r) h.isThinning_collapsed (isPieceColouring_levels a)
    (a.1 c.succ (lo w c)) (g' := collapsed w c c' r') fun x => by
      obtain ⟨cL, cR, c25, c3, c4, co⟩ := h.thickness_changes x
      by_cases x1 : x ∈ leftSide w c c'
      · exact .inr (.inl ⟨(cL x1).1, by simp [hL x x1, hne]⟩)
      by_cases x2 : x ∈ rightSide w c c'
      · exact .inr (.inr ⟨(cR (.inl x2)).1, by simp [hR x x2]⟩)
      by_cases x3 : x = ladderPiece w c 5
      · refine .inr (.inr ⟨(cR (.inr x3)).1, ?_⟩)
        simp [x3, pieceColour, ladderPiece, ladderColour, h.first]
      by_cases x4 : x = ladderPiece w c' 2 ∨ x = ladderPiece w c' 5
      · refine .inr (.inl ⟨(c25 x4).1, ?_⟩)
        rcases x4 with rfl | rfl <;>
          simp [pieceColour, ladderPiece, ladderColour, h.last, ehi, hne]
      by_cases x5 : x = ladderPiece w c' 3
      · refine .inr (.inr ⟨(c3 x5).1, ?_⟩)
        simp [x5, pieceColour, ladderPiece, ladderColour, h.last, elo]
      by_cases x6 : x = ladderPiece w c' 4
      · exact .inl (c4 x6).1
      exact .inl (co x1 x2 x3 fun k hk => by
        rw [not_or] at x4
        rcases hk with rfl | rfl | rfl | rfl
        exacts [x4.1, x5, x6, x4.2]).1
  refine ⟨κ, hκ, hc, fun s => fun x i => ?_⟩
  rw [hc x i]
  set b := h.bigonEquiv (a, s) with hb
  obtain ⟨blo, bhi⟩ : b.1 c.succ (lo w c) =
        (bif s then a.1 c.succ (hi w c) else a.1 c.succ (lo w c)) ∧
      b.1 c.succ (hi w c) = bif s then a.1 c.succ (lo w c) else a.1 c.succ (hi w c) :=
    middleSwap_first h.lt s a.1
  obtain ⟨cL, cR, c25, c3, c4, co⟩ := h.thickness_changes x
  have diff : ∀ {u v : ℕ}, u = v + 1 → ((u : ℤ) - v = 1 ∧ (v : ℤ) - u = -1) := fun e => by
    omega
  by_cases x1 : x ∈ leftSide w c c'
  · rw [hL x x1, (h.pieceColour_side (.inr rfl) b).1 x1, (diff (cL x1).1).1, (diff (cL x1).2).1]
    cases s <;> simp only [blo, bhi, cond_true, cond_false, Finset.mem_singleton] <;>
      (split_ifs <;> omega)
  by_cases x2 : x ∈ rightSide w c c'
  · rw [hR x x2, (h.pieceColour_side (.inr rfl) b).2 x2, (diff (cR (.inl x2)).1).2,
      (diff (cR (.inl x2)).2).2]
    simp only [Finset.mem_singleton, eq_comm (a := i)]
    split_ifs <;> simp
  by_cases x3 : x = ladderPiece w c 5
  · rw [(diff (cR (.inr x3)).1).2, (diff (cR (.inr x3)).2).2]
    simp only [x3, pieceColour, ladderPiece, Sum.elim_inr, ladderColour, h.first, h.first',
      if_true]
    simp only [eq_comm (b := i), Finset.mem_singleton, Matrix.cons_val]
    split_ifs <;> simp
  by_cases x4 : x = ladderPiece w c' 2 ∨ x = ladderPiece w c' 5
  · rw [(diff (c25 x4).1).1, (c25 x4).2, sub_self, ite_self, add_zero]
    have bs : b.1 c'.succ = a.1 c'.succ :=
      middleSwap_of_outside s _ (.inr (Nat.lt_succ_self c'.1))
    have bm : ∀ {q}, q = lo w c ∨ q = hi w c → b.1 c'.castSucc q = b.1 c.succ q :=
      fun hq => h.level_eq (.inr rfl) b hq hcc le_rfl
    rcases x4 with rfl | rfl <;>
      simp only [pieceColour, ladderPiece, Sum.elim_inr, ladderColour, h.last, h.last', if_true,
        Bool.false_eq_true, if_false, Matrix.cons_val, h.lo_eq, h.hi_eq, bs, esucc,
        elast (.inl rfl), elast (.inr rfl), bm (.inl rfl), bm (.inr rfl), Finset.notMem_empty,
        Finset.mem_singleton, Finset.mem_insert, blo, bhi]
    · cases s <;> simp only [cond_true, cond_false] <;> split_ifs <;> omega
    · simp only [eq_comm (a := i)]
      split_ifs <;> simp
  by_cases x5 : x = ladderPiece w c' 3
  · rw [(diff (c3 x5).1).2, (c3 x5).2, sub_self, ite_self, add_zero]
    simp only [x5, pieceColour, ladderPiece, Sum.elim_inr, ladderColour, h.last, h.last',
      if_true, Bool.false_eq_true, if_false, Matrix.cons_val, elo, Finset.notMem_empty,
      Finset.mem_singleton, eq_comm (a := i)]
    split_ifs <;> simp
  by_cases x6 : x = ladderPiece w c' 4
  · rw [(diff (c4 x6).2).2, (c4 x6).1, sub_self, ite_self, add_zero]
    have bm : b.1 c'.castSucc (lo w c) = b.1 c.succ (lo w c) :=
      h.level_eq (.inr rfl) b (.inl rfl) hcc le_rfl
    simp only [x6, pieceColour, ladderPiece, Sum.elim_inr, ladderColour, h.last, h.last',
      if_true, Bool.false_eq_true, if_false, Matrix.cons_val, h.lo_eq, bm,
      Finset.notMem_empty, Finset.mem_singleton, eq_comm (a := i)]
    split_ifs <;> simp
  have hk : ∀ k : Fin 8, k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 → x ≠ ladderPiece w c' k := by
    rw [not_or] at x4
    rintro k (rfl | rfl | rfl | rfl)
    exacts [x4.1, x5, x6, x4.2]
  obtain ⟨e₁, e₂⟩ := co x1 x2 x3 hk
  rw [show b.1 = middleSwap w c c' s a.1 from rfl,
    h.pieceColour_middleSwap a s x1 x2 x3 hk, ← e₁, ← e₂]
  simp

/-- **Colourings that meet in the collapsed web.** -/
theorem eq_of_changes {a : LevelColouring w N r} {b : LevelColouring w N r'}
    {κ : (diagram w).Piece → Finset (Fin N)} {p q : Fin N}
    (hp : (diagram w).IsPigmentChange p ((diagram w).pieceThickness r) (collapsed w c c' r')
      (pieceColour w N r a.1) κ)
    (hq : (diagram w).IsPigmentChange q ((diagram w).pieceThickness r') (collapsed w c c' r')
      (pieceColour w N r' b.1) κ) :
    p = a.1 c.succ (lo w c) ∧ q = b.1 c.succ (lo w c) ∧ ∃ s, b = h.bigonEquiv (a, s) := by
  classical
  obtain ⟨t₁, t₂⟩ := (h.thickness_changes (ladderPiece w c 5)).2.1 (.inr rfl)
  have low : ∀ {i : Fin N} {S : Finset (Fin N)} {n : ℕ} {e : Fin N},
      (if i ∈ S then (1 : ℤ) else 0) = (if i ∈ ({e} : Finset (Fin N)) then 1 else 0) +
        ((n : ℤ) - ((n + 1 : ℕ) : ℤ)) → i = e := fun he => by
    push_cast at he
    simp only [Finset.mem_singleton] at he
    split_ifs at he <;> first | assumption | omega
  have hp' : p = a.1 c.succ (lo w c) := by
    refine low (S := κ (ladderPiece w c 5)) (n := collapsed w c c' r' (ladderPiece w c 5)) ?_
    rw [hp (ladderPiece w c 5) p, if_pos rfl, t₁]
    simp [pieceColour, ladderPiece, ladderColour, h.first]
  have hq' : q = b.1 c.succ (lo w c) := by
    refine low (S := κ (ladderPiece w c 5)) (n := collapsed w c c' r' (ladderPiece w c 5)) ?_
    rw [hq (ladderPiece w c 5) q, if_pos rfl, t₂]
    simp [pieceColour, ladderPiece, ladderColour, h.first']
  refine ⟨hp', hq', decide (q ≠ p), ?_⟩
  subst hp'
  obtain ⟨κ', -, h₁, h₂⟩ := h.exists_changes a
  obtain rfl := hp.unique h₁
  have h7 : ladderPiece w c 7 ∈ leftSide w c c' := mem_leftSide.2 (.inl rfl)
  have hmem : q = a.1 c.succ (hi w c) ∨ q = a.1 c.succ (lo w c) := by
    have e := (hq.of_succ (((h.thickness_changes _).1 h7).2)).2
    have e' := (hp.of_succ (((h.thickness_changes _).1 h7).1)).2
    rw [e, (h.pieceColour_side (.inl rfl) a).1 h7] at e'
    have : q ∈ insert (a.1 c.succ (lo w c)) ({a.1 c.succ (hi w c)} : Finset (Fin N)) :=
      e' ▸ Finset.mem_insert_self q _
    simpa [or_comm] using this
  have hs : (h.bigonEquiv (a, decide (q ≠ a.1 c.succ (lo w c)))).1 c.succ (lo w c) = q := by
    show middleSwap w c c' _ a.1 c.succ (lo w c) = q
    rw [(middleSwap_first h.lt _ a.1).1]
    have := h.ne_colours (.inl rfl) a
    rcases hmem with e | e <;> simp [e, this.symm]
  have h₃ := h₂ (decide (q ≠ a.1 c.succ (lo w c)))
  rw [hs] at h₃
  exact eq_of_pieceColour (hq.symm.unique h₃.symm)

end IsBigon

end BraidDrawing

end GlFoam
