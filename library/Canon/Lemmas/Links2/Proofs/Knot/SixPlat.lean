import Canon.Bridge.Proofs.Knot.TwoBridgeRibbon.SixPlatWord
import Canon.Lemmas.Checks.PlatPicture
import Canon.Lemmas.Links2.Proofs.Diagram.SlicedSlices

/-!
# Plats of six strands

The word `Canon.SlicedTangle.sixWord` of slices has three minima side by side, the crossings of a
braid word on six strands above them and three maxima on top, with any directions of the strands.
The official plat closure `Braid.platClosure` of a braid word is a code whose arcs are found by
following the strands through the braid, the maxima and the minima.  Both read a word from the top
down and draw a positive letter with the strand from the lower left over.

## Main results

* `exists_isIso_platClosure`: the link diagram of `sixWord w` is the official plat closure of `w`.
-/

namespace Published2.Links.SixPlat

open Canon Canon.SlicedTangle Canon.SlicedTangle.PartialCode Checks.PlatPicture SlicedSlices
open _root_.Diagram _root_.Diagram.Sliced
open _root_.Braid.PlatModel hiding Reach

variable {a b c a' b' c' : TangleEnd Unit} {s : List (TangleEnd Unit)} {w : BraidWord 6}

/-- A list of six entries. -/
theorem exists_eq_of_length {α : Type*} : ∀ {e : List α}, e.length = 6 →
    ∃ e₀ e₁ e₂ e₃ e₄ e₅, e = [e₀, e₁, e₂, e₃, e₄, e₅]
  | [_, _, _, _, _, _], _ => ⟨_, _, _, _, _, _, rfl⟩

/-- The directions along the lines of a braid word on the line `s` and of a row of minima below
it. -/
def lineDirs (s : List (TangleEnd Unit)) : BraidWord 6 → List (List Bool)
  | [] => [s.map Prod.snd, []]
  | x :: w => (braidEnds s (x :: w)).map Prod.snd :: lineDirs s w

/-- The first line is the one above the braid. -/
theorem lineDirs_eq_cons (s : List (TangleEnd Unit)) (w : BraidWord 6) :
    ∃ t, lineDirs s w = (braidEnds s w).map Prod.snd :: t := by
  cases w <;> exact ⟨_, rfl⟩

/-- The directions of the two strands of a letter fit. -/
theorem orientedRow_letterRow (x : Fin (2 * 3 - 1) × Bool) {e : List (TangleEnd Unit)}
    (he : e.length = 6) :
    orientedRow (letterRow 3 x) ((swapAt e x.1).map Prod.snd) (e.map Prod.snd) = true := by
  obtain ⟨i, o⟩ := x
  obtain ⟨e₀, e₁, e₂, e₃, e₄, e₅, rfl⟩ := exists_eq_of_length he
  fin_cases i <;> cases o <;>
    simp [letterRow, FoamCat.sliceRow, FoamCat.crossPiece, List.replicate, orientedRow, swapAt]

/-- The directions of the strands of a plat are an orientation of its picture. -/
theorem isOrientation_platRows (h : braidEnds (sixEnds a b c) w = sixEnds a' b' c') :
    IsOrientation (platRows 3 w) ([] :: lineDirs (sixEnds a b c) w) := by
  have key : ∀ u : BraidWord 6, IsOrientation (u.map (letterRow 3) ++ [List.replicate 3 .min])
      (lineDirs (sixEnds a b c) u) := by
    intro u
    induction u with
    | nil => simp [lineDirs, IsOrientation, orientedRow, sixEnds, TangleEnd.flip, List.replicate]
    | cons x u ih =>
      obtain ⟨t, ht⟩ := lineDirs_eq_cons (sixEnds a b c) u
      rw [List.map_cons, List.cons_append, lineDirs, ht]
      rw [ht] at ih
      exact ⟨orientedRow_letterRow x (by simp [sixEnds]), ih⟩
  obtain ⟨t, ht⟩ := lineDirs_eq_cons (sixEnds a b c) w
  have := key w
  rw [ht] at this ⊢
  refine ⟨?_, this⟩
  rw [h]
  simp [orientedRow, sixEnds, TangleEnd.flip, List.replicate]

/-- The slices of the rows of a braid word. -/
theorem toSlices_letterRows {dir : ℕ × ℕ → TangleEnd Unit} (hs : s.length = 6) :
    ∀ (w : BraidWord 6) (j : ℕ),
      (∀ r ≤ w.length, (linePoints (j + r) 6).map dir = braidEnds s (w.drop r)) →
      toSlices dir (wordPieces j (w.map (letterRow 3))) = braidSlices s w
  | [], _, _ => rfl
  | x :: w, j, h => by
    have ih := toSlices_letterRows hs w (j + 1) fun r hr => by
      have := h (r + 1) (Nat.succ_le_succ hr)
      rwa [List.drop_succ_cons, ← Nat.add_assoc, Nat.add_right_comm] at this
    rw [List.map_cons, wordPieces, toSlices, List.flatMap_append, braidSlices]
    refine congrArg₂ (· ++ ·) ih ?_
    have h₀ := h 0 (Nat.zero_le _)
    have h₁ := h 1 (by simp)
    obtain ⟨i, o⟩ := x
    obtain ⟨e₀, e₁, e₂, e₃, e₄, e₅, he⟩ := exists_eq_of_length
      ((length_braidEnds s w).trans hs)
    rw [List.drop_zero, braidEnds, he] at h₀
    rw [List.drop_succ_cons, List.drop_zero, he] at h₁
    rw [he]
    refine (BorderedKnot.toSlices_rowPieces dir j _ _ _ []).trans ?_
    have hk : FoamCat.crossPiece o = .crossPos ∧ o = true ∨
        FoamCat.crossPiece o = .crossNeg ∧ o = false := by cases o <;> simp [FoamCat.crossPiece]
    simp only [linePoints, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
      List.map_nil, List.cons_append, List.cons.injEq, and_true, Nat.add_zero] at h₀ h₁
    obtain ⟨p₀, p₁, p₂, p₃, p₄, p₅⟩ := h₁
    rcases hk with ⟨hk, rfl⟩ | ⟨hk, rfl⟩ <;> rw [hk] <;> fin_cases i <;>
      simp [swapAt] at h₀ <;>
      simp [Piece.slices, Piece.gen, crossingAt, Piece.lowerPoint, Piece.leftPoints,
        Piece.rightPoints, simpleEnds, Elementary.ends, List.range_succ, Slice.whisker, p₀, p₁, p₂,
        p₃, p₄, p₅, h₀]

/-- The slices of three minima follow the strands of a row of minima. -/
theorem followed_sixCups {W : List (List Elementary)} {dir : ℕ × ℕ → TangleEnd Unit} {j : ℕ}
    (hj : W[j]? = some (List.replicate 3 .min)) {u : List (TangleEnd Unit)}
    (h : IsPath [] (sixCups a b c) u) :
    Followed W dir ((PartialCode.initial []).addWord (sixCups a b c) h) (linePoints j 6) [] := by
  have h₀ : Followed W dir (PartialCode.initial ([] : List (TangleEnd Unit))) ([] ++ []) [] := by
    refine ⟨rfl, rfl, rfl, fun x hx => ?_⟩
    rcases x with x | k <;> exact absurd hx (Nat.not_lt_zero _)
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  cases h₁
  cases h₂
  cases h₃
  cases h₄
  have k₁ := Followed.addCup (P := ⟨j, [], .min, [.min, .min]⟩) (l := []) (r := []) (a := a) hj rfl
    rfl h₀
  have k₂ := Followed.addCup (P := ⟨j, [.min], .min, [.min]⟩) (l := [a, a.flip]) (r := [])
    (a := b) (A := [(j, 0), (j, 1)]) (B := []) hj rfl rfl k₁
  exact Followed.addCup (P := ⟨j, [.min, .min], .min, []⟩) (l := [a, a.flip, b, b.flip]) (r := [])
    (a := c) (A := [(j, 0), (j, 1), (j, 2), (j, 3)]) (B := []) hj rfl rfl k₂

/-- The directions along the lines are those of the ends of the braid. -/
theorem map_pointEnd (hs : s.length = 6) (w : BraidWord 6) {r : ℕ} (hr : r ≤ w.length) :
    (linePoints (1 + r) 6).map (pointEnd ([] :: lineDirs s w)) = braidEnds s (w.drop r) := by
  have h : (lineDirs s w).getD r [] = (braidEnds s (w.drop r)).map Prod.snd := by
    induction w generalizing r with
    | nil =>
      obtain rfl : r = 0 := Nat.le_zero.1 hr
      rfl
    | cons x w ih =>
      cases r with
      | zero => rfl
      | succ r => exact ih (Nat.le_of_succ_le_succ hr)
  obtain ⟨e₀, e₁, e₂, e₃, e₄, e₅, he⟩ := exists_eq_of_length
    ((length_braidEnds s (w.drop r)).trans hs)
  rw [he] at h ⊢
  have h' : ∀ q, pointEnd ([] :: lineDirs s w) (1 + r, q) =
      ((), ([e₀, e₁, e₂, e₃, e₄, e₅].map Prod.snd).getD q false) := fun q => by
    rw [← h, pointEnd, Nat.add_comm, List.getD_cons_succ]
  simp [linePoints, List.range_succ, h']

/-- The pieces of a longer word. -/
theorem wordPieces_append (j : ℕ) (u v : List (List Elementary)) :
    wordPieces j (u ++ v) = wordPieces (j + u.length) v ++ wordPieces j u := by
  induction u generalizing j with
  | nil => simp [wordPieces]
  | cons r u ih =>
    rw [List.cons_append, wordPieces, ih, wordPieces, List.append_assoc, List.length_cons,
      Nat.add_right_comm, Nat.add_assoc]

/-- The rows of a braid word have six ends on both sides. -/
theorem isSliced_letterRows (w : BraidWord 6) : IsSliced (w.map (letterRow 3)) 6 6 := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    exact ⟨simpleEnds_letterRow (n := 3) x true, (simpleEnds_letterRow (n := 3) x false).symm ▸ ih⟩

/-- Below the maxima the code of a plat follows the strands of its picture. -/
theorem followed_braid (h : braidEnds (sixEnds a b c) w = sixEnds a' b' c')
    {u : List (TangleEnd Unit)} (h₁ : IsPath [] (sixCups a b c) u) {t : List (TangleEnd Unit)}
    (h₂ : IsPath u (braidSlices (sixEnds a b c) w) t) :
    Followed (platRows 3 w) (pointEnd ([] :: lineDirs (sixEnds a b c) w))
      (((PartialCode.initial []).addWord (sixCups a b c) h₁).addWord
        (braidSlices (sixEnds a b c) w) h₂) (linePoints 1 6)
      ((wordPieces 1 (w.map (letterRow 3))).filter fun P => P.kind.isCross) := by
  obtain rfl := (isPath_sixCups a b c).tgt_unique h₁
  have hmem : ∀ P ∈ wordPieces 1 (w.map (letterRow 3)), P.Mem (platRows 3 w) := fun P hP => by
    obtain ⟨h₁, h₂⟩ := mem_wordPieces hP
    rw [Piece.Mem, show P.row = (P.row - 1) + 1 by omega, platRows, List.getElem?_cons_succ,
      List.getElem?_append_left (List.getElem?_eq_some_iff.1 h₂).1, h₂]
  have hchain := isPieceChain_wordPieces _ 1 6 6 (isSliced_letterRows w)
  rw [List.length_map] at hchain
  rw [← List.nil_append (List.filter _ _)]
  refine Followed.addWord (fun P hP => oriented_piece (isOrientation_platRows h) hP) _ hchain hmem
    ?_ ?_ h₂ _ ?_
  · exact ((map_pointEnd rfl w le_rfl).trans (by rw [List.drop_length]; rfl)).symm
  · exact (toSlices_letterRows rfl w 1 fun r hr => map_pointEnd rfl w hr).symm
  · refine followed_sixCups ?_ h₁
    rw [Nat.add_comm]
    exact getElem?_platRows_last (n := 3) w

/-- Slices without maxima close no circle. -/
theorem numFree_addWord : ∀ {t u : List (TangleEnd Unit)} (x : List (Slice Unit (NoCoupon Unit)))
    (h : IsPath t x u) (p : PartialCode ([] : List (TangleEnd Unit)) t),
    (∀ y ∈ x, ∀ e, y.gen ≠ .cap e) → (p.addWord x h).numFree = p.numFree
  | _, _, [], h, _, _ => by cases h; rfl
  | _, _, ⟨l, .crossing a b o, r⟩ :: x, ⟨h, h'⟩, p, hx => by
    cases h
    exact (numFree_addWord x h' _ fun y hy => hx y (List.mem_cons_of_mem _ hy)).trans
      (numFree_addCrossing l r a b o p)
  | _, _, ⟨l, .cup a, r⟩ :: x, ⟨h, h'⟩, p, hx => by
    cases h
    exact (numFree_addWord x h' _ fun y hy => hx y (List.mem_cons_of_mem _ hy)).trans
      (signs_addCup l r a p).2
  | _, _, ⟨_, .cap a, _⟩ :: _, _, _, hx => absurd rfl (hx _ List.mem_cons_self a)
  | _, _, ⟨_, .coupon box, _⟩ :: _, _, _, _ => nomatch box

/-- The slices of a braid word are crossings. -/
theorem gen_ne_cap (s : List (TangleEnd Unit)) (w : BraidWord 6) :
    ∀ y ∈ braidSlices (Coupon := NoCoupon Unit) s w, ∀ e, y.gen ≠ .cap e := by
  have key : ∀ (s : List (TangleEnd Unit)) (i : ℕ) (o : Bool),
      ∀ y ∈ crossingAt (Coupon := NoCoupon Unit) s i o, ∀ e, y.gen ≠ .cap e := by
    intro s
    induction s with
    | nil => intro i o; cases i <;> simp [crossingAt]
    | cons a s ih =>
      intro i o
      cases i with
      | zero => cases s <;> simp [crossingAt]
      | succ i =>
        simp only [crossingAt, List.mem_map]
        rintro _ ⟨y, hy, rfl⟩ e
        exact ih i o y hy e
  induction w with
  | nil => simp [braidSlices]
  | cons x w ih =>
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    exacts [ih y hy, key _ _ _ y hy]

/-- The two points of the pair number `k` are joined to each other if `F` holds, and both of them
to crossings otherwise. -/
def PairJoined {t : List (TangleEnd Unit)} (p : PartialCode ([] : List (TangleEnd Unit)) t) (k : ℕ)
    (F : Prop) : Prop :=
  F ∧ p.Joins (.inr (2 * k)) (.inr (2 * k + 1)) ∨
    ¬ F ∧ (∃ x, p.Joins (.inr (2 * k)) (.inl x)) ∧ ∃ x, p.Joins (.inr (2 * k + 1)) (.inl x)

/-- A maximum on the last pair of points leaves the other pairs alone, and closes a circle exactly
if its two points are joined. -/
theorem pairJoined_addCap {l : List (TangleEnd Unit)} {m : ℕ} (hl : l.length = 2 * m)
    (e : TangleEnd Unit) (p : PartialCode ([] : List (TangleEnd Unit)) (l ++ ([e, e.flip] ++ [])))
    {F : ℕ → Prop} [DecidablePred F] (h : ∀ k ≤ m, PairJoined p k (F k)) :
    (∀ k < m, PairJoined (p.addCap l [] e) k (F k)) ∧
      (p.addCap l [] e).numFree = p.numFree + if F m then 1 else 0 := by
  refine ⟨fun k hk => ?_, ?_⟩
  · have hs : ∀ {j y}, j < 2 * m → p.Joins (.inr j) y → y ≠ .inr (2 * m) → y ≠ .inr (2 * m + 1) →
        (p.addCap l [] e).Joins (.inr j) (capShift (2 * m) y) := fun {j y} hj h h₁ h₂ => by
      have := joins_addCap_of_kept l [] e h (by simp [hl]; omega) (by simp [hl]; omega)
        (by rwa [hl]) (by rwa [hl])
      rwa [hl, show capShift (2 * m) (.inr j) = .inr j by simp [capShift, hj]] at this
    rcases h k hk.le with ⟨hF, h⟩ | ⟨hF, ⟨x, hx⟩, y, hy⟩
    · refine Or.inl ⟨hF, ?_⟩
      have := hs (by omega) h (by simp; omega) (by simp; omega)
      rwa [show capShift (2 * m) (.inr (2 * k + 1)) = .inr (2 * k + 1) by
        simp [capShift]; omega] at this
    · exact Or.inr ⟨hF, ⟨x, hs (by omega) hx (by simp) (by simp)⟩,
        y, hs (by omega) hy (by simp) (by simp)⟩
  · rcases h m le_rfl with ⟨hF, h⟩ | ⟨hF, ⟨x, hx⟩, -⟩
    · rw [if_pos hF]
      exact numFree_addCap_of_joins l [] e (by rwa [hl])
    · rw [if_neg hF]
      exact numFree_addCap_of_joins_ne l [] e (by rwa [hl]) (by simp) (by simp)

section Circles

variable {n : ℕ} {w : List (Fin (2 * n - 1) × Bool)}

/-- A strand that is not yet at its goal runs through the next piece. -/
theorem reach_step {x : ℕ × ℕ × Bool} (hx : x ∈ platPoints w) {g : ℕ × Bool × ℕ}
    (h : Reach (platRows n w) (toEnd x) g) (hg : toEnd x ≠ g) :
    platIsDart w x = false ∧ Reach (platRows n w) (toEnd (platStep w x)) g := by
  obtain ⟨_ | k, hk, rfl⟩ := h
  · exact absurd rfl hg
  · have hd : platIsDart w x = false := (toEnd_spec w hx).2.1.symm.trans (hk 0 k.succ_pos)
    refine ⟨hd, k, fun i hi => ?_, ?_⟩
    · rw [← next_toEnd w hx hd, ← Function.iterate_succ_apply]
      exact hk (i + 1) (Nat.succ_lt_succ hi)
    · rw [← next_toEnd w hx hd, ← Function.iterate_succ_apply]

/-- A strand that runs down from the row of maxima and comes back to it without meeting a crossing
stays in two positions that no letter crosses. -/
theorem isFree_of_reach {p q : ℕ} (hp : p < 2 * n)
    (h : Reach (platRows n w) (toEnd (0, p, true)) (toEnd (0, q, false))) : IsFree w (p / 2) := by
  have hdown : ∀ l ≤ w.length, Reach (platRows n w) (toEnd (l, p, true)) (toEnd (0, q, false)) ∧
      ∀ l' < l, platTouches w l' p = false := by
    intro l
    induction l with
    | zero => exact fun _ => ⟨h, fun l' hl' => absurd hl' (Nat.not_lt_zero _)⟩
    | succ l ih =>
      intro hl
      obtain ⟨h₁, h₂⟩ := ih (Nat.le_of_succ_le hl)
      obtain ⟨h₃, h₄⟩ := reach_step (mk_mem_platPoints w _ (Nat.le_of_succ_le hl) hp) h₁
        (by simp [toEnd])
      rw [platStep_of_lt w hl] at h₄
      refine ⟨h₄, fun l' hl' => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl' with hl' | rfl
      exacts [h₂ l' hl', h₃]
  obtain ⟨h₁, h₂⟩ := hdown _ le_rfl
  obtain ⟨-, h₃⟩ := reach_step (mk_mem_platPoints w _ le_rfl hp) h₁ (by simp [toEnd])
  rw [platStep_true, if_neg (lt_irrefl _)] at h₃
  have hup : ∀ l ≤ w.length,
      Reach (platRows n w) (toEnd (l, platMate p, false)) (toEnd (0, q, false)) := by
    intro l hl
    induction hl using Nat.decreasingInduction with
    | self => exact h₃
    | of_succ l hl ih =>
      have h₄ := (reach_step (mk_mem_platPoints w _ hl (platMate_lt hp)) ih (by simp [toEnd])).2
      rwa [platStep_succ_false] at h₄
  intro l hl
  have h₄ := (reach_step (mk_mem_platPoints w _ hl (platMate_lt hp)) (hup (l + 1) hl)
    (by simp [toEnd])).1
  rw [platIsDart_succ_false] at h₄
  have h₅ := h₂ l hl
  unfold platMate at h₄
  rcases Nat.mod_two_eq_zero_or_one p with hp | hp
  · rw [if_pos hp] at h₄
    rw [show 2 * (p / 2) = p by omega]
    exact ⟨h₅, h₄⟩
  · rw [if_neg (by omega)] at h₄
    rw [show 2 * (p / 2) = p - 1 by omega, show p - 1 + 1 = p by omega]
    exact ⟨h₄, h₅⟩

/-- Below the maxima the two points of a pair are joined to each other exactly if no letter crosses
them. -/
theorem pairJoined_of_followed {dir : ℕ × ℕ → TangleEnd Unit} {t : List (TangleEnd Unit)}
    {p : PartialCode ([] : List (TangleEnd Unit)) t} {cs : List Piece}
    (hf : Followed (platRows n w) dir p (linePoints 1 (2 * n)) cs)
    (hcs : ∀ P ∈ cs, P.Mem (platRows n w) ∧ P.kind.isCross = true) {k : ℕ} (hk : k < n) :
    PairJoined p k (IsFree w k) := by
  have hpt : ∀ j < 2 * n, (linePoints 1 (2 * n)).getD j (0, 0) = (1, j) := fun j hj => by
    simp [linePoints, hj]
  have hlen : t.length = 2 * n := hf.length.symm.trans (by simp [linePoints])
  have hjoin : ∀ j < 2 * n, ∃ y, p.Joins (.inr j) y ∧
      Reach (platRows n w) (toEnd (0, j, true)) (placeIn dir (linePoints 1 (2 * n)) cs y) :=
    fun j hj => by
      have := hf.reach (.inr j) (show j < t.length by rwa [hlen])
      rwa [placeTo, hpt j hj] at this
  have hcross : ∀ {j x}, p.Joins (.inr j) (.inl x) → isCrossEnd (platRows n w)
      (placeIn dir (linePoints 1 (2 * n)) cs (.inl x)) = true := fun {j x} h => by
    have hx : x.1 < cs.length := hf.num ▸ (show x.1 < p.1 from h.symm.isPlace)
    obtain ⟨hm, hc⟩ := hcs _ (List.getElem_mem hx)
    have hl : ∀ side i, i < 2 → i < (cs[x.1].kind).ends side := fun side i hi => by
      revert hc
      cases cs[x.1].kind <;> simp [Elementary.isCross, Elementary.ends]
      all_goals cases side <;> omega
    rw [placeIn, List.getD_eq_getElem _ _ (by simpa using hx), List.getElem_map, Piece.slotEnd]
    generalize x.2 + cs[x.1].slotShift dir = q
    fin_cases q <;> exact (hm.isCrossEnd_endOf (hl _ _ (by omega))).trans hc
  have hin : ∀ {i j}, p.Joins (.inr i) (.inr j) →
      placeIn dir (linePoints 1 (2 * n)) cs (.inr j) = toEnd (0, j, false) := fun {i j} h => by
    rw [placeIn, hpt j (hlen ▸ (show j < t.length from h.symm.isPlace))]
    rfl
  by_cases hF : IsFree w k
  · refine Or.inl ⟨hF, ?_⟩
    obtain ⟨y, hy, m, -, hm⟩ := hjoin (2 * k) (by omega)
    obtain ⟨z, hzm, hz, hz', hd⟩ := hF.iterate w (mk_mem_platPoints w true (Nat.zero_le _)
      (by omega : 2 * k < 2 * n)) (by simp) m
    rw [hm] at hz
    rcases y with x | j
    · have h := hcross hy
      rw [hz, (toEnd_spec w hzm).2.1, hd] at h
      exact Bool.noConfusion h
    · rw [hin hy] at hz
      obtain rfl := toEnd_injective hz
      have hne : j ≠ 2 * k := fun h => by
        subst h
        have := hy.placeOut_eq
        simp at this
      simp only at hz'
      rwa [show j = 2 * k + 1 by omega] at hy
  · have key : ∀ j < 2 * n, j / 2 = k → ∃ x, p.Joins (.inr j) (.inl x) := fun j hj hjk => by
      obtain ⟨x | i, hy, hr⟩ := hjoin j hj
      · exact ⟨x, hy⟩
      · rw [hin hy] at hr
        exact absurd (hjk ▸ isFree_of_reach hj hr) hF
    exact Or.inr ⟨hF, key _ (by omega) (by omega), key _ (by omega) (by omega)⟩

/-- The plat closure has a component without crossings for each pair of positions that no letter
crosses. -/
theorem loops_platClosure [DecidablePred (IsFree w)] :
    (_root_.Braid.platClosure n w).loops = ((List.range n).filter fun k => IsFree w k).length := by
  refine congrArg List.length (List.filter_congr fun k _ => Bool.eq_iff_iff.2 ?_)
  rw [List.all_eq_true, List.forall_mem_iff_get, decide_eq_true_iff]
  have h : ∀ c : Fin w.length, ((w.get c).1.val + 1 != 2 * k && (w.get c).1.val != 2 * k &&
      (w.get c).1.val != 2 * k + 1) = true ↔
        platTouches w c.val (2 * k) = false ∧ platTouches w c.val (2 * k + 1) = false := fun c => by
    rw [platTouches_eq, platTouches_eq]
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, Bool.and_eq_true, bne_iff_ne]
    omega
  exact ⟨fun hk l hl => (h ⟨l, hl⟩).1 (hk ⟨l, hl⟩), fun hk c => (h c).2 (hk c.val c.isLt)⟩

end Circles

/-- The maxima of a plat follow the strands of the row of maxima and close one circle for every
pair of joined points. -/
theorem followed_sixCaps {W : List (List Elementary)} {dir : ℕ × ℕ → TangleEnd Unit}
    {t : List (TangleEnd Unit)} {p : PartialCode ([] : List (TangleEnd Unit)) t} {cs : List Piece}
    (hW : W[0]? = some (List.replicate 3 .max)) (h : IsPath t (sixCaps a' b' c') [])
    (hf : Followed W dir p (linePoints 1 6) cs) {F : ℕ → Prop} [DecidablePred F]
    (hF : ∀ k < 3, PairJoined p k (F k)) :
    Followed W dir (p.addWord (sixCaps a' b' c') h) [] cs ∧
      (p.addWord (sixCaps a' b' c') h).numFree =
        p.numFree + (if F 2 then 1 else 0) + (if F 1 then 1 else 0) + if F 0 then 1 else 0 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  cases h₁
  cases h₂
  cases h₃
  cases h₄
  have k₁ := Followed.addCap (P := ⟨0, [.max, .max], .max, []⟩) (l := [a', a'.flip, b', b'.flip])
    (r := []) (a := c') (A := [(1, 0), (1, 1), (1, 2), (1, 3)]) (B := []) hW rfl rfl hf
  have k₂ := Followed.addCap (P := ⟨0, [.max], .max, [.max]⟩) (l := [a', a'.flip])
    (r := []) (a := b') (A := [(1, 0), (1, 1)]) (B := []) hW rfl rfl k₁
  have k₃ := Followed.addCap (P := ⟨0, [], .max, [.max, .max]⟩) (l := [])
    (r := []) (a := a') (A := []) (B := []) hW rfl rfl k₂
  obtain ⟨f₁, n₁⟩ := pairJoined_addCap (l := [a', a'.flip, b', b'.flip]) (m := 2) rfl c' p
    fun k hk => hF k (Nat.lt_succ_of_le hk)
  obtain ⟨f₂, n₂⟩ := pairJoined_addCap (l := [a', a'.flip]) (m := 1) rfl b' _
    fun k hk => f₁ k (Nat.lt_succ_of_le hk)
  obtain ⟨-, n₃⟩ := pairJoined_addCap (l := []) (m := 0) rfl a' _
    fun k hk => f₂ k (Nat.lt_succ_of_le hk)
  refine ⟨k₃, n₃.trans ?_⟩
  rw [n₂, n₁]
  rfl

/-- **A plat of six strands is the official plat closure of its braid word.** For all directions of
the strands, the link diagram of a plat with the braid word `w` is `Braid.platClosure 3 w` with
some directions of its strands. -/
theorem exists_isIso_platClosure (d : SlicedTangle Unit (NoCoupon Unit) [] [])
    (hd : d.slices = sixWord w a b c a' b' c') :
    ∃ O : (Braid.platClosure 3 w).Orientation,
      d.linkDiagram.IsIso ((Braid.platClosure 3 w).toLinkDiagram O) := by
  classical
  obtain ⟨x, hx⟩ := d
  obtain rfl : x = _ := hd
  obtain ⟨u, h₁, hx'⟩ := isPath_append_iff.1 hx
  obtain ⟨t, h₂, h₃⟩ := isPath_append_iff.1 hx'
  have hu := (isPath_sixCups a b c).tgt_unique h₁
  have h : braidEnds (sixEnds a b c) w = sixEnds a' b' c' :=
    ((isPath_braidSlices (sixEnds a b c) w).tgt_unique (hu.symm ▸ h₂)).trans h₃.1.symm
  have hcode : (PartialCode.initial []).addWord (sixWord w a b c a' b' c') hx =
      (((PartialCode.initial []).addWord (sixCups a b c) h₁).addWord
        (braidSlices (sixEnds a b c) w) h₂).addWord (sixCaps a' b' c') h₃ := by
    rw [← addWord_append, ← addWord_append]
    rfl
  have hcs : ((wordPieces 0 (platRows 3 w)).filter fun P => P.kind.isCross) =
      (wordPieces 1 (w.map (letterRow 3))).filter fun P => P.kind.isCross := by
    rw [platRows, wordPieces, wordPieces_append]
    simp [wordPieces, rowPieces, List.replicate, Elementary.isCross]
  have hf := followed_braid h h₁ h₂
  obtain ⟨hfol, hnum⟩ := followed_sixCaps (F := IsFree (n := 3) w) (getElem?_platRows_zero w) h₃ hf
    fun k hk => pairJoined_of_followed hf (fun P hP => by
      rw [← hcs] at hP
      exact ⟨mem_of_mem_wordPieces (List.mem_filter.1 hP).1, (List.mem_filter.1 hP).2⟩) hk
  obtain ⟨e, r, hiso⟩ := (PD.iso_iff _ _).1 (iso_platClosure 3 w)
  have hnum₀ : (((PartialCode.initial []).addWord (sixCups a b c) h₁).addWord
      (braidSlices (sixEnds a b c) w) h₂).numFree = 0 :=
    (numFree_addWord _ h₂ _ (gen_ne_cap _ w)).trans (numFree_addWord _ h₁ _ (by simp [sixCups]))
  obtain ⟨O, hO⟩ := exists_isIso (d := ⟨_, hx⟩) (isSliced_platRows w) (isOrientation_platRows h) hcs
    (hcode ▸ hfol) (by
      refine (congrArg numFree hcode).trans (hnum.trans ?_)
      rw [hnum₀, hiso.loops_eq, loops_platClosure, show List.range 3 = [0, 1, 2] from rfl]
      simp only [List.filter_cons, List.filter_nil, decide_eq_true_iff]
      split_ifs <;> rfl)
  exact ⟨hiso.mapOrientation O, hO.trans (hiso.isIso_toLinkDiagram (hiso.mapOrientation_out O))⟩

end Published2.Links.SixPlat
