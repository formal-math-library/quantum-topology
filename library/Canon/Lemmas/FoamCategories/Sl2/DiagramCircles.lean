/-
The resolutions of a composite of ladders and crossings are the smoothings of its link diagram.
-/
import Canon.Lemmas.FoamCategories.Sl2.CubeEdges
import Canon.Lemmas.FoamCategories.Sl2.ResolutionWeb

/-!
# Circles of the diagram of a composite

The blocks of a composite have the crossings of its link diagram, every arc of the diagram lies on
a line between two blocks, and the coordinates of the colourings of a resolution are indexed by the
circles of the smoothing of the diagram.

## Main results

* `FoamCat.Sl2.Resolves.crossingCount_eq_numCrossings`: the crossings.
* `FoamCat.Sl2.Resolves.nonempty_circle_equiv`: as many coordinates as circles.
* `FoamCat.Sl2.Resolves.exists_hasLines`: the lines and the labellings of the circles.
-/

open Diagram Diagram.Sliced PresentedBicategory Function

namespace FoamCat.Sl2

variable {m : ℕ} {ℓ : Labels m} {w : List (Letter m)} {B B₁ B₂ : List (Block m)}

/-- Labels `0` and `2` are closed. -/
theorem isClosedLabels_of_zero_or_two (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2) : IsClosedLabels ℓ :=
  fun j hj => by rcases h02 j with e | e <;> rw [e] at hj <;> simp at hj

/-- The rows of a composite, one for each factor. -/
theorem linkRows_drop : ∀ {w : List (Letter m)} {μ : Labels m},
    wordAct Letter.act w (some ℓ) = some μ →
      (linkRows (some ℓ) w).length = w.length ∧
        ∀ k, (linkRows (some ℓ) w).drop k = linkRows (some ℓ) (w.drop k)
  | [], _, _ => by simp [linkRows]
  | L :: w, μ', h => by
    obtain ⟨μ, hw, hL⟩ := exists_labels_tail h
    obtain ⟨hlen, hdrop⟩ := linkRows_drop hw
    rw [linkRows_cons hw hL]
    refine ⟨by simp [hlen], fun k => ?_⟩
    cases k with
    | zero => simp [linkRows_cons hw hL]
    | succ k => simpa using hdrop k

/-- The picture of a closed composite is a closed sliced word. -/
theorem isSliced_linkRows_zero (hℓ : IsClosedLabels ℓ)
    (hw : wordAct Letter.act w (some ℓ) = some ℓ) : IsSliced (linkRows (some ℓ) w) 0 0 := by
  simpa [oneUprights_eq_nil hℓ] using isSliced_linkRows hℓ hw

/-- **The crossings of the diagram** are those of the blocks. -/
theorem Resolves.crossingCount_eq_numCrossings (hB : Resolves ℓ w B)
    (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2) (hw : wordAct Letter.act w (some ℓ) = some ℓ) :
    crossingCount B = (linkDiagram ℓ w).numCrossings := by
  rw [linkDiagram, toPD_eq_wordPD (isSliced_linkRows_zero (isClosedLabels_of_zero_or_two h02) hw)]
  show _ = (dartEnds (linkRows (some ℓ) w)).length / 4
  rw [length_dartEnds, hB.countP_linkRows, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]

/-- An upright labelled `1` between two factors is a strand of the row below it. -/
theorem isEnd_upright (hℓ : IsClosedLabels ℓ) (hw : wordAct Letter.act w (some ℓ) = some ℓ) {k : ℕ}
    {ν : Labels m} (hν : wordAct Letter.act (w.drop k) (some ℓ) = some ν) {j : Fin m}
    (hj : ν j = 1) : IsEnd (linkRows (some ℓ) w) (k, true, (oneUprights ν).idxOf j) := by
  have hmem : j ∈ oneUprights ν := by simp [oneUprights, hj]
  have hs := isSliced_linkRows hℓ hν
  rw [← (linkRows_drop hw).2] at hs
  show _ < simpleEnds (layer (linkRows (some ℓ) w) k) true
  rcases e : (linkRows (some ℓ) w).drop k with _ | ⟨r, rs⟩
  · rw [e] at hs
    simp [List.length_eq_zero_iff.1 hs.symm] at hmem
  · rw [e] at hs
    have hr : (linkRows (some ℓ) w)[k]? = some r := by simpa [e] using
      (List.getElem?_drop (xs := linkRows (some ℓ) w) (i := k) (j := 0)).symm
    rw [layer_eq_of_getElem? hr, hs.1]
    exact List.idxOf_lt_length_of_mem hmem

/-- The strands at the top of a row are uprights labelled `1`. -/
theorem exists_upright (hℓ : IsClosedLabels ℓ) (hw : wordAct Letter.act w (some ℓ) = some ℓ)
    {k i : ℕ} (hg : IsEnd (linkRows (some ℓ) w) (k, true, i)) : k < w.length ∧
      ∃ ν j, wordAct Letter.act (w.drop k) (some ℓ) = some ν ∧ ν j = 1 ∧
        (oneUprights ν).idxOf j = i := by
  have hk := lt_length_of_lt_simpleEnds hg
  rw [(linkRows_drop hw).1] at hk
  have hsome : ∀ (u v : List (Letter m)) μ, wordAct Letter.act (u ++ v) (some ℓ) = some μ →
      ∃ ν, wordAct Letter.act v (some ℓ) = some ν := by
    intro u
    induction u with
    | nil => exact fun v μ h => ⟨μ, h⟩
    | cons L u ih =>
      intro v μ h
      obtain ⟨ν, hν, -⟩ := exists_labels_tail h
      exact ih v ν hν
  obtain ⟨ν, hν⟩ := hsome (w.take k) (w.drop k) ℓ (by rwa [List.take_append_drop])
  have hs := isSliced_linkRows hℓ hν
  rw [← (linkRows_drop hw).2, List.drop_eq_getElem_cons (by rwa [(linkRows_drop hw).1])] at hs
  have hi : i < simpleEnds (layer (linkRows (some ℓ) w) k) true := hg
  rw [layer_eq_of_getElem? (List.getElem?_eq_getElem (by rwa [(linkRows_drop hw).1])), hs.1] at hi
  refine ⟨hk, ν, (oneUprights ν)[i], hν, ?_, ?_⟩
  · exact of_decide_eq_true (List.mem_filter.1 (List.getElem_mem (l := oneUprights ν) hi)).2
  · exact ((List.nodup_finRange m).filter _).idxOf_getElem i hi

/-- The darts `0` and `2` at a crossing block lie below it on the left and above it on the
right. -/
theorem Resolves.exists_dartEnds_crossing (hB : Resolves ℓ w B) {a : Step m}
    (hsplit : B = B₁ ++ .crossing a :: B₂) (hw : wordAct Letter.act w (some ℓ) = some ℓ) :
    ∃ μ : Labels m, μ a.left = 1 ∧ μ a.right = 1 ∧
      wordAct Letter.act (w.drop B₁.length) (some ℓ) = some μ ∧
      wordAct Letter.act (w.drop (B₁.length + 1)) (some ℓ) = some μ ∧
      (dartEnds (linkRows (some ℓ) w)).getD (4 * crossingCount B₁) (0, false, 0) =
        (B₁.length, false, (oneUprights μ).idxOf a.left) ∧
      (dartEnds (linkRows (some ℓ) w)).getD (4 * crossingCount B₁ + 2) (0, false, 0) =
        (B₁.length, true, (oneUprights μ).idxOf a.right) := by
  have h := hB.drop B₁.length
  rw [hsplit, List.drop_left] at h
  generalize hw₁ : w.drop B₁.length = w₁ at h
  cases h with
  | crossing h' hμ hl hr =>
    rename_i w₂ μ
    have hw₂ : w.drop (B₁.length + 1) = w₂ := by
      rw [← List.drop_drop, hw₁]
      rfl
    have hact := crossing_act_eq_self hl hr
    refine ⟨μ, hl, hr, by rw [wordAct_cons, hμ, hact], by rw [hw₂]; exact hμ, ?_⟩
    set R := linkRows (some ℓ) w
    set e := if a.1 = 1 then Elementary.crossPos else .crossNeg with he'
    set s₁ := List.replicate (onesLeft a.2 μ).length Elementary.id with hs₁
    set s₂ := List.replicate (onesRight a.2 μ).length Elementary.id
    have hdrop : R.drop B₁.length = (s₁ ++ e :: s₂) :: linkRows (some ℓ) w₂ := by
      rw [(linkRows_drop hw).2, hw₁, linkRows_cons hμ hact, row_crossing hl hr]
    have hrow : R[B₁.length]? = some (s₁ ++ e :: s₂) := by
      simpa [hdrop] using (List.getElem?_drop (xs := R) (i := B₁.length) (j := 0)).symm
    have he : e.isCross = true := by
      rw [he']
      split_ifs <;> rfl
    have hbefore : crossingsBefore R B₁.length s₁ = crossingCount B₁ := by
      have h₀ := hB.countP_linkRows
      have h₁ := (hB.drop B₁.length).countP_linkRows
      rw [← (linkRows_drop hw).2] at h₁
      conv_lhs at h₀ => rw [← List.take_append_drop B₁.length (linkRows (some ℓ) w)]
      rw [List.map_append, List.sum_append, h₁, hsplit, List.drop_left] at h₀
      simp only [crossingCount, List.countP_append] at h₀
      simp only [crossingsBefore, R, hs₁, List.countP_replicate, crossingCount]
      simp only [Elementary.isCross, Bool.false_eq_true, if_false]
      omega
    have hends : ∀ b, simpleEnds s₁ b = (onesLeft a.2 μ).length := fun b => by
      simp [s₁, simpleEnds, Elementary.ends]
    obtain ⟨L₁, L₂, hd, hlen, -⟩ := exists_dartEnds_eq R _ s₁ s₂ e hrow he
    rw [hbefore] at hlen
    have hP : pieceEnds B₁.length e (simpleEnds s₁ true) (simpleEnds s₁ false) =
        [(B₁.length, false, simpleEnds s₁ false), (B₁.length, false, simpleEnds s₁ false + 1),
          (B₁.length, true, simpleEnds s₁ true + 1), (B₁.length, true, simpleEnds s₁ true)] := by
      rw [he']
      split_ifs <;> simp [pieceEnds, Elementary.ends, List.range_succ]
    have hget : ∀ i, (dartEnds R).getD (4 * crossingCount B₁ + i) (0, false, 0) =
        ([(B₁.length, false, simpleEnds s₁ false), (B₁.length, false, simpleEnds s₁ false + 1),
          (B₁.length, true, simpleEnds s₁ true + 1), (B₁.length, true, simpleEnds s₁ true)] ++
            L₂).getD i (0, false, 0) := fun i => by
      rw [hd, hP, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left]
    have hones : oneUprights μ = onesLeft a.2 μ ++ [a.left, a.right] ++ onesRight a.2 μ := by
      rw [ones_split a.2, show onesMid a.2 μ = [a.left, a.right] from
        List.filter_eq_self.2 fun s hs => by
          rcases List.mem_pair.1 hs with rfl | rfl
          · exact decide_eq_true hl
          · exact decide_eq_true hr]
    have hnot : a.left ∉ onesLeft a.2 μ ∧ a.right ∉ onesLeft a.2 μ :=
      ⟨fun hh => (ne_of_mem_side (Or.inl (List.mem_filter.1 hh).1)).1 rfl,
        fun hh => (ne_of_mem_side (Or.inl (List.mem_filter.1 hh).1)).2 rfl⟩
    have hne : a.left ≠ a.right := by simp [Step.left, Step.right, Fin.ext_iff]
    constructor
    · rw [show 4 * crossingCount B₁ = 4 * crossingCount B₁ + 0 from rfl, hget, hones,
        List.append_assoc, List.idxOf_append_of_notMem hnot.1]
      simp [hends]
    · rw [hget, hones, List.append_assoc, List.idxOf_append_of_notMem hnot.2]
      simp [hends, hne]

/-- **The coordinates of the colourings of a resolution are as many as the circles.** -/
theorem Resolves.nonempty_circle_equiv (hB : Resolves ℓ w B) (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2)
    (hw : wordAct Letter.act w (some ℓ) = some ℓ) (s : (linkDiagram ℓ w).State) {n : ℕ}
    (ψ : LadderColourings ℓ (resolve B (stateBit s)) ≃ (Fin n → Bool)) :
    Nonempty ((linkDiagram ℓ w).Circle s ≃ Fin n) := by
  classical
  have hℓ := isClosedLabels_of_zero_or_two h02
  have h := Fintype.card_congr (ψ.symm.trans ((linesEquiv hℓ hB hw _).trans
    (circleEquiv (st := s) (isSliced_linkRows_zero hℓ hw) rfl)))
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
  exact ⟨Fintype.equivFinOfCardEq (Nat.pow_right_injective le_rfl h).symm⟩

/-- Two coordinates that differ by a constant are the same. -/
theorem eq_of_coord_xor {X ι : Type*} (φ : X ≃ (ι → Bool)) {i i' : ι} {g : Bool}
    (h : ∀ x, φ x i = xor g (φ x i')) : i = i' := by
  classical
  by_contra hne
  have h₁ := h (φ.symm fun _ => false)
  have h₂ := h (φ.symm (Function.update (fun _ => false) i true))
  simp [Ne.symm hne] at h₁ h₂
  rw [h₁] at h₂
  simp at h₂

/-- **The lines of the diagram, and the circles on them.** -/
theorem Resolves.exists_hasLines (hB : Resolves ℓ w B) (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2)
    (hw : wordAct Letter.act w (some ℓ) = some ℓ) (hne : Nonempty (linkDiagram ℓ w).Edge) :
    ∃ line, HasLines w ℓ B (linkDiagram ℓ w) line ∧
      ∀ (s : (linkDiagram ℓ w).State) (n : ℕ)
        (ψ : LadderColourings ℓ (resolve B (stateBit s)) ≃ (Fin n → Bool)),
        IsCheckerCube ℓ (resolve B (stateBit s)) ψ → ∃ e, IsCircleLabelling w ℓ B line s ψ e := by
  classical
  have hℓ := isClosedLabels_of_zero_or_two h02
  set R := linkRows (some ℓ) w
  have hR : IsSliced R 0 0 := isSliced_linkRows_zero hℓ hw
  have hD : toPD R = linkDiagram ℓ w := rfl
  let line : ℕ → Fin m → (linkDiagram ℓ w).Edge := fun k j => Classical.epsilon fun e =>
    ∀ ν, wordAct Letter.act (w.drop k) (some ℓ) = some ν →
      IsArcAt R (k, true, (oneUprights ν).idxOf j) e
  have hline : ∀ {k ν j}, wordAct Letter.act (w.drop k) (some ℓ) = some ν → ν j = 1 →
      ∀ e, IsArcAt R (k, true, (oneUprights ν).idxOf j) e → line k j = e := by
    intro k ν j hν hj e he
    have hex : ∃ e : (linkDiagram ℓ w).Edge,
        ∀ ν', wordAct Letter.act (w.drop k) (some ℓ) = some ν' →
          IsArcAt R (k, true, (oneUprights ν').idxOf j) e :=
      ⟨e, fun ν' h => by rwa [← Option.some.inj (hν.symm.trans h)]⟩
    exact (Classical.epsilon_spec hex ν hν).unique hR hD (isEnd_upright hℓ hw hν hj) he
  refine ⟨line, ⟨fun e => ?_, fun B₁ a B₂ hsplit c hc => ?_⟩, fun s n ψ hψ => ?_⟩
  · obtain ⟨⟨k, b, i⟩, hg, hb, he⟩ := exists_end_of_edge hR hD e
    obtain rfl : b = true := hb
    obtain ⟨hk, ν, j, hν, hj, rfl⟩ := exists_upright hℓ hw hg
    exact ⟨k, by rw [hB.length_eq]; exact hk.le, ν, j, hν, hj, hline hν hj e he⟩
  · obtain ⟨μ, hl, hr, hμ₀, hμ₁, h₀, h₂⟩ := hB.exists_dartEnds_crossing hsplit hw
    have h₀' := isArcAt_dart hR hD (c, 0)
    have h₂' := isArcAt_dart hR hD (c, 2)
    rw [show ((c, (0 : ZMod 4)) : (linkDiagram ℓ w).Dart).1.val = c.val from rfl,
      show ((c, (0 : ZMod 4)) : (linkDiagram ℓ w).Dart).2.val = 0 from rfl, ← hc, Nat.add_zero,
      h₀] at h₀'
    rw [show ((c, (2 : ZMod 4)) : (linkDiagram ℓ w).Dart).1.val = c.val from rfl,
      show ((c, (2 : ZMod 4)) : (linkDiagram ℓ w).Dart).2.val = 2 from rfl, ← hc, h₂] at h₂'
    refine ⟨hline hμ₁ hl _ ?_, hline hμ₀ hr _ h₂'⟩
    have hend := (isEnd_upright hℓ hw hμ₁ hl).cross hR
    have : Sliced.cross (B₁.length + 1, true, (oneUprights μ).idxOf a.left) =
        (B₁.length, false, (oneUprights μ).idxOf a.left) := by simp [Sliced.cross]
    rw [this] at hend
    simpa [Sliced.cross] using h₀'.cross hR hD hend
  · let Rel : Fin n → (linkDiagram ℓ w).Circle s → Prop := fun i C =>
      ∃ g, ∀ x, ψ x i = xor g (((linesEquiv hℓ hB hw _).trans (circleEquiv hR hD)) x C)
    -- the coordinate at a position
    have hpos : ∀ {k ν j}, k ≤ B.length → wordAct Letter.act (w.drop k) (some ℓ) = some ν →
        ν j = 1 → ∃ i, Rel i ((linkDiagram ℓ w).circleOf s (line k j)) ∧
          ∀ x, regionAt (resolve (B.take k) (stateBit s)).length x true j =
            xor (checker ν j) (ψ x i) := by
      intro k ν j hk hν hj
      obtain ⟨i, hi⟩ := hψ (resolve (B.take k) (stateBit s))
        (resolve (B.drop k) (lowerBits B (stateBit s) k)) (resolve_cut B _ k) ν
        (((hB.drop k).wordAct_resolve _).trans hν) j hj
      refine ⟨i, ?_, hi⟩
      have hg := isEnd_upright hℓ hw hν hj
      obtain ⟨e, he⟩ := exists_isArcAt hR hD hg
      rw [hline hν hj e he]
      obtain ⟨f, hf⟩ := he.exists_endBit_eq (st := s) hR hD hg
      refine ⟨xor (checker ν j) (!f), fun x => ?_⟩
      have hfx := hf (linesEquiv hℓ hB hw _ x)
      have hmem : j ∈ oneUprights ν := by simp [oneUprights, hj]
      have hbit : (((linesEquiv hℓ hB hw (stateBit s)) x).1.getD k []).getD
          ((oneUprights ν).idxOf j) false =
            regionAt (resolve (B.take k) (stateBit s)).length x true j := by
        show ((cutLines ℓ w B (stateBit s) x.1).getD k []).getD _ _ = _
        rw [hB.getD_cutLines _ x k hk ν hν]
        simp [lineBits, regionAt, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hmem)]
      simp only [endBit, if_true, Nat.add_zero, hbit, hi x] at hfx
      simp only [Equiv.trans_apply]
      revert hfx
      generalize circleEquiv hR hD _ _ = z
      cases ψ x i <;> cases checker ν j <;> cases f <;> cases z <;> simp
    -- every circle has a coordinate
    have hex : ∀ C, ∃ i, Rel i C := fun C => by
      obtain ⟨e, rfl⟩ := (linkDiagram ℓ w).circleOf_surjective s C
      obtain ⟨⟨k, b, i⟩, hg, hb, he⟩ := exists_end_of_edge hR hD e
      obtain rfl : b = true := hb
      obtain ⟨hk, ν, j, hν, hj, rfl⟩ := exists_upright hℓ hw hg
      obtain ⟨i, hi, -⟩ := hpos (k := k) (by rw [hB.length_eq]; exact hk.le) hν hj
      exact ⟨i, hline hν hj e he ▸ hi⟩
    choose iOf hiOf using hex
    have huniq : ∀ i i' C, Rel i C → Rel i' C → i = i' := by
      rintro i i' C ⟨g, hg⟩ ⟨g', hg'⟩
      refine eq_of_coord_xor ψ (g := xor g g') fun x => ?_
      rw [hg x, hg' x]
      cases g <;> cases g' <;> simp
    have hinj : Injective iOf := fun C C' h => by
      obtain ⟨g, hg⟩ := hiOf C
      obtain ⟨g', hg'⟩ := hiOf C'
      refine eq_of_coord_xor ((linesEquiv hℓ hB hw _).trans (circleEquiv hR hD)) (g := xor g g')
        fun x => ?_
      have := (hg x).symm.trans ((congrArg (ψ x) h).trans (hg' x))
      revert this
      generalize ((linesEquiv hℓ hB hw _).trans (circleEquiv hR hD)) x C = p,
        ((linesEquiv hℓ hB hw _).trans (circleEquiv hR hD)) x C' = q
      cases g <;> cases g' <;> cases p <;> cases q <;> simp
    obtain ⟨σ⟩ := hB.nonempty_circle_equiv h02 hw s ψ
    refine ⟨Equiv.ofBijective iOf
      (hinj.bijective_of_nat_card_le (by rw [Nat.card_congr σ])), fun k hk ν j hν hj x => ?_⟩
    obtain ⟨i, hi, hbit⟩ := hpos hk hν hj
    rw [Equiv.ofBijective_apply, huniq _ _ _ (hiOf _) hi]
    exact hbit x

end FoamCat.Sl2
