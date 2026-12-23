/-
The drawn closure of a subword against that of the word smoothed at the other letters.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidSubwordLevels

/-!
# The cut match of a subword

The drawn closure of a word, smoothed at the letters outside a subword, and the drawn closure of
the subword can be cut so that the pieces correspond, and along the corresponding pieces a
colouring of a resolution with thick edges at exactly the letters of the subword has the colours
of the restricted colouring.

* `GlFoam.eq_along_conj`: functions that are constant between marks agree along a conjugation.
* `GlFoam.BraidDrawing.endColour`, `GlFoam.BraidDrawing.pieceColour_carrier`: colours of carriers.
* `GlFoam.BraidDrawing.IsSubword.exists_cutMatch`: the match.
-/

namespace GlFoam

open Function

/-- Functions that change only at marked points and are equal at corresponding ones agree along
a conjugation of the parts that takes marks to marks. -/
theorem eq_along_conj {β β' X C : Type*} [Finite β] {p : Equiv.Perm β} {p' : Equiv.Perm β'}
    {w : β → ℕ} {w' : β' → ℕ} (f : (Σ b, Fin (w b + 1)) ≃ Σ b, Fin (w' b + 1))
    (hf : ∀ z, f (cutPerm p w z) = cutPerm p' w' (f z)) {s : X → β} {s' : X → β'}
    (hmark : ∀ x, f ⟨s x, 0⟩ = ⟨s' x, 0⟩) (reach : ∀ b, ∃ n, p^[n] b ∈ Set.range s)
    {c : β → C} {c' : β' → C} (hc : ∀ b, p b ∉ Set.range s → c (p b) = c b)
    (hc' : ∀ b, p' b ∉ Set.range s' → c' (p' b) = c' b) (hx : ∀ x, c (s x) = c' (s' x))
    (z : Σ b, Fin (w b + 1)) : c' (f z).1 = c z.1 := by
  classical
  have hex : ∃ n x, (cutPerm p w)^[n] ⟨s x, 0⟩ = z := by
    obtain ⟨b, k, hk⟩ := z
    obtain ⟨n, x, hn⟩ := reach b
    obtain ⟨j, rfl⟩ := exists_iterate_of_sameCycle
      (show p.SameCycle (s x) b from hn ▸ (sameCycle_iterate p b n).symm)
    exact ⟨k + partCount p w (s x) j, x, by
      rw [iterate_add_apply, cutPerm_iterate_partCount, cutPerm_iterate]⟩
  obtain ⟨x, hn⟩ := Nat.find_spec hex
  have hmin : ∀ i, 0 < i → i ≤ Nat.find hex → ∀ y, (cutPerm p w)^[i] ⟨s x, 0⟩ ≠ ⟨s y, 0⟩ :=
    fun i h₀ hi y hy => Nat.find_min hex (m := Nat.find hex - i) (by omega) ⟨y, by
      rw [← hy, ← iterate_add_apply, Nat.sub_add_cancel hi, hn]⟩
  have key : ∀ i ≤ Nat.find hex, c ((cutPerm p w)^[i] ⟨s x, 0⟩).1 = c (s x) ∧
      c' (f ((cutPerm p w)^[i] ⟨s x, 0⟩)).1 = c (s x) := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨rfl, (congrArg (fun u => c' u.1) (hmark x)).trans (hx x).symm⟩
    | succ i ih =>
      intro hi
      obtain ⟨h₁, h₂⟩ := ih (by omega)
      have hne := hmin (i + 1) (by omega) hi
      rw [iterate_succ_apply'] at hne ⊢
      revert hne h₁ h₂
      generalize (cutPerm p w)^[i] ⟨s x, 0⟩ = u
      intro h₁ h₂ hne
      constructor
      · rcases (Nat.le_of_lt_succ u.2.isLt).eq_or_lt with e | e
        · have hu : u = ⟨u.1, Fin.last _⟩ := sigmaFin_ext rfl e
          rw [hu, cutPerm_apply_last] at hne ⊢
          exact (hc _ fun ⟨y, hy⟩ => hne y (sigmaFin_ext hy.symm rfl)).trans h₁
        · rw [cutPerm_apply_of_lt p w e]
          exact h₁
      · rw [hf]
        have hne' : ∀ y, cutPerm p' w' (f u) ≠ ⟨s' y, 0⟩ := fun y hy =>
          hne y (f.injective (by rw [hf, hy, hmark]))
        revert hne' h₂
        generalize f u = v
        intro h₂ hne'
        rcases (Nat.le_of_lt_succ v.2.isLt).eq_or_lt with e | e
        · have hv : v = ⟨v.1, Fin.last _⟩ := sigmaFin_ext rfl e
          rw [hv, cutPerm_apply_last] at hne' ⊢
          exact (hc' _ fun ⟨y, hy⟩ => hne' y (sigmaFin_ext hy.symm rfl)).trans h₂
        · rw [cutPerm_apply_of_lt p' w' e]
          exact h₂
  obtain ⟨h₁, h₂⟩ := key _ le_rfl
  rw [hn] at h₁ h₂
  rw [h₂, h₁]

namespace BraidDrawing

open DrawnDiagram

variable {m N : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The colour of the point at which a segment ends. -/
noncomputable def endColour (a : Fin (w.length + 1) → Fin m → Fin N)
    (e : Fin (diagram w).numEdges) : Fin N :=
  pointColour w N a (succ w (finProdFinEquiv.symm e))

/-- A run has the colour of its position at the next index. -/
theorem endColour_runEdge (a : Fin (w.length + 1) → Fin m → Fin N) (j : Fin (turn w))
    (q : Fin m) : endColour w a (runEdge w j q) = a (levelIndex w (next w j)) q := by
  simp only [endColour, runEdge, seg]
  rw [finProdFinEquiv.symm_apply_apply]
  simp [pointColour, succ, shift_shift]

variable {w} {r : (diagram w).State}

/-- A carrier has the colour of the end of its segment. -/
theorem pieceColour_carrier (a : LevelColouring w N r) (e : Fin (diagram w).numEdges) :
    pieceColour w N r a.1 ((diagram w).carrier e) = {endColour w a.1 e} := by
  refine pieceColour_head a.2 (ptPos_injective w ?_) ?_
  · rw [← pieceHead_eq, (diagram w).pieceHead_carrier]
    exact pieceHead_eq w (.inl e)
  · rw [(diagram w).pieceThickness_carrier, colour_diagram]
    exact one_ne_zero

/-- At the corner a run has the colour of the top level. -/
theorem endColour_corner (a : LevelColouring w N r) (q : Fin m) :
    endColour w a.1 (runEdge w (corner w) q) = a.1 0 q := by
  rw [endColour_runEdge, ← a.2.1]
  refine congrArg (fun l => a.1 l q) (Fin.ext ?_)
  have := next_iterate_val w (corner w) 1 (by simp only [turn]; omega)
  simp only [iterate_one, corner, turn] at this
  simp only [levelIndex, Fin.val_last, corner]
  omega

/-- A segment of a crossing has the colour below it. -/
theorem endColour_strand (a : Fin (w.length + 1) → Fin m → Fin N) (c : Fin w.length) (l : Bool) :
    endColour w a ((diagram w).strand (c, l)) = a c.succ (bif l then lo w c else hi w c) := by
  rw [strand_eq_runEdge, endColour_runEdge, next_row, levelIndex_rowBelow]

variable {v : List (Fin (m - 1) × Bool)} {ι : Fin v.length → Fin w.length}

/-- With all letters kept the turns are those of the diagram. -/
theorem turnEdge_range_id :
    (diagram v).turnEdge (Set.range fun k : Fin v.length => k)ᶜ = (diagram v).succEdge := by
  refine Equiv.ext fun e => ?_
  rcases (diagram v).isPlain_or_strand ((diagram v).succEdge e) with hp | ⟨y, hy⟩
  · exact (diagram v).turnEdge_of_succ_plain _ hp
  · rw [(diagram v).turnEdge_of_succ_strand _ hy.symm, ← hy,
      (diagram v).turnSide_of_notMem (Set.range fun k : Fin v.length => k)ᶜ (x := y)
        fun h => h ⟨y.1, rfl⟩]

/-- The colour along a run changes only at marks. -/
theorem endColour_turnEdge (hr : ∀ c, wide w r c = true ↔ c ∈ Set.range ι)
    (a : LevelColouring w N r) (e : Fin (diagram w).numEdges)
    (he : (diagram w).turnEdge (Set.range ι)ᶜ e ∉ Set.range (markEdge ι)) :
    endColour w a.1 ((diagram w).turnEdge (Set.range ι)ᶜ e) = endColour w a.1 e := by
  obtain ⟨j, p, rfl⟩ := exists_seg w e
  rw [seg_eq_runEdge] at he ⊢
  revert he
  generalize shift w j p = q
  intro he
  have free : ∀ k, next w j = row w (ι k) → q ≠ lo w (ι k) ∧ q ≠ hi w (ι k) := fun k hk => by
    refine ⟨fun hq => he ?_, fun hq => he ?_⟩
    · exact ⟨.inl (k, false), (turnEdge_runEdge_stop (l := false) hk hq).symm⟩
    · exact ⟨.inl (k, true), (turnEdge_runEdge_stop (l := true) hk hq).symm⟩
  rw [turnEdge_runEdge_pass free, endColour_runEdge, endColour_runEdge]
  by_cases hrow : ∃ c, next w j = row w c
  · obtain ⟨c, hc⟩ := hrow
    rw [hc, next_row, levelIndex_row, levelIndex_rowBelow]
    by_cases hw : wide w r c = true
    · obtain ⟨k, rfl⟩ := (hr c).1 hw
      exact colour_below_of_ne a.2 _ (free k hc).1 (free k hc).2
    · have := a.2.2 c
      rw [if_neg hw] at this
      rw [this]
  · exact congrFun (level_next w a.1 a.2.1 fun c hc => hrow ⟨c, hc⟩) q

namespace IsSubword

variable (h : IsSubword v w ι)

include h

/-- The letters of the subword as the crossings that are kept. -/
noncomputable def keptCrossing :
    Fin (diagram v).numCrossings ≃ {c : Fin (diagram w).numCrossings // c ∉ (Set.range ι)ᶜ} :=
  (Equiv.ofInjective ι h.strictMono.injective).trans
    (Equiv.subtypeEquivRight fun _ => not_not.symm)

variable (hr : ∀ c, wide w r c = true ↔ c ∈ Set.range ι) (a : LevelColouring w N r)

include hr

/-- At corresponding marks the colours are those of the restriction. -/
theorem endColour_markEdge (x : (Fin v.length × Bool) ⊕ Fin m) :
    endColour v (h.restrict hr a).1 (markEdge (fun k : Fin v.length => k) x) =
      endColour w a.1 (markEdge ι x) := by
  rcases x with ⟨k, l⟩ | q
  · simp only [markEdge, Sum.elim_inl, endColour_strand, (h.lo_hi k).1, (h.lo_hi k).2]
    rfl
  · simp only [markEdge, Sum.elim_inr, endColour_corner]
    rfl

omit hr in
/-- The segments of the subword and those of the word cut alike, with the same colours. -/
theorem exists_conj : ∃ (cuts : Fin (diagram v).numEdges → ℕ)
    (cuts' : Fin (diagram w).numEdges → ℕ)
    (f : (diagram v).CutBit cuts ≃ (diagram w).TurnBit (Set.range ι)ᶜ cuts'),
    (∀ b, f (cutPerm (diagram v).succEdge cuts b) =
        cutPerm ((diagram w).turnEdge (Set.range ι)ᶜ)
          (fun e => (diagram w).turnParts (Set.range ι)ᶜ e + cuts' e) (f b)) ∧
      (∀ x, f ((diagram v).startBit cuts x) =
        ⟨(diagram w).strand ((h.keptCrossing x.1).1, x.2), 0⟩) ∧
      ∀ {N : ℕ} {r : (diagram w).State} (hr : ∀ c, wide w r c = true ↔ c ∈ Set.range ι)
        (a : LevelColouring w N r) (b : (diagram v).CutBit cuts),
        endColour w a.1 (f b).1 = endColour v (h.restrict hr a).1 b.1 := by
  have hid := IsSubword.id v
  choose e he using fun x : (Fin v.length × Bool) ⊕ Fin m =>
    exists_isNextMark v (markStart v x).1 (markStart v x).2
  have hv : ∀ x, ∃ n, (diagram v).succEdge^[n + 1] (markEdge (fun k : Fin v.length => k) x) =
      markEdge (fun k : Fin v.length => k) (e x) ∧ ∀ j < n,
        (diagram v).succEdge^[j + 1] (markEdge (fun k : Fin v.length => k) x) ∉
          Set.range (markEdge fun k : Fin v.length => k) := fun x => by
    simpa only [turnEdge_range_id] using hid.exists_return (he x)
  have hreach : ∀ b, ∃ n, (diagram v).succEdge^[n] b ∈
      Set.range (markEdge fun k : Fin v.length => k) := fun b => by
    simpa only [turnEdge_range_id] using
      exists_iterate_mem_range (ι := fun k : Fin v.length => k) b
  have : IsEmpty (cyclesWithin (diagram v).succEdge
      (Set.range (markEdge fun k : Fin v.length => k))ᶜ) :=
    Set.isEmpty_coe_sort.2 (cyclesWithin_eq_empty fun y _ =>
      (hreach y).imp fun n hn hn' => hn' hn)
  have : IsEmpty (cyclesWithin ((diagram w).turnEdge (Set.range ι)ᶜ)
      (Set.range (markEdge ι))ᶜ) :=
    Set.isEmpty_coe_sort.2 (cyclesWithin_eq_empty fun y _ =>
      (exists_iterate_mem_range (ι := ι) y).imp fun n hn hn' => hn' hn)
  obtain ⟨d, d', f, hf, hf'⟩ := exists_cutPerm_conj hid.markEdge_injective h.markEdge_injective
    hv (fun x => h.exists_return (he x)) (Equiv.equivOfIsEmpty _ _) (fun _ => 0)
    ((diagram w).turnParts (Set.range ι)ᶜ)
  refine ⟨fun e => 0 + d e, d', f, hf, fun x => hf' (.inl x), fun {N r} hr a b => ?_⟩
  exact eq_along_conj f hf hf' hreach
    (c := endColour v (h.restrict hr a).1) (c' := endColour w a.1)
    (fun u hu => by
      rw [← turnEdge_range_id] at hu ⊢
      exact endColour_turnEdge (fun c => by simp) (h.restrict hr a) u hu)
    (fun u hu => endColour_turnEdge hr a u hu) (h.endColour_markEdge hr a) b

omit hr in
/-- **The match.**  The drawn closures of the subword and of the word smoothed at the other
letters correspond after cuts, with corresponding colours on corresponding bits. -/
theorem exists_cutMatch : ∃ M : CutMatch (diagram v) (diagram w) (Set.range ι)ᶜ,
    (∀ k, (M.crossing k).1 = ι k) ∧
      ∀ {N : ℕ} {r : (diagram w).State} (hr : ∀ c, wide w r c = true ↔ c ∈ Set.range ι)
        (a : LevelColouring w N r) (b : (diagram v).Bit M.cuts),
        pieceColour w N r a.1 ((diagram w).bitPiece M.cuts' (M.bit b)) =
          pieceColour v N (fullState v) (h.restrict hr a).1 ((diagram v).bitPiece M.cuts b) := by
  obtain ⟨cuts, cuts', f, hf, hf', hcol⟩ := h.exists_conj
  refine ⟨CutMatch.ofConj h.keptCrossing f hf hf', fun _ => rfl, fun {N r} hr a b => ?_⟩
  rcases b with ⟨k, i⟩ | b
  · change Fin v.length at k
    show ladderColour w N r a.1 (ι k) (Fin.castAdd 2 i) =
      ladderColour v N (fullState v) (h.restrict hr a).1 k (Fin.castAdd 2 i)
    unfold ladderColour
    rw [if_pos ((hr (ι k)).2 ⟨k, rfl⟩), if_pos (by simp)]
    simp only [restrict, (h.lo_hi k).1, (h.lo_hi k).2, h.castSucc_eq_levelMap hr a k]
    rfl
  · show pieceColour w N r a.1
        ((diagram w).bitPiece cuts' ((diagram w).turnBit (Set.range ι)ᶜ cuts' (f b))) =
      pieceColour v N (fullState v) (h.restrict hr a).1 ((diagram v).carrier b.1)
    rw [pieceColour_carrier, ← hcol hr a b]
    rcases turnBit_cases (f b) with ⟨⟨c, l⟩, hc, hz, hk⟩ | ⟨d, hd⟩
    · rw [turnBit_upright hc hz hk, congrArg (endColour w a.1) hz]
      change Fin w.length at c
      have hw : wide w r c = false := Bool.eq_false_iff.2 fun e => hc ((hr c).1 e)
      have hs := a.2.2 c
      rw [if_neg (by simp [hw])] at hs
      show ladderColour w N r a.1 c (Fin.castAdd 2 _) = _
      rw [endColour_strand, hs]
      unfold ladderColour
      rw [if_neg (by simp [hw])]
      cases l <;> split_ifs <;> rfl
    · rw [hd, turnBit_turnCut]
      exact pieceColour_carrier a d.1

end IsSubword

end BraidDrawing

end GlFoam
