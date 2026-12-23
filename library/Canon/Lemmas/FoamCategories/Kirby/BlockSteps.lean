/-
A segment of a block changes by two parallels.
-/
import Canon.Lemmas.FoamCategories.Kirby.BlockForms
import Canon.Lemmas.FoamCategories.Kirby.CrossingWordInverse

/-!
# The three kinds of steps of a block

A block of junction, cabled layer and junction moves to a planar word followed by a word of
crossings.  When one segment changes from `b` parallels to `b + 2`, the planar word stays the
same up to moves if its two ends differ, gains a circle if both have `b`, and passes a saddle if
both have `b + 2`.  No other point may carry more parallels than both its neighbours.

## Main definitions

* `FoamCat.IsStepWord`: two words that are apart in the degree `δ`.
* `FoamCat.IsChange`: the three possibilities for a changing segment.

## Main results

* `FoamCat.cross_block`, `FoamCat.cup_block`, `FoamCat.cap_block`: the forms of blocks.
* `FoamCat.isChange_pairRow_crossings`, `FoamCat.isChange_pairRow_cups`: a changed point.
* `FoamCat.isChange_cupPiece`, `FoamCat.isChange_capPiece`: a changed cup or cap.
-/

open BarNatan Diagram.Layered

namespace FoamCat

open PlanarPiece

variable (k : Type) [CommRing k]

/-- The words move to planar words, followed by the same crossings, which are apart in the
degree `δ`. -/
def IsStepWord (δ : ℤ) (n : ℕ) (w w' : List PlanarPiece) : Prop :=
  ∃ (b : ℕ) (u u' v : List PlanarPiece) (D D' : TemperleyLiebB.Diagram n b) (l l' : ℕ),
    IsCrossingWord b v ∧ WordMove n w (u ++ v) ∧ WordMove n w' (u' ++ v) ∧
      HasSmoothing k n u D l ∧ HasSmoothing k n u' D' l' ∧ IsApart δ D l D' l'

/-- The change of a segment from `b` to `b + 2` parallels, its neighbours carrying `L` and `R`. -/
def IsChange (n b L R : ℕ) (w w' : List PlanarPiece) : Prop :=
  (L = b → R = b → IsStepWord k 1 n w w') ∧
    (L = b + 2 → R = b + 2 → IsStepWord k (-1) n w w') ∧
    (L ≠ R → WordMove n w w' ∧ IsStepWord k 0 n w w')

variable {k} {r n m b : ℕ} {u u₁ u₂ v w w' w₁ w₁' : List PlanarPiece}

theorem IsStepWord.symm {δ : ℤ} (h : IsStepWord k δ n w w') : IsStepWord k δ n w' w :=
  let ⟨b, u, u', v, D, D', l, l', hv, e, e', hu, hu', ha⟩ := h
  ⟨b, u', u, v, D', D, l', l, hv, e', e, hu', hu, ha.symm⟩

theorem IsStepWord.of_move {δ : ℤ} (h : IsStepWord k δ n w w') (e : WordMove n w₁ w)
    (e' : WordMove n w₁' w') : IsStepWord k δ n w₁ w₁' :=
  let ⟨b, u, u', v, D, D', l, l', hv, f, f', hu, hu', ha⟩ := h
  ⟨b, u, u', v, D, D', l, l', hv, e.trans f, e'.trans f', hu, hu', ha⟩

theorem IsChange.of_move {L R : ℕ} (h : IsChange k n b L R w w') (e : WordMove n w₁ w)
    (e' : WordMove n w₁' w') : IsChange k n b L R w₁ w₁' :=
  ⟨fun hL hR => (h.1 hL hR).of_move e e', fun hL hR => (h.2.1 hL hR).of_move e e',
    fun hne => ⟨e.trans ((h.2.2 hne).1.trans e'.symm), (h.2.2 hne).2.of_move e e'⟩⟩

/-- Planar words without circle, apart in the degree zero from themselves. -/
theorem isStepWord_refl (hu : IsCapsCups n u) (hv : IsCrossingWord (wordAfter n u) v)
    (h : WordMove n w (u ++ v)) (h' : WordMove n w' (u ++ v)) : IsStepWord k 0 n w w' := by
  obtain ⟨b, D, hD⟩ := hu.exists_hasSmoothing k
  rw [hD.wordAfter_eq] at hv
  exact ⟨b, u, u, v, D, D, 0, 0, hv, h, h', hD, hD, by simpa using isApart_birth D 0 0⟩

/-- A circle inside a planar word. -/
theorem isStepWord_circle [Nontrivial k] {j : ℕ} (hu : IsCapsCups n (u₁ ++ u₂))
    (hu₁ : IsCapsCups n u₁) (hu₂ : IsCapsCups (wordAfter n u₁) u₂) (hj : j ≤ wordAfter n u₁)
    (hv : IsCrossingWord (wordAfter n (u₁ ++ u₂)) v) (h : WordMove n w (u₁ ++ u₂ ++ v))
    (h' : WordMove n w' (u₁ ++ [.cup j, .cap j] ++ u₂ ++ v)) : IsStepWord k 1 n w w' := by
  obtain ⟨b₁, D₁, hD₁⟩ := hu₁.exists_hasSmoothing k
  rw [hD₁.wordAfter_eq] at hj hu₂
  obtain ⟨b₂, D₂, hD₂⟩ := hu₂.exists_hasSmoothing k
  obtain ⟨b, D, hD⟩ := hu.exists_hasSmoothing k
  obtain rfl : b₂ = b := by
    rw [← hD.wordAfter_eq, wordAfter_append, hD₁.wordAfter_eq, hD₂.wordAfter_eq]
  rw [hD.wordAfter_eq] at hv
  obtain ⟨rfl, hl⟩ := hD.unique (hD₁.append hD₂)
  have hc := hD₁.insert_circle hD₂ hj
  rw [← hl] at hc
  exact ⟨b₂, _, _, v, _, _, 0, 0 + 1, hv, h, h', hD, hc, by simpa using isApart_birth _ 0 (0 + 1)⟩

/-- A cap and a cup on top of a planar word. -/
theorem isStepWord_saddle_above [Nontrivial k] {j : ℕ} (hu : IsCapsCups n u)
    (hu' : IsCapsCups n (u ++ [.cap j, .cup j])) (hj : j + 2 ≤ wordAfter n u)
    (hv : IsCrossingWord (wordAfter n u) v) (h : WordMove n w (u ++ [.cap j, .cup j] ++ v))
    (h' : WordMove n w' (u ++ v)) : IsStepWord k (-1) n w w' := by
  obtain ⟨b, D, hD⟩ := hu.exists_hasSmoothing k
  rw [hD.wordAfter_eq] at hj hv
  obtain ⟨m, rfl⟩ : ∃ m, b = m + 2 := ⟨b - 2, by omega⟩
  obtain ⟨b', D', hD'⟩ := hu'.exists_hasSmoothing k
  obtain rfl : b' = m + 2 := by
    rw [← hD'.wordAfter_eq, wordAfter_append, hD.wordAfter_eq]
    rfl
  exact ⟨_, _, _, v, D', D, 0, 0, hv, h, h', hD', hD,
    (hD.isApart_saddle_above (by omega) hD').symm⟩

/-- A cap and a cup below a planar word. -/
theorem isStepWord_saddle_below [Nontrivial k] {j : ℕ} (hu : IsCapsCups n u)
    (hu' : IsCapsCups n ([.cap j, .cup j] ++ u)) (hj : j + 2 ≤ n)
    (hv : IsCrossingWord (wordAfter n u) v) (h : WordMove n w ([.cap j, .cup j] ++ u ++ v))
    (h' : WordMove n w' (u ++ v)) : IsStepWord k (-1) n w w' := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨b, D, hD⟩ := hu.exists_hasSmoothing k
  rw [hD.wordAfter_eq] at hv
  obtain ⟨b', D', hD'⟩ := hu'.exists_hasSmoothing k
  obtain rfl : b' = b := by
    rw [← hD'.wordAfter_eq, wordAfter_append, ← hD.wordAfter_eq]
    rfl
  exact ⟨_, _, _, v, D', D, 0, 0, hv, h, h', hD', hD,
    (hD.isApart_saddle_below (by omega) hD').symm⟩

/-! ### The forms of blocks -/

variable {a : ℕ} {pw qw : List (TangleStrand r)} {x x' y : TangleStrand r}
  {A C P PA PC Q QA QC : List ℕ}

theorem isCrossingWord_grid (o : Bool) : ∀ A B : ℕ, IsCrossingWord (A + B) (grid o A B)
  | 0, _ => fun p hp => by simp [grid] at hp
  | A + 1, B => by
    have hrow : ∀ B, IsCrossingWord (B + 1) (crossingRow o B) := by
      intro B
      induction B with
      | zero => exact fun p hp => by simp [crossingRow] at hp
      | succ B ih =>
        intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact ⟨0, o, by omega, rfl⟩
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
          obtain ⟨i, o', hi, rfl⟩ := ih q hq
          exact ⟨1 + i, o', by omega, rfl⟩
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      obtain ⟨i, o', hi, rfl⟩ := isCrossingWord_grid o A B q hq
      exact ⟨1 + i, o', by omega, rfl⟩
    · obtain ⟨i, o', hi, rfl⟩ := hrow B p hp
      exact ⟨i, o', by omega, rfl⟩

theorem IsCrossingWord.move (h : IsCrossingWord n w) (c m : ℕ) :
    IsCrossingWord (c + n + m) (w.map (PlanarPiece.move c)) := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  obtain ⟨i, o, hi, rfl⟩ := h q hq
  exact ⟨c + i, o, by omega, rfl⟩

/-- **The block of a crossing.** -/
theorem cross_block (o : Bool) {α β α₁ β₁ : ℕ}
    (hA : IsTurnRow a (pw ++ [x, y] ++ qw) A (P ++ [α, β] ++ Q)) (hP : IsTurnRow a pw P PC)
    (hQ : IsTurnRow a qw Q QC) (hα : IsTurnback a α α₁) (hβ : IsTurnback a β β₁) :
    WordMove A.sum
      (rowWord a (pw ++ [x, y] ++ qw) A (P ++ [α, β] ++ Q) ++
        (grid o α β).map (PlanarPiece.move P.sum) ++
        rowWord a (pw ++ [y, x] ++ qw) (P ++ [β, α] ++ Q) (PC ++ [β₁, α₁] ++ QC))
      (pairRow a (pw ++ [x, y] ++ qw) A (P ++ [α, β] ++ Q) (PC ++ [α₁, β₁] ++ QC) ++
        (grid o α₁ β₁).map (PlanarPiece.move PC.sum)) := by
  obtain ⟨f, f'⟩ := fits_rowWord hA
  have hC : IsTurnRow a (pw ++ [x, y] ++ qw) (P ++ [α, β] ++ Q) (PC ++ [α₁, β₁] ++ QC) :=
    (hP.append (w' := [x, y]) (As' := [α, β]) (Bs' := [α₁, β₁]) ⟨hα, hβ, trivial⟩).append hQ
  rw [List.append_assoc]
  refine (WordMove.append_left f ?_).trans
    ((WordMove.of_eq (List.append_assoc _ _ _).symm).trans ((rowWord_pairRow hA hC).append _))
  rw [f', show (P ++ [α, β] ++ Q).sum = P.sum + (α + β) + Q.sum by simp [Nat.add_assoc]]
  exact crossing_slide o hP hQ hα hβ x y

/-- **The block of a cup.** -/
theorem cup_block {μ L R : ℕ} (hA : IsTurnRow a (pw ++ qw) A (P ++ Q)) (hP : IsTurnRow a pw P PC)
    (hQ : IsTurnRow a qw Q QC) (hL : IsTurnback a μ L) (hR : IsTurnback a μ R) :
    WordMove A.sum
      (rowWord a (pw ++ qw) A (P ++ Q) ++ (nestedCups μ).map (PlanarPiece.move P.sum) ++
        rowWord a (pw ++ [x, x'] ++ qw) (P ++ [μ, μ] ++ Q) (PC ++ [L, R] ++ QC))
      (pairRow a (pw ++ qw) A (P ++ Q) (PC ++ QC) ++
        (cupPiece a x x' μ L R).map (PlanarPiece.move PC.sum)) := by
  obtain ⟨f, f'⟩ := fits_rowWord hA
  rw [List.append_assoc]
  refine (WordMove.append_left f ?_).trans
    ((WordMove.of_eq (List.append_assoc _ _ _).symm).trans
      ((rowWord_pairRow hA (hP.append hQ)).append _))
  rw [f', List.sum_append]
  exact cup_slide hP hQ hL hR x x'

/-- **The block of a cap.** -/
theorem cap_block {μ L R : ℕ} (hC : IsTurnRow a (pw ++ qw) (P ++ Q) C) (hP : IsTurnRow a pw PA P)
    (hQ : IsTurnRow a qw QA Q) (hL : IsTurnback a L μ) (hR : IsTurnback a R μ) :
    WordMove (PA ++ [L, R] ++ QA).sum
      (rowWord a (pw ++ [x, x'] ++ qw) (PA ++ [L, R] ++ QA) (P ++ [μ, μ] ++ Q) ++
        (nestedCaps μ).map (PlanarPiece.move P.sum) ++ rowWord a (pw ++ qw) (P ++ Q) C)
      ((capPiece a x x' μ L R).map (PlanarPiece.move PA.sum) ++
        pairRow a (pw ++ qw) (PA ++ QA) (P ++ Q) C) := by
  obtain ⟨f, f'⟩ := fits_capPiece hL hR x x'
  rw [show (PA ++ [L, R] ++ QA).sum = PA.sum + (L + R) + QA.sum by simp [Nat.add_assoc]]
  refine ((cap_slide hP hQ hL hR x x').append _).trans ?_
  rw [List.append_assoc]
  rw [capPiece] at f f'
  refine WordMove.append_left ((f.move _).pad _) ?_
  have h := rowWord_pairRow (hP.append hQ) hC
  rw [List.sum_append] at h
  rw [(f.move _).wordAfter_pad, f.wordAfter_move, f', Nat.add_zero]
  exact h

/-! ### A changed point -/

theorem IsTurnRow.take_drop : ∀ {w : List (TangleStrand r)} {A B : List ℕ}, IsTurnRow a w A B →
    ∀ i : ℕ, IsTurnRow a (w.take i) (A.take i) (B.take i) ∧
      IsTurnRow a (w.drop i) (A.drop i) (B.drop i)
  | [], [], [], _, i => by simp [IsTurnRow]
  | _ :: _, _ :: _, _ :: _, h, 0 => ⟨trivial, h⟩
  | _ :: _, _ :: _, _ :: _, h, i + 1 => ⟨⟨h.1, (h.2.take_drop i).1⟩, (h.2.take_drop i).2⟩
  | [], _ :: _, _, h, _ => h.elim
  | [], [], _ :: _, h, _ => h.elim
  | _ :: _, [], _, h, _ => h.elim
  | _ :: _, _ :: _, [], h, _ => h.elim

theorem HasNoPeak.take_drop : ∀ {A B C : List ℕ}, HasNoPeak A B C → ∀ i : ℕ,
    HasNoPeak (A.take i) (B.take i) (C.take i) ∧ HasNoPeak (A.drop i) (B.drop i) (C.drop i)
  | A :: As, B :: Bs, C :: Cs, h, 0 => ⟨trivial, h⟩
  | _ :: _, _ :: _, _ :: _, h, i + 1 => ⟨⟨h.1, (h.2.take_drop i).1⟩, (h.2.take_drop i).2⟩
  | [], B, C, _, i => by simp [HasNoPeak]
  | _ :: _, [], C, _, i => by simp [HasNoPeak]
  | _ :: _, _ :: _, [], _, i => by simp [HasNoPeak]

theorem eq_take_cons_drop {α : Type*} : ∀ {l : List α} {i : ℕ} {x : α}, l[i]? = some x →
    l = l.take i ++ x :: l.drop (i + 1) ∧ ∀ y, l.set i y = l.take i ++ y :: l.drop (i + 1)
  | _ :: _, 0, _, h => by simp at h; subst h; simp
  | z :: l, i + 1, x, h => by
    obtain ⟨h₁, h₂⟩ := eq_take_cons_drop (l := l) (i := i) (by simpa using h)
    exact ⟨congrArg (z :: ·) h₁, fun y => congrArg (z :: ·) (h₂ y)⟩
  | [], _, _, h => by simp at h

theorem isTurnback_of_two {L M : ℕ} (hab : a ≤ b) (hL : L = b ∨ L = b + 2)
    (hM : M = b ∨ M = b + 2) : IsTurnback a L M := by
  rcases hL with rfl | rfl <;> rcases hM with rfl | rfl
  exacts [Or.inl rfl, Or.inr (Or.inl ⟨rfl, hab⟩), Or.inr (Or.inr ⟨rfl, hab⟩), Or.inl rfl]

variable {ws : List (TangleStrand r)} {M : List ℕ} {i L R : ℕ}

/-- The change of one middle multiplicity of two junctions, split at its point. -/
theorem exists_pairRow_split (hab : a ≤ b) (hAM : IsTurnRow a ws A M) (hMC : IsTurnRow a ws M C)
    (hp : HasNoPeak A M C) (hA : A[i]? = some L) (hM : M[i]? = some b) (hC : C[i]? = some R)
    (hL : L = b ∨ L = b + 2) (hR : R = b ∨ R = b + 2) :
    ∃ (w₁ w₂ : List (TangleStrand r)) (z : TangleStrand r) (A₁ A₂ M₁ M₂ C₁ C₂ : List ℕ),
      A.sum = A₁.sum + (L + A₂.sum) ∧ C.sum = C₁.sum + (R + C₂.sum) ∧
      IsTurnRow a w₁ A₁ M₁ ∧ IsTurnRow a w₁ M₁ C₁ ∧ IsTurnRow a w₂ A₂ M₂ ∧ IsTurnRow a w₂ M₂ C₂ ∧
      IsCapsCups A₁.sum (pairRow a w₁ A₁ M₁ C₁) ∧ IsCapsCups A₂.sum (pairRow a w₂ A₂ M₂ C₂) ∧
      IsTurnRow a ws A (M.set i (b + 2)) ∧ IsTurnRow a ws (M.set i (b + 2)) C ∧
      (∀ m, m = b ∨ m = b + 2 → pairRow a ws A (M.set i m) C = pairRow a w₁ A₁ M₁ C₁ ++
        (slotWord a z L m ++ slotWord a z m R ++
          (pairRow a w₂ A₂ M₂ C₂).map (PlanarPiece.move R)).map (PlanarPiece.move C₁.sum)) ∧
      M.set i b = M := by
  obtain ⟨hlA, hlM⟩ := hAM.length_eq
  obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.1 hM
  obtain ⟨z, hz⟩ : ∃ z, ws[i]? = some z := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨ew, -⟩ := eq_take_cons_drop hz
  obtain ⟨eA, -⟩ := eq_take_cons_drop hA
  obtain ⟨eM, eM'⟩ := eq_take_cons_drop hM
  obtain ⟨eC, -⟩ := eq_take_cons_drop hC
  have h₁ := (hAM.take_drop i).1
  have h₁' := (hMC.take_drop i).1
  have h₂ := (hAM.take_drop (i + 1)).2
  have h₂' := (hMC.take_drop (i + 1)).2
  refine ⟨_, _, z, _, _, _, _, _, _, ?_, ?_, h₁, h₁', h₂, h₂',
    isCapsCups_pairRow h₁ h₁' (hp.take_drop i).1,
    isCapsCups_pairRow h₂ h₂' (hp.take_drop (i + 1)).2, ?_, ?_, ?_, (eM' b).trans eM.symm⟩
  · conv_lhs => rw [eA, List.sum_append, List.sum_cons]
  · conv_lhs => rw [eC, List.sum_append, List.sum_cons]
  · have h := h₁.append (IsTurnRow.cons (x := z) (isTurnback_of_two hab hL (Or.inr rfl)) h₂)
    rwa [← ew, ← eA, ← eM'] at h
  · have h := h₁'.append (IsTurnRow.cons (x := z) (isTurnback_of_two hab (Or.inr rfl) hR) h₂')
    rwa [← ew, ← eC, ← eM'] at h
  · intro m hm
    have h := pairRow_append h₁ h₁' (z :: ws.drop (i + 1)) (L :: A.drop (i + 1))
      (m :: M.drop (i + 1)) (R :: C.drop (i + 1))
    rw [← ew, ← eA, ← eC, ← eM'] at h
    exact h

/-- **A changed point under caps**, below crossings. -/
theorem isChange_pairRow_crossings [Nontrivial k] {pre : List PlanarPiece} (hab : a ≤ b)
    (hpre : MovesToCaps n pre) (hn : wordAfter n pre = A.sum) (hfpre : Fits n pre)
    (hAM : IsTurnRow a ws A M) (hMC : IsTurnRow a ws M C) (hp : HasNoPeak A M C)
    (hA : A[i]? = some L) (hM : M[i]? = some b) (hC : C[i]? = some R)
    (hL : L = b ∨ L = b + 2) (hR : R = b ∨ R = b + 2) (hv : IsCrossingWord C.sum v) :
    IsChange k n b L R (pre ++ pairRow a ws A M C ++ v)
      (pre ++ pairRow a ws A (M.set i (b + 2)) C ++ v) := by
  obtain ⟨w₁, w₂, z, A₁, A₂, M₁, M₂, C₁, C₂, eA, eC, h₁, h₁', h₂, h₂', hc₁, hc₂, h₃, h₃', hP,
    hset⟩ := exists_pairRow_split hab hAM hMC hp hA hM hC hL hR
  obtain ⟨f₁, f₁'⟩ := fits_pairRow h₁ h₁'
  obtain ⟨f₂, f₂'⟩ := fits_pairRow h₂ h₂'
  set U := pre ++ (pairRow a w₁ A₁ M₁ C₁ ++
    ((pairRow a w₂ A₂ M₂ C₂).map (PlanarPiece.move L)).map (PlanarPiece.move C₁.sum))
  have hU : IsCapsCups n U := by
    refine IsCapsCups.prepend hpre ?_
    rw [hn, eA]
    exact hc₁.beside ((isCapsCups_nil L).beside hc₂ rfl) f₁'
  have hUn : wordAfter n U = C₁.sum + (L + C₂.sum) := by
    rw [wordAfter_append, hn, wordAfter_append, eA, f₁.wordAfter_pad, f₁',
      (f₂.move L).wordAfter_move, f₂.wordAfter_move, f₂']
  have htop : ∀ m, m = b ∨ m = b + 2 → WordMove n (pre ++ pairRow a ws A (M.set i m) C)
      (U ++ (slotWord a z L m ++ slotWord a z m R).map (PlanarPiece.move C₁.sum)) := by
    intro m hm
    obtain ⟨g, g'⟩ := (isTurnback_of_two hab hL hm).fits_slotWord z
    obtain ⟨g₂, g₂'⟩ := (isTurnback_of_two hab hm hR).fits_slotWord z
    have g₂'' : Fits (wordAfter L (slotWord a z L m)) (slotWord a z m R) := g'.symm ▸ g₂
    have e := WordMove.interchange (fits_append.2 ⟨g, g₂''⟩) f₂
    rw [wordAfter_append, g', g₂'] at e
    rw [hP m hm, show U ++ _ = pre ++ (pairRow a w₁ A₁ M₁ C₁ ++
      (((pairRow a w₂ A₂ M₂ C₂).map (PlanarPiece.move L)).map (PlanarPiece.move C₁.sum) ++
        (slotWord a z L m ++ slotWord a z m R).map (PlanarPiece.move C₁.sum))) by simp [U]]
    refine WordMove.append_left hfpre ?_
    rw [hn, eA]
    refine WordMove.append_left (f₁.pad _) ?_
    rw [f₁.wordAfter_pad, f₁', ← List.map_append]
    exact e.move C₁.sum
  have hu : IsCapsCups n (pre ++ pairRow a ws A M C) :=
    IsCapsCups.prepend hpre (hn.symm ▸ isCapsCups_pairRow hAM hMC hp)
  have huC : wordAfter n (pre ++ pairRow a ws A M C) = C.sum := by
    rw [wordAfter_append, hn, (fits_pairRow hAM hMC).2]
  have hb := htop b (Or.inl rfl)
  have hb' := htop (b + 2) (Or.inr rfl)
  rw [hset] at hb
  obtain ⟨⟨s₁, s₁'⟩, ⟨s₂, s₂'⟩, s₃, s₄⟩ := slotWord_pair_cases (a := a) (b := b) z
  obtain ⟨hc, -⟩ := turnbackPlace_le hab z
  refine ⟨?_, ?_, fun hne => ?_⟩
  · rintro rfl rfl
    rw [s₁, List.map_nil, List.append_nil] at hb
    rw [s₁'] at hb'
    refine isStepWord_circle (u₁ := U) (u₂ := []) (v := v)
      (j := C₁.sum + turnbackPlace a z R (R + 2))
      (by simpa using hU) hU (isCapsCups_nil _) (by omega) ?_ ?_ ?_
    · rw [List.append_nil, hUn, ← eC]
      exact hv
    · simpa using hb.append v
    · simpa using hb'.append v
  · rintro rfl rfl
    rw [s₂] at hb
    rw [s₂', List.map_nil, List.append_nil] at hb'
    refine isStepWord_saddle_above (j := C₁.sum + turnbackPlace a z b (b + 2)) hU
      (hu.of_move (by simpa using hb.symm) ?_) (by omega) ?_ (by simpa using hb.append v)
      (hb'.append v)
    · simp [hU.1, PlanarPiece.crossings]
    · rw [hUn, ← eC]
      exact hv
  · have e : pairRow a ws A M C = pairRow a ws A (M.set i (b + 2)) C := by
      conv_lhs => rw [← hset]
      rw [hP b (Or.inl rfl), hP (b + 2) (Or.inr rfl)]
      rcases hL with rfl | rfl <;> rcases hR with rfl | rfl
      exacts [absurd rfl hne, by rw [s₄], by rw [s₃], absurd rfl hne]
    rw [← e]
    exact ⟨.refl _ _, isStepWord_refl hu (huC ▸ hv) (.refl _ _) (.refl _ _)⟩

/-- **A changed point under cups.** -/
theorem isChange_pairRow_cups [Nontrivial k] {W : List PlanarPiece} (hab : a ≤ b)
    (hAM : IsTurnRow a ws A M) (hMC : IsTurnRow a ws M C) (hp : HasNoPeak A M C)
    (hA : A[i]? = some L) (hM : M[i]? = some b) (hC : C[i]? = some R)
    (hL : L = b ∨ L = b + 2) (hR : R = b ∨ R = b + 2) (hW : MovesToCups C.sum W) :
    IsChange k A.sum b L R (pairRow a ws A M C ++ W)
      (pairRow a ws A (M.set i (b + 2)) C ++ W) := by
  obtain ⟨w₁, w₂, z, A₁, A₂, M₁, M₂, C₁, C₂, eA, eC, h₁, h₁', h₂, h₂', hc₁, hc₂, h₃, h₃', hP,
    hset⟩ := exists_pairRow_split hab hAM hMC hp hA hM hC hL hR
  obtain ⟨f₁, f₁'⟩ := fits_pairRow h₁ h₁'
  obtain ⟨f₂, f₂'⟩ := fits_pairRow h₂ h₂'
  set U := pairRow a w₁ A₁ M₁ C₁ ++
    ((pairRow a w₂ A₂ M₂ C₂).map (PlanarPiece.move R)).map (PlanarPiece.move C₁.sum) ++ W
  have hUa : wordAfter (A₁.sum + (R + A₂.sum)) (pairRow a w₁ A₁ M₁ C₁ ++
      ((pairRow a w₂ A₂ M₂ C₂).map (PlanarPiece.move R)).map (PlanarPiece.move C₁.sum)) =
      C.sum := by
    rw [wordAfter_append, f₁.wordAfter_pad, f₁', (f₂.move R).wordAfter_move, f₂.wordAfter_move,
      f₂', eC]
  have hU : IsCapsCups (A₁.sum + (R + A₂.sum)) U :=
    (hc₁.beside ((isCapsCups_nil R).beside hc₂ rfl) f₁').append (hUa.symm ▸ hW)
  have hbot : ∀ m, m = b ∨ m = b + 2 → WordMove A.sum (pairRow a ws A (M.set i m) C ++ W)
      ((slotWord a z L m ++ slotWord a z m R).map (PlanarPiece.move A₁.sum) ++ U) := by
    intro m hm
    obtain ⟨g, g'⟩ := (isTurnback_of_two hab hL hm).fits_slotWord z
    obtain ⟨g₂, g₂'⟩ := (isTurnback_of_two hab hm hR).fits_slotWord z
    have g₂'' : Fits (wordAfter L (slotWord a z L m)) (slotWord a z m R) := g'.symm ▸ g₂
    have e := (WordMove.interchange f₁ (fits_append.2 ⟨g, g₂''⟩)).pad A₂.sum
    rw [f₁', Nat.add_assoc, ← eA] at e
    rw [hP m hm]
    refine (WordMove.of_eq (by simp)).trans ((e.append
      (((pairRow a w₂ A₂ M₂ C₂).map (PlanarPiece.move R)).map (PlanarPiece.move C₁.sum) ++ W)).trans
        (WordMove.of_eq (by simp [U])))
  have hu : IsCapsCups A.sum (pairRow a ws A M C ++ W) :=
    (isCapsCups_pairRow hAM hMC hp).append ((fits_pairRow hAM hMC).2.symm ▸ hW)
  have hnil : ∀ {q : ℕ}, IsCrossingWord q [] := fun p hp => by simp at hp
  have hb := hbot b (Or.inl rfl)
  have hb' := hbot (b + 2) (Or.inr rfl)
  rw [hset] at hb
  obtain ⟨⟨s₁, s₁'⟩, ⟨s₂, s₂'⟩, s₃, s₄⟩ := slotWord_pair_cases (a := a) (b := b) z
  obtain ⟨hc, -⟩ := turnbackPlace_le hab z
  refine ⟨?_, ?_, fun hne => ?_⟩
  · rintro rfl rfl
    rw [← eA] at hU
    rw [s₁, List.map_nil, List.nil_append] at hb
    rw [s₁'] at hb'
    refine isStepWord_circle (u₁ := []) (u₂ := U) (v := [])
      (j := A₁.sum + turnbackPlace a z R (R + 2)) (by simpa using hU) (isCapsCups_nil _)
      (by simpa [wordAfter] using hU) (by simp only [wordAfter]; omega) hnil
      (by simpa using hb) (by simpa using hb')
  · rintro rfl rfl
    rw [← eA] at hU
    rw [s₂] at hb
    rw [s₂', List.map_nil, List.nil_append] at hb'
    refine isStepWord_saddle_below (v := []) (j := A₁.sum + turnbackPlace a z b (b + 2)) hU
      (hu.of_move (by simpa using hb.symm) ?_) (by omega) hnil (by simpa using hb)
      (by simpa using hb')
    simp [hU.1, PlanarPiece.crossings]
  · have e : pairRow a ws A M C = pairRow a ws A (M.set i (b + 2)) C := by
      conv_lhs => rw [← hset]
      rw [hP b (Or.inl rfl), hP (b + 2) (Or.inr rfl)]
      rcases hL with rfl | rfl <;> rcases hR with rfl | rfl
      exacts [absurd rfl hne, by rw [s₄], by rw [s₃], absurd rfl hne]
    rw [← e]
    exact ⟨.refl _ _, isStepWord_refl (v := []) hu hnil (by simpa using WordMove.refl _ _)
      (by simpa using WordMove.refl _ _)⟩

/-! ### A changed cup or cap -/

variable {c q : ℕ} {X : List PlanarPiece}

/-- **A changed cabled cup** on top of a planar word. -/
theorem isChange_cupPiece [Nontrivial k] (hx : x'.2 = !x.2) (hab : a ≤ b)
    (hL : L = b ∨ L = b + 2) (hR : R = b ∨ R = b + 2) (hX : IsCapsCups n X) (hf : Fits n X)
    (hn : wordAfter n X = c + q) :
    IsChange k n b L R (X ++ (cupPiece a x x' b L R).map (PlanarPiece.move c))
      (X ++ (cupPiece a x x' (b + 2) L R).map (PlanarPiece.move c)) := by
  have ht : ∀ {M : ℕ}, M = b ∨ M = b + 2 → IsTurnback a b M :=
    isTurnback_of_two hab (Or.inl rfl)
  have hW : MovesToCups (wordAfter n X) ((cupPiece a x x' b L R).map (PlanarPiece.move c)) := by
    have h := (movesToCups_cupPiece (x := x) (x' := x') (ht hL) (ht hR) (by omega)).move c q
    rwa [Nat.add_zero, ← hn] at h
  have hu := hX.append hW
  obtain ⟨c₁, c₁', c₂, c₂', c₃, c₄⟩ := cupPiece_cases (x := x) hx hab
  have lift : ∀ {w w' : List PlanarPiece}, WordMove 0 w w' →
      WordMove n (X ++ w.map (PlanarPiece.move c)) (X ++ w'.map (PlanarPiece.move c)) :=
    fun h => WordMove.append_left hf (hn ▸ by simpa using (h.move c).pad q)
  have hnest : ∀ μ : ℕ, IsCapsCups n (X ++ (nestedCups μ).map (PlanarPiece.move c)) ∧
      wordAfter n (X ++ (nestedCups μ).map (PlanarPiece.move c)) = c + 2 * μ + q := fun μ => by
    obtain ⟨g, g'⟩ := fits_nestedCups μ
    have h := (movesToCups_of_forall (forall_cup_nestedCups μ) g).move c q
    rw [Nat.add_zero, ← hn] at h
    refine ⟨hX.append h, ?_⟩
    rw [wordAfter_append, hn, show c + q = c + 0 + q by omega, (g.move c).wordAfter_pad,
      g.wordAfter_move, g']
  have hnil : ∀ {q : ℕ}, IsCrossingWord q [] := fun p hp => by simp at hp
  obtain ⟨hc, -⟩ := turnbackPlace_le hab x
  refine ⟨?_, ?_, fun hne => ?_⟩
  · rintro rfl rfl
    refine isStepWord_circle (u₁ := X ++ (nestedCups R).map (PlanarPiece.move c)) (u₂ := [])
      (v := []) (j := c + turnbackPlace a x R (R + 2)) (by simpa using (hnest R).1) (hnest R).1
      (isCapsCups_nil _) (by rw [(hnest R).2]; omega) hnil (by simpa using lift c₁)
      (by simpa using lift c₁')
  · rintro rfl rfl
    refine isStepWord_saddle_above (u := X ++ (nestedCups (b + 2)).map (PlanarPiece.move c))
      (v := []) (j := c + (2 * b + 2 - turnbackPlace a x b (b + 2))) (hnest _).1
      (hu.of_move (by simpa using (lift c₂).symm) ?_) (by rw [(hnest _).2]; omega) hnil
      (by simpa using lift c₂) (by simpa using lift c₂')
    simpa [PlanarPiece.crossings] using (hnest (b + 2)).1.1
  · have e : WordMove 0 (cupPiece a x x' b L R) (cupPiece a x x' (b + 2) L R) := by
      rcases hL with rfl | rfl <;> rcases hR with rfl | rfl
      exacts [absurd rfl hne, c₄, c₃, absurd rfl hne]
    exact ⟨lift e, isStepWord_refl (v := []) hu hnil (by simpa using WordMove.refl _ _)
      (by simpa using (lift e).symm)⟩

/-- **A changed cabled cap** below a planar word. -/
theorem isChange_capPiece [Nontrivial k] (hx : x'.2 = !x.2) (hab : a ≤ b)
    (hL : L = b ∨ L = b + 2) (hR : R = b ∨ R = b + 2) (hX : IsCapsCups (c + q) X)
    (hn : n = c + (L + R) + q) :
    IsChange k n b L R ((capPiece a x x' b L R).map (PlanarPiece.move c) ++ X)
      ((capPiece a x x' (b + 2) L R).map (PlanarPiece.move c) ++ X) := by
  subst hn
  have ht : ∀ {M : ℕ}, M = b ∨ M = b + 2 → IsTurnback a M b :=
    fun h => isTurnback_of_two hab h (Or.inl rfl)
  obtain ⟨f, f'⟩ := fits_capPiece (ht hL) (ht hR) x x'
  have hu : IsCapsCups (c + (L + R) + q)
      ((capPiece a x x' b L R).map (PlanarPiece.move c) ++ X) := by
    refine IsCapsCups.prepend ((movesToCaps_capPiece (x := x) (x' := x') (ht hL) (ht hR)
      (by omega)).move c q) ?_
    rwa [(f.move c).wordAfter_pad, f.wordAfter_move, f', Nat.add_zero]
  obtain ⟨c₁, c₁', c₂, c₂', c₃, c₄⟩ := capPiece_cases (x := x) hx hab
  have lift : ∀ {m : ℕ} {w w' : List PlanarPiece}, WordMove m w w' →
      WordMove (c + m + q) (w.map (PlanarPiece.move c) ++ X)
        (w'.map (PlanarPiece.move c) ++ X) :=
    fun h => ((h.move c).pad q).append X
  have hnest : ∀ μ : ℕ, IsCapsCups (c + 2 * μ + q)
      ((nestedCaps μ).map (PlanarPiece.move c) ++ X) := fun μ => by
    obtain ⟨g, g'⟩ := fits_nestedCaps μ
    refine IsCapsCups.prepend ((movesToCaps_of_forall (forall_cap_nestedCaps μ) g).move c q) ?_
    rwa [(g.move c).wordAfter_pad, g.wordAfter_move, g', Nat.add_zero]
  have hnil : ∀ {q : ℕ}, IsCrossingWord q [] := fun p hp => by simp at hp
  obtain ⟨hc, -⟩ := turnbackPlace_le hab x
  refine ⟨?_, ?_, fun hne => ?_⟩
  · rintro rfl rfl
    refine isStepWord_circle (u₁ := []) (u₂ := (nestedCaps R).map (PlanarPiece.move c) ++ X)
      (v := []) (j := c + (2 * R - turnbackPlace a x R (R + 2))) ?_ (isCapsCups_nil _) ?_ ?_ hnil
      (by simpa using lift c₁) (by simpa using lift c₁')
    · simpa [Nat.two_mul] using hnest R
    · simpa [wordAfter, Nat.two_mul] using hnest R
    · simp only [wordAfter]; omega
  · rintro rfl rfl
    have hn := hnest (b + 2)
    rw [show c + 2 * (b + 2) + q = c + (b + 2 + (b + 2)) + q by omega] at hn
    refine isStepWord_saddle_below (u := (nestedCaps (b + 2)).map (PlanarPiece.move c) ++ X)
      (v := []) (j := c + turnbackPlace a x b (b + 2)) hn
      (hu.of_move (by simpa using (lift c₂).symm) ?_) (by omega) hnil
      (by simpa using lift c₂) (by simpa using lift c₂')
    simp [hn.1, PlanarPiece.crossings]
  · have e : WordMove (L + R) (capPiece a x x' b L R) (capPiece a x x' (b + 2) L R) := by
      rcases hL with rfl | rfl <;> rcases hR with rfl | rfl
      exacts [absurd rfl hne, c₄, c₃, absurd rfl hne]
    exact ⟨lift e, isStepWord_refl (v := []) hu hnil (by simpa using WordMove.refl _ _)
      (by simpa using (lift e).symm)⟩

end FoamCat
