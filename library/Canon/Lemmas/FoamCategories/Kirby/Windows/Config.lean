/-
States of a cable given by words along the components.
-/
import Canon.Lemmas.FoamCategories.Kirby.States.StateTower

/-!
# Configurations

A configuration of a cable gives every segment a multiplicity and every point of a level one
crossingless word along its component, from the multiplicity of the segment that ends there to
that of the segment that begins there.  At a point where the component runs upwards the junction
carries this word, where it runs downwards its half turn.  Configurations are states, and so are
the towers of cables with turnbacks.

## Main definitions

* `FoamCat.pointPiece`: the piece of a junction at one point.
* `FoamCat.levelPieces`, `FoamCat.configPieces`: the junctions of a configuration.
* `FoamCat.IsConfig`: the words fit the multiplicities.
* `FoamCat.turnbackWords`: the words of turnbacks at one place along the components.

## Main results

* `FoamCat.IsConfig.isState`: configurations are states.
* `FoamCat.levelTower_eq_config`: cables with turnbacks are configurations.
* `FoamCat.levelPieces_stack`, `FoamCat.wordMove_splitLevel`: junctions in two parts.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

open PlanarPiece

variable {r : ℕ}

/-- The piece at a point with `A` parallels below and `B` above, of a component with the word `w`
along it, running upwards or downwards. -/
def pointPiece (up : Bool) (A B : ℕ) (w : List PlanarPiece) : ℕ × List PlanarPiece :=
  (A, if up then w else turnWord B w)

/-- The word leads along the component from one multiplicity at the point to the other. -/
def IsPointWord (up : Bool) (A B : ℕ) (w : List PlanarPiece) : Prop :=
  Fits (if up then A else B) w ∧ wordAfter (if up then A else B) w = (if up then B else A) ∧
    wordCrossings w = 0

theorem IsPointWord.piece {up : Bool} {A B : ℕ} {w : List PlanarPiece}
    (h : IsPointWord up A B w) :
    Fits A (pointPiece up A B w).2 ∧ wordAfter A (pointPiece up A B w).2 = B ∧
      wordCrossings (pointPiece up A B w).2 = 0 := by
  obtain ⟨f, f', hc⟩ := h
  cases up
  · simp only [Bool.false_eq_true, if_false] at f f'
    obtain ⟨g, g', gc⟩ := fits_turnWord f
    rw [f'] at g g'
    exact ⟨g, g', gc.trans hc⟩
  · exact ⟨f, f', hc⟩

/-- A word in two parts, the first along the component being the lower one at a point that runs
upwards and the upper one at a point that runs downwards. -/
def splitPointWord (up : Bool) (lo hi : List PlanarPiece) : List PlanarPiece :=
  if up then lo ++ hi else hi ++ lo

theorem IsPointWord.split {up : Bool} {A C B : ℕ} {lo hi : List PlanarPiece}
    (h : IsPointWord up A C lo) (h' : IsPointWord up C B hi) :
    IsPointWord up A B (splitPointWord up lo hi) ∧
      pointPiece up A B (splitPointWord up lo hi) =
        (A, (pointPiece up A C lo).2 ++ (pointPiece up C B hi).2) := by
  obtain ⟨f, f', hc⟩ := h
  obtain ⟨g, g', gc⟩ := h'
  cases up
  · simp only [Bool.false_eq_true, if_false] at f f' g g'
    refine ⟨⟨fits_append.2 ⟨g, by rw [if_neg Bool.false_ne_true, g']; exact f⟩, ?_,
      by simp [splitPointWord, hc, gc]⟩, ?_⟩
    · simp [splitPointWord, wordAfter_append, g', f']
    · simp [pointPiece, splitPointWord, turnWord_append, g']
  · simp only [if_true] at f f' g g'
    exact ⟨⟨fits_append.2 ⟨f, by rw [if_pos rfl, f']; exact g⟩,
      by simp [splitPointWord, wordAfter_append, g', f'], by simp [splitPointWord, hc, gc]⟩,
      by simp [pointPiece, splitPointWord]⟩

/-- The pieces at the points `w` of the level `j` with the multiplicities `A` below and `B`
above. -/
def levelPieces (w : List (TangleStrand r)) (A B : List ℕ) (W : ℕ × ℕ → List PlanarPiece)
    (j : ℕ) : List (ℕ × List PlanarPiece) :=
  (w.zip (A.zip B)).mapIdx fun P z => pointPiece z.1.2 z.2.1 z.2.2 (W (j, P))

/-- The words at the points of a level fit. -/
def IsLevel (w : List (TangleStrand r)) (A B : List ℕ) (W : ℕ × ℕ → List PlanarPiece)
    (j : ℕ) : Prop :=
  A.length = w.length ∧ B.length = w.length ∧
    ∀ (P : ℕ) x a b, w[P]? = some x → A[P]? = some a → B[P]? = some b →
      IsPointWord x.2 a b (W (j, P))

variable {w : List (TangleStrand r)} {A B C : List ℕ} {W Lo Hi : ℕ × ℕ → List PlanarPiece}
  {j : ℕ}

theorem getElem?_levelPieces {P : ℕ} :
    (levelPieces w A B W j)[P]? = (w[P]?).bind fun x => (A[P]?).bind fun a => (B[P]?).map fun b =>
      pointPiece x.2 a b (W (j, P)) := by
  simp only [levelPieces, List.getElem?_mapIdx, List.zip_eq_zipWith,
    List.getElem?_zipWith]
  cases w[P]? <;> cases A[P]? <;> cases B[P]? <;> rfl

theorem IsLevel.getElem (h : IsLevel w A B W j) {P : ℕ} (hP : P < w.length) :
    ∃ x a b, w[P]? = some x ∧ A[P]? = some a ∧ B[P]? = some b ∧
      (levelPieces w A B W j)[P]? = some (pointPiece x.2 a b (W (j, P))) ∧
        IsPointWord x.2 a b (W (j, P)) := by
  have hA : P < A.length := by rw [h.1]; exact hP
  have hB : P < B.length := by rw [h.2.1]; exact hP
  refine ⟨w[P], A[P], B[P], List.getElem?_eq_getElem _, List.getElem?_eq_getElem _,
    List.getElem?_eq_getElem _, ?_, h.2.2 P _ _ _ (List.getElem?_eq_getElem _)
      (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _)⟩
  simp [getElem?_levelPieces, List.getElem?_eq_getElem hP, List.getElem?_eq_getElem hA,
    List.getElem?_eq_getElem hB]

theorem IsLevel.length_levelPieces (h : IsLevel w A B W j) :
    (levelPieces w A B W j).length = w.length := by
  simp [levelPieces, h.1, h.2.1]

/-- **The pieces of a level** fit, are crossingless and lead from `A` to `B`. -/
theorem IsLevel.spec (h : IsLevel w A B W j) :
    IsSide (levelPieces w A B W j) ∧ sideBottoms (levelPieces w A B W j) = A ∧
      sideTops (levelPieces w A B W j) = B ∧
        ∀ p ∈ levelPieces w A B W j, wordCrossings p.2 = 0 := by
  have key : ∀ p ∈ levelPieces w A B W j, ∃ up a b v, p = pointPiece up a b v ∧
      IsPointWord up a b v := fun p hp => by
    obtain ⟨P, hP⟩ := List.mem_iff_getElem?.1 hp
    have hlt := (List.getElem?_eq_some_iff.1 hP).1
    rw [h.length_levelPieces] at hlt
    obtain ⟨x, a, b, -, -, -, e, hw⟩ := h.getElem hlt
    exact ⟨x.2, a, b, _, Option.some_injective _ (hP.symm.trans e), hw⟩
  refine ⟨fun p hp => ?_, List.ext_getElem? fun P => ?_, List.ext_getElem? fun P => ?_,
    fun p hp => ?_⟩
  · obtain ⟨up, a, b, v, rfl, hv⟩ := key p hp
    exact hv.piece.1
  iterate 2
    rcases Nat.lt_or_ge P w.length with hP | hP
    · obtain ⟨x, a, b, -, ha, hb, e, hw⟩ := h.getElem hP
      simp only [sideBottoms, sideTops, List.getElem?_map, e, Option.map_some, ha, hb]
      first
        | rfl
        | exact congrArg some hw.piece.2.1
    · rw [List.getElem?_eq_none (by simp [sideBottoms, sideTops, h.length_levelPieces, hP]),
        List.getElem?_eq_none (by simp [h.1, h.2.1, hP])]
  · obtain ⟨up, a, b, v, rfl, hv⟩ := key p hp
    exact hv.piece.2.2

/-- **A level in two parts** is one level on the other. -/
theorem levelPieces_stack (h : IsLevel w A C Lo j) (h' : IsLevel w C B Hi j) :
    let S := fun Q : ℕ × ℕ => ((w[Q.2]?).elim [] fun x => splitPointWord x.2 (Lo Q) (Hi Q))
    IsLevel w A B S j ∧ levelPieces w A B S j =
      stackPieces (levelPieces w A C Lo j) (levelPieces w C B Hi j) := by
  intro S
  have key : ∀ P < w.length, ∃ x a c b, w[P]? = some x ∧ A[P]? = some a ∧ B[P]? = some b ∧
      S (j, P) = splitPointWord x.2 (Lo (j, P)) (Hi (j, P)) ∧
      (levelPieces w A C Lo j)[P]? = some (pointPiece x.2 a c (Lo (j, P))) ∧
      (levelPieces w C B Hi j)[P]? = some (pointPiece x.2 c b (Hi (j, P))) ∧
      IsPointWord x.2 a c (Lo (j, P)) ∧ IsPointWord x.2 c b (Hi (j, P)) := fun P hP => by
    obtain ⟨x, a, c, hx, ha, hc, e₁, h₁⟩ := h.getElem hP
    obtain ⟨x', c', b, hx', hc', hb, e₂, h₂⟩ := h'.getElem hP
    obtain rfl : x = x' := Option.some_injective _ (hx.symm.trans hx')
    obtain rfl : c = c' := Option.some_injective _ (hc.symm.trans hc')
    exact ⟨x, a, c, b, hx, ha, hb, by simp [S, hx], e₁, e₂, h₁, h₂⟩
  refine ⟨⟨h.1, h'.2.1, fun P x a b hx ha hb => ?_⟩, List.ext_getElem? fun P => ?_⟩
  · obtain ⟨x', a', c, b', hx', ha', hb', e, -, -, h₁, h₂⟩ :=
      key P (List.getElem?_eq_some_iff.1 hx).1
    obtain rfl : x = x' := Option.some_injective _ (hx.symm.trans hx')
    obtain rfl : a = a' := Option.some_injective _ (ha.symm.trans ha')
    obtain rfl : b = b' := Option.some_injective _ (hb.symm.trans hb')
    exact e ▸ (h₁.split h₂).1
  · rcases Nat.lt_or_ge P w.length with hP | hP
    · obtain ⟨x, a, c, b, hx, ha, hb, e, e₁, e₂, h₁, h₂⟩ := key P hP
      simp only [stackPieces, List.getElem?_zipWith, e₁, e₂, getElem?_levelPieces, hx, ha, hb,
        Option.bind_some, Option.map_some, e]
      exact congrArg some (h₁.split h₂).2
    · rw [List.getElem?_eq_none (by simp [levelPieces, hP]),
        List.getElem?_eq_none (by simp [stackPieces, h.length_levelPieces, hP])]

/-- **The words of a level in two parts** move to the word of the level. -/
theorem wordMove_splitLevel (h : IsLevel w A C Lo j) (h' : IsLevel w C B Hi j) :
    WordMove A.sum (sideWord (levelPieces w A B
        (fun Q => (w[Q.2]?).elim [] fun x => splitPointWord x.2 (Lo Q) (Hi Q)) j))
      (sideWord (levelPieces w A C Lo j) ++ sideWord (levelPieces w C B Hi j)) := by
  obtain ⟨s₁, s₁', t₁, -⟩ := h.spec
  obtain ⟨s₂, s₂', -, -⟩ := h'.spec
  rw [(levelPieces_stack h h').2]
  have hm := sideWord_stack s₁ s₂ (s₂'.trans t₁.symm)
  rw [s₁'] at hm
  exact hm.symm

variable (u : List Bool) (ls : List (TangleLayer r)) (base : Option (Fin r) → ℕ)

/-- The junctions of a configuration. -/
def configPieces (ν : ℕ × ℕ → ℕ) (W : ℕ × ℕ → List PlanarPiece) (j : ℕ) :
    List (ℕ × List PlanarPiece) :=
  levelPieces (levelWord u ls j) (belowMultiplicities u ls base ν j)
    (aboveMultiplicities u ls base ν j) W j

/-- **The words of a configuration** fit its multiplicities. -/
def IsConfig (ν : ℕ × ℕ → ℕ) (W : ℕ × ℕ → List PlanarPiece) : Prop :=
  ∀ j ≤ ls.length, IsLevel (levelWord u ls j) (belowMultiplicities u ls base ν j)
    (aboveMultiplicities u ls base ν j) W j

/-- The words of turnbacks at the place `a` along the components. -/
def turnbackWords (ν : ℕ × ℕ → ℕ) (a : ℕ) (Q : ℕ × ℕ) : List PlanarPiece :=
  ((levelWord u ls Q.1)[Q.2]?).elim [] fun x =>
    ((belowMultiplicities u ls base ν Q.1)[Q.2]?).elim [] fun A =>
      ((aboveMultiplicities u ls base ν Q.1)[Q.2]?).elim [] fun B =>
        if x.2 then turnback a A B else turnback a B A

variable {u ls base} {ν : ℕ × ℕ → ℕ} {q : ℕ → ℤ}

/-- **Configurations are states.** -/
theorem IsConfig.isState (h : IsConfig u ls base ν W) :
    IsState u ls base ν (configPieces u ls base ν W) where
  bottoms_eq j hj := (h j hj).spec.2.1
  tops_eq j hj := (h j hj).spec.2.2.1
  fits j hj := (h j hj).spec.1
  planar j hj := (h j hj).spec.2.2.2

/-- A junction sees the words at its points and the multiplicities beside it. -/
theorem configPieces_congr {ν' : ℕ × ℕ → ℕ} {W' : ℕ × ℕ → List PlanarPiece}
    (hW : ∀ P, W (j, P) = W' (j, P)) (hν : ∀ i s, i = j ∨ i + 1 = j → ν (i, s) = ν' (i, s)) :
    configPieces u ls base ν W j = configPieces u ls base ν' W' j := by
  have h₁ : belowMultiplicities u ls base ν j = belowMultiplicities u ls base ν' j := by
    cases j with
    | zero => rfl
    | succ i =>
      simp only [belowMultiplicities]
      cases ls[i]? with
      | none => rfl
      | some l => exact List.map_congr_left fun s _ => hν i s (Or.inr rfl)
  have h₂ : aboveMultiplicities u ls base ν j = aboveMultiplicities u ls base ν' j := by
    simp only [aboveMultiplicities]
    cases ls[j]? with
    | none => rfl
    | some l => exact List.map_congr_left fun s _ => hν j s (Or.inl rfl)
  simp only [configPieces, levelPieces, h₁, h₂, hW]

/-- A turnback at a point is the turnback along its component. -/
theorem pointPiece_turnback {a A' B' : ℕ} {x : TangleStrand r} (h : IsTurnback a A' B') :
    pointPiece x.2 A' B' (if x.2 then turnback a A' B' else turnback a B' A') =
        (A', slotWord a x A' B') ∧
      IsPointWord x.2 A' B' (if x.2 then turnback a A' B' else turnback a B' A') := by
  have h' : IsTurnback a B' A' := by
    rcases h with e | ⟨e, ha⟩ | ⟨e, ha⟩
    exacts [Or.inl e.symm, Or.inr (Or.inr ⟨e, ha⟩), Or.inr (Or.inl ⟨e, ha⟩)]
  have hc : ∀ A B : ℕ, wordCrossings (turnback a A B) = 0 := fun A B => by
    simp only [turnback]
    split_ifs <;> rfl
  obtain ⟨c, up⟩ := x
  cases up
  · refine ⟨?_, h'.fits.1, h'.fits.2, hc _ _⟩
    simp only [pointPiece, Bool.false_eq_true, if_false]
    congr 1
    rw [← h'.slotWord_up (x := ((c, true) : TangleStrand r)) rfl]
    exact turnWord_slotWord (x := ((c, true) : TangleStrand r)) (x' := (c, false)) rfl h'
  · exact ⟨by simp [pointPiece, h.slotWord_up], h.fits.1, h.fits.2, hc _ _⟩

/-- **Cables with turnbacks are configurations.** -/
theorem levelTower_eq_config {a : ℕ}
    (h : ∀ j ≤ ls.length, IsTurnRow a (levelWord u ls j) (belowMultiplicities u ls base ν j)
      (aboveMultiplicities u ls base ν j)) :
    levelTower u ls base ν a q =
        stateTower ls base ν (configPieces u ls base ν (turnbackWords u ls base ν a)) q ∧
      IsConfig u ls base ν (turnbackWords u ls base ν a) := by
  have key : ∀ {w : List (TangleStrand r)} {A B : List ℕ}, IsTurnRow a w A B →
      A.length = w.length ∧ B.length = w.length ∧ ∀ (P : ℕ) x p q, w[P]? = some x →
        A[P]? = some p → B[P]? = some q → IsTurnback a p q := by
    intro w
    induction w with
    | nil =>
      intro A B h
      cases A <;> cases B <;> simp [IsTurnRow] at h
      exact ⟨rfl, rfl, fun P x p q hx => by simp at hx⟩
    | cons y w ih =>
      intro A B h
      rcases A with _ | ⟨p₀, A⟩ <;> rcases B with _ | ⟨q₀, B⟩ <;> simp only [IsTurnRow] at h
      obtain ⟨i₁, i₂, i₃⟩ := ih h.2
      refine ⟨by simp [i₁], by simp [i₂], fun P x p q hx hp hq => ?_⟩
      cases P with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hp hq
        exact hp ▸ hq ▸ h.1
      | succ P =>
        simp only [List.getElem?_cons_succ] at hx hp hq
        exact i₃ P x p q hx hp hq
  have hcfg : IsConfig u ls base ν (turnbackWords u ls base ν a) := fun j hj => by
    obtain ⟨e₁, e₂, e₃⟩ := key (h j hj)
    refine ⟨e₁, e₂, fun P x p q hx hp hq => ?_⟩
    have := (pointPiece_turnback (x := x) (e₃ P x p q hx hp hq)).2
    simpa [turnbackWords, hx, hp, hq] using this
  refine ⟨?_, hcfg⟩
  rw [(levelTower_eq_stateTower (q := q) h).1]
  refine List.flatMap_congr fun j hj => ?_
  have hj' : j ≤ ls.length := Nat.lt_succ_iff.1 (List.mem_range.1 hj)
  obtain ⟨e₁, e₂, e₃⟩ := key (h j hj')
  simp only [stateLevel, stateStage]
  congr 3
  refine congrArg sideWord (List.ext_getElem? fun P => ?_)
  simp only [configPieces, getElem?_levelPieces, rowPieces, List.getElem?_map,
    List.zip_eq_zipWith, List.getElem?_zipWith]
  rcases hx : (levelWord u ls j)[P]? with _ | x <;>
    rcases hp : (belowMultiplicities u ls base ν j)[P]? with _ | p <;>
    rcases hq : (aboveMultiplicities u ls base ν j)[P]? with _ | q' <;>
    simp [turnbackWords, hx, hp, hq]
  exact ((pointPiece_turnback (x := x) (e₃ P x p q' hx hp hq)).1).symm

end FoamCat

end
