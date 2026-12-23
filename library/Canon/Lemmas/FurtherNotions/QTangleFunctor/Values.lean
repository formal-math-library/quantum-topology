/-
The values of the Kontsevich integral on the elementary q-tangles.
-/
import Canon.Lemmas.Kontsevich.Bracketed.FallingPictures
import Canon.Lemmas.FurtherNotions.QTangleFunctor.Basic

/-!
# The Kontsevich integral of the elementary q-tangles

## Main results

* `FurtherNotions.hasElementaryValues_qTangleIntegral`: the Kontsevich integral has the printed values
  on crossings, maxima, minima and vertical strands with moved brackets.
-/

open FiniteTypeFoundations FiniteTypeFoundations.QTangleDecomposition Jacobi Supplements
open StrandChord TangleB
open Kontsevich (Level)

noncomputable section

namespace FurtherNotions

variable {K : Type*} [Field K] {X : Type} {a c : ℕ}

/-- An elementary q-tangle has a diagram with one level, for every naming of its components. -/
theorem exists_isDiagram_level {l : Level} {T : FramedTangleB a c}
    {W : List (Autonomous.WordCat.Slab RibbonCat.sig)} (hT : T.IsBlackboard)
    (hW : T.toTangleB.IsMorseWord W) (hl : (levelSlab l).toList = W)
    (ht : (Level.signList l.top).map not = T.toTangleB.topWord) (e : X ≃ Fin a ⊕ Fin c)
    {L : FramedParenthesizedTangleB a c} (hL : L.toFramedTangleB = T)
    (htop : Level.unsigned L.topParen = l.shape.above)
    (hbot : Level.unsigned L.botParen = l.shape.below) :
    ∃ D : QTangleDecomposition X, IsDiagram D e L ∧ D.levels = [l] ∧ D.top = l.top := by
  obtain ⟨z, hC⟩ := DrawnTangle.exists_isCut_of_levels (ls := [l]) (t := l.top) (b := l.bottom) rfl
    (by simpa [hl] using hW) ht
  obtain ⟨D, hD, ht', hb, hdr⟩ := hC.exists_draws e
  exact ⟨D, ⟨hL ▸ BracketedIntegral.presents_of_isBlackboard hT hdr,
    (ht' ▸ l.unsigned_top).trans htop.symm, (hb ▸ l.unsigned_bottom).trans hbot.symm⟩, hD, ht'⟩

/-- The component of a diagram at an end point on the top line. -/
theorem mem_walk_of_isTopEnd {D : QTangleDecomposition X} {e : X ≃ Fin a ⊕ Fin c}
    {L : FramedParenthesizedTangleB a c} (hD : IsDiagram D e L) {x : X} {i : Fin a}
    (hx : e x = .inl i) {b : Bool} (hb : L.toTangleB.IsTopEnd (i, b)) :
    (0, endRank L.toTangleB (i, b)) ∈ D.walk x ∧ D.isUp (0, endRank L.toTangleB (i, b)) = b := by
  have hc : D.closed x = false := (congrFun hD.closed x).trans (congrArg Sum.isRight hx)
  cases b
  · obtain ⟨h1, h2⟩ := hD.presents.entryPlace_eq hx
    have h : D.entryPlace x = (true, endRank L.toTangleB (i, false)) := Prod.ext (h1.2 hb) h2
    have h3 := D.head_eq_of_entryPlace hc
    rw [h] at h3
    exact ⟨h3 ▸ D.walk_head_mem x, h3 ▸ Bool.not_eq_true' _ ▸ congrArg Prod.fst h⟩
  · obtain ⟨h1, h2⟩ := hD.presents.exitPlace_eq hx
    have h : D.exitPlace x = (true, endRank L.toTangleB (i, true)) := Prod.ext (h1.2 hb) h2
    have h3 := D.last_eq_of_exitPlace hc
    rw [h] at h3
    exact ⟨h3 ▸ D.walk_last_mem x, h3 ▸ congrArg Prod.fst h⟩

variable [Algebra ℚ K] [DecidableEq X]

/-- The value of a diagram with one level, when all its components pass the points above the
level. -/
theorem compositeValue_level {D : QTangleDecomposition X} {l : Level} (hD : D.levels = [l])
    {f : Fin l.shape.width → X} (hf : Function.Injective f) {r : Fin l.shape.width → Bool}
    (h : ∀ k : Fin l.shape.width, (0, (k : ℕ)) ∈ D.walk (f k) ∧ D.isUp (0, (k : ℕ)) = !r k)
    (Φ : CompletedChordAlgebra K (Fin 3)) :
    D.compositeValue Φ = CompletedChordAlgebra.glue K (fun k => (f k, 0)) r (l.shape.value Φ) := by
  obtain ⟨levels, top, bottom, joins, closed, walk, h1, h2, h3, h4, h5, h6⟩ := D
  obtain rfl : levels = [l] := hD
  set D : QTangleDecomposition X :=
    ⟨[l], top, bottom, joins, closed, walk, h1, h2, h3, h4, h5, h6⟩
  have hj (k : Fin l.shape.width) : (0, (k : ℕ)) ∈ QTangle.points D.top D.levels :=
    (D.walk_nodup _).2 _ (h k).1
  have hc (k) : D.componentOf ⟨_, hj k⟩ = f k := (D.componentOf_eq_iff _ _).2 (h k).1
  refine Eq.trans
    (BracketedIntegral.compositeValue_of_length_eq_one (D := D) rfl ⟨0, Nat.one_pos⟩ hj Φ) ?_
  refine CompletedChordAlgebra.glue_congr_of_supportedOn (S := Set.univ)
    (fun i j h => hf (Prod.mk.inj h).1) (fun i j h => ?_) (fun i _ => hc i)
    (fun i _ j _ _ h => absurd h (lt_irrefl 0)) (fun i _ => ?_) fun d =>
    ChordAlgebra.mem_supportedOn_univ _
  · exact Fin.ext (Prod.mk.inj (Subtype.mk.inj (D.piece_injective h))).2
  · exact (congrArg not (h i).2).trans (Bool.not_not _)

/-! ### Words with at most two letters -/

/-- The brackets of a q-tangle at the top have the letters of its word. -/
theorem length_unsigned_topParen {L : FramedParenthesizedTangleB a c} {T : FramedTangleB a c}
    (hL : L.toFramedTangleB = T) {w : List Bool} (hw : T.toTangleB.topWord = w) :
    (Level.unsigned L.topParen).length = w.length := by
  rw [← length_signList, Level.signList, L.toList_topParen, hL, hw]

/-- The brackets of a q-tangle at the bottom have the letters of its word. -/
theorem length_unsigned_botParen {L : FramedParenthesizedTangleB a c} {T : FramedTangleB a c}
    (hL : L.toFramedTangleB = T) {w : List Bool} (hw : T.toTangleB.botWord = w) :
    (Level.unsigned L.botParen).length = w.length := by
  rw [← length_signList, Level.signList, L.toList_botParen, hL, hw]

/-- A bracketing of two letters is the innermost pair. -/
theorem bracketing_eq_pair {u : NonAssocWord Unit} (h : u.length = 2) : u = Level.Shape.pair := by
  rcases u with _ | t
  · exact absurd h (by decide)
  · have key (t : FreeMagma Unit) : 0 < t.length ∧ (t.length = 1 → t = .of ()) := by
      induction t with
      | ih1 => exact ⟨Nat.one_pos, fun _ => rfl⟩
      | ih2 a b ha hb =>
        have h : (a * b).length = a.length + b.length := rfl
        exact ⟨by omega, fun _ => by omega⟩
    induction t with
    | ih1 => exact absurd (show 1 = 2 from h) (by decide)
    | ih2 a b =>
      have h : a.length + b.length = 2 := h
      rw [(key a).2 (by have := (key a).1; have := (key b).1; omega),
        (key b).2 (by have := (key a).1; have := (key b).1; omega)]
      rfl

/-- A bracketing without letters is empty. -/
theorem bracketing_eq_one {u : NonAssocWord Unit} (h : u.length = 0) : u = 1 := by
  rcases u with _ | t
  · rfl
  · exact absurd h (FreeMagma.length_pos t).ne'

/-! ### Crossings -/

/-- The number of ends on the left of an end on the top line, when every arc has one end there. -/
theorem endRank_eq_ncard_of_top {T : TangleB a c} {β : Fin a → Bool}
    (hβ : ∀ i b, T.IsTopEnd (i, b) ↔ b = β i) (i : Fin a) :
    endRank T (i, β i) =
      {j | (T.endPoint (j, β j)).1 < (T.endPoint (i, β i)).1}.ncard := by
  have hf : Function.Injective fun j : Fin a => (j, β j) := fun _ _ h => (Prod.mk.inj h).1
  rw [← Set.ncard_image_of_injective _ hf, endRank]
  congr 1
  ext ⟨j, b⟩
  simp only [hβ, Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq, iff_true]
  constructor
  · rintro ⟨rfl, h⟩
    exact ⟨j, h, rfl, rfl⟩
  · rintro ⟨j, h, rfl, rfl⟩
    exact ⟨rfl, h⟩

/-- The ends of a crossing on the top line, from the left to the right. -/
theorem endRank_crossing (pos up₀ up₁ : Bool) (i : Fin 2) :
    endRank (crossing pos up₀ up₁) (i, if i = 0 then up₀ else up₁) = (i.rev : Fin 2) := by
  rw [endRank_eq_ncard_of_top (β := fun i => if i = 0 then up₀ else up₁)
    (crossing_isTopEnd pos up₀ up₁)]
  have hx (j : Fin 2) : ((crossing pos up₀ up₁).endPoint (j, if j = 0 then up₀ else up₁)).1 =
      if j = 0 then 3 / 2 else 1 / 2 := by
    fin_cases j
    · simpa using congrArg Prod.fst (crossing_endPoint_zero pos up₀ up₁ up₀)
    · simpa using congrArg Prod.fst (crossing_endPoint_one pos up₀ up₁ up₁)
  simp only [hx]
  fin_cases i
  · have h : {j : Fin 2 | (if j = 0 then 3 / 2 else 1 / 2 : ℝ) < 3 / 2} = {1} := by
      ext j
      fin_cases j <;> norm_num
    simpa using (congrArg Set.ncard h).trans (Set.ncard_singleton _)
  · have h : {j : Fin 2 | (if j = 0 then 3 / 2 else 1 / 2 : ℝ) < 1 / 2} = ∅ := by
      ext j
      fin_cases j <;> norm_num
    exact (congrArg Set.ncard h).trans (Set.ncard_empty _)

omit [DecidableEq X] in
/-- A diagram whose only level is not a minimum has no minima. -/
theorem numMinima_eq_zero {D : QTangleDecomposition X} {l : Level} (hD : D.levels = [l])
    (hl : ∀ (t : FreeMagma Unit) (i : ℕ) {hi}, l.shape ≠ .cup t i (hi := hi)) (x : X) :
    D.numMinima x = 0 := by
  obtain ⟨levels, top, bottom, joins, closed, walk, h1, h2, h3, h4, h5, h6⟩ := D
  obtain rfl : levels = [l] := hD
  refine List.countP_eq_zero.2 fun j _ => ?_
  obtain rfl : j = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 j.2)
  change ¬ (match l.shape with
    | .cup _ i => decide ((0, i) ∈ walk x)
    | _ => false) = true
  cases h : l.shape with
  | cup t i => exact absurd h (hl t i)
  | _ => exact Bool.false_ne_true

omit [DecidableEq X] in
/-- A minimum on one component. -/
theorem numMinima_eq_one {D : QTangleDecomposition X} {l : Level} (hD : D.levels = [l])
    (ht : D.top = l.top) (hl : l.shape = .cup (.of ()) 0 (hi := Nat.one_pos)) {x : X}
    (hX : ∀ y, y = x) : D.numMinima x = 1 := by
  obtain ⟨levels, top, bottom, joins, closed, walk, h1, h2, h3, h4, h5, h6⟩ := D
  obtain rfl : levels = [l] := hD
  obtain rfl : top = l.top := ht
  have hlen : (Level.signList l.top).length = 2 := by
    rw [length_signList, l.unsigned_top, hl]
    rfl
  obtain ⟨y, hy, -⟩ := h2 (0, 0) (mem_points_iff.2 ⟨Nat.zero_le _, by
    show 0 < (Level.signList l.top).length
    omega⟩)
  have hx : (0, 0) ∈ walk x := hX y ▸ hy
  have key : ∀ s : Level.Shape, s = .cup (.of ()) 0 (hi := Nat.one_pos) → (match s with
      | .cup _ i => decide ((0, i) ∈ walk x)
      | _ => false) = true := by
    rintro _ rfl
    exact decide_eq_true hx
  exact List.countP_eq_length.2 fun j _ => by
    obtain rfl : j = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 j.2)
    exact key _ hl

/-- A maximum and a minimum have no chord. -/
theorem compositeValue_eq_one {D : QTangleDecomposition X} {l : Level} (hD : D.levels = [l])
    {Φ : CompletedChordAlgebra K (Fin 3)} (h : l.shape.value Φ = 1) : D.compositeValue Φ = 1 := by
  rw [QTangleDecomposition.compositeValue, List.prod_eq_one fun y hy => ?_,
    CompletedChordAlgebra.glue_one D.piece_injective]
  obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hy
  have hall : ∀ l' ∈ D.levels, l' = l := by simp [hD]
  have key (l' : Level) (hl : l' = l) (f : D.Strand → Option (Fin l'.shape.width)) :
      CompletedChordAlgebra.pull K f (l'.shape.value Φ) = 1 := by
    subst hl
    rw [h, map_one]
  exact key _ (hall _ (List.getElem_mem j.2)) _

variable [Fintype X] {φ : GradedCompletion (FreeAlgebra.gradedPart K (Fin 2))}
  (hφ : Associator.IsDrinfeldAssociator (1 : K) φ)

/-- **Crossings.** -/
theorem qTangleIntegral_crossing (e : X ≃ Fin 2 ⊕ Fin 0)
    {L : FramedParenthesizedTangleB 2 0} {pos up₀ up₁ : Bool}
    (hL : L.toFramedTangleB = .crossing pos up₀ up₁) :
    qTangleIntegral hφ e L = completedChordsToJacobi K _ (CompletedChordAlgebra.glue K
      (fun i => (e.symm (.inl i), 0)) ![!up₀, !up₁]
      (if pos then CompletedChordAlgebra.rMatrix K 0 1
        else (CompletedChordAlgebra.rMatrix K 0 1)⁻¹).val) := by
  let l : Level := ⟨.crossing pos (.of ()) 0 (hi := Nat.one_pos), .of up₁ * .of up₀,
    .of up₀ * .of up₁, rfl, rfl, by cases pos <;> cases up₀ <;> cases up₁ <;> rfl⟩
  have hW : (FramedTangleB.crossing pos up₀ up₁).toTangleB.IsMorseWord
      [⟨[], .box (pos, !up₀, !up₁), []⟩] := by
    have := isMorseWord_crossing pos (!up₀) (!up₁)
    rwa [Bool.not_not, Bool.not_not] at this
  obtain ⟨D, hD, hl, ht⟩ := exists_isDiagram_level (l := l)
    (⟨fun _ _ _ => rfl, fun j => j.elim0⟩ : (FramedTangleB.crossing pos up₀ up₁).IsBlackboard) hW
    rfl (crossing_topWord pos up₀ up₁).symm e hL
    (bracketing_eq_pair (length_unsigned_topParen hL (crossing_topWord pos up₀ up₁)))
    (bracketing_eq_pair (length_unsigned_botParen hL (crossing_botWord pos up₀ up₁)))
  have h (k : Fin 2) : (0, (k : ℕ)) ∈ D.walk (e.symm (.inl k.rev)) ∧
      D.isUp (0, (k : ℕ)) = !(![!up₁, !up₀] k) := by
    have hb : L.toTangleB.IsTopEnd (k.rev, if k.rev = 0 then up₀ else up₁) := by
      rw [hL]
      exact (crossing_isTopEnd pos up₀ up₁ _ _).2 rfl
    have h := mem_walk_of_isTopEnd hD (e.apply_symm_apply _) hb
    rw [hL] at h
    have hr := endRank_crossing pos up₀ up₁ k.rev
    rw [Fin.rev_rev] at hr
    change (0, endRank (crossing pos up₀ up₁) _) ∈ _ ∧
      D.isUp (0, endRank (crossing pos up₀ up₁) _) = _ at h
    rw [hr] at h
    exact ⟨h.1, h.2.trans (by fin_cases k <;> simp)⟩
  have hx : CompletedChordAlgebra.pull K (fun i : Fin 2 => some i.rev)
      (if pos then CompletedChordAlgebra.rMatrix K 0 1
        else (CompletedChordAlgebra.rMatrix K 0 1)⁻¹).val =
      (if pos then CompletedChordAlgebra.rMatrix K 0 1
        else (CompletedChordAlgebra.rMatrix K 0 1)⁻¹).val := by
    have h0 : CompletedChordAlgebra.pull K (fun i : Fin 2 => some i.rev)
        (CompletedChordAlgebra.halfChord K 0 1) = CompletedChordAlgebra.halfChord K 0 1 := by
      rw [CompletedChordAlgebra.pull_halfChord,
        show Finset.univ.filter (fun i : Fin 2 => some i.rev = some 0) = {1} from rfl,
        show Finset.univ.filter (fun i : Fin 2 => some i.rev = some 1) = {0} from rfl,
        Finset.sum_singleton, Finset.sum_singleton, CompletedChordAlgebra.halfChord_comm]
    cases pos
    · exact (CompletedChordAlgebra.pull_exp _ _).trans
        (congrArg GradedCompletion.exp ((map_neg _ _).trans (congrArg _ h0)))
    · exact (CompletedChordAlgebra.pull_exp _ _).trans (congrArg GradedCompletion.exp h0)
  rw [qTangleIntegral_eq hφ hD.presents hD.top hD.bottom,
    BracketedIntegral.withNu_of_numMinima_eq_zero D _ (numMinima_eq_zero hl fun t i _ h => by
      cases h),
    compositeValue_level hl (f := fun k : Fin 2 => e.symm (.inl k.rev))
      (fun i j h => Fin.rev_injective (Sum.inl_injective (e.symm.injective h)))
      (r := ![!up₁, !up₀]) h, ← hx, CompletedChordAlgebra.glue_pull_of_injective (e := Fin.rev)
        (fun k i => ?_) fun i j h => Sum.inl_injective (e.symm.injective (Prod.mk.inj h).1)]
  · have hv : l.shape.value (associatorOfSeries K φ) =
        (if pos then CompletedChordAlgebra.rMatrix K (0 : Fin 2) 1
          else (CompletedChordAlgebra.rMatrix K 0 1)⁻¹).val := by
      unfold Level.Shape.value
      exact dif_pos Nat.one_lt_two
    have hr : ![!up₁, !up₀] = fun i : Fin 2 => ![!up₀, !up₁] i.rev :=
      funext fun i => by fin_cases i <;> rfl
    exact congrArg (completedChordsToJacobi K _) (congrArg₂ (fun r x => CompletedChordAlgebra.glue K
      (fun k : Fin 2 => (e.symm (.inl k.rev), 0)) r x) hr hv)
  · rw [Option.some_inj, Fin.rev_eq_iff, eq_comm]

/-- **Maxima.** -/
theorem qTangleIntegral_cap (e : X ≃ Fin 1 ⊕ Fin 0) {L : FramedParenthesizedTangleB 1 0}
    {rightward : Bool} (hL : L.toFramedTangleB = .cap rightward) :
    qTangleIntegral hφ e L = completedChordsToJacobi K _ 1 := by
  let l : Level := ⟨.cap (.of ()) 0 (hi := Nat.one_pos), 1, .of rightward * .of !rightward, rfl,
    rfl, by cases rightward <;> rfl⟩
  obtain ⟨D, hD, hl, ht⟩ := exists_isDiagram_level (l := l)
    (⟨fun _ _ _ => rfl, fun j => j.elim0⟩ : (FramedTangleB.cap rightward).IsBlackboard)
    (isMorseWord_cap rightward) (by cases rightward <;> rfl) (cap_topWord rightward).symm e hL
    (bracketing_eq_one (length_unsigned_topParen hL (cap_topWord rightward)))
    (bracketing_eq_pair (length_unsigned_botParen hL (cap_botWord rightward)))
  rw [qTangleIntegral_eq hφ hD.presents hD.top hD.bottom,
    BracketedIntegral.withNu_of_numMinima_eq_zero D _ (numMinima_eq_zero hl fun t i _ h => by
      cases h), compositeValue_eq_one hl rfl]

/-- **Minima.** -/
theorem qTangleIntegral_cup (e : X ≃ Fin 1 ⊕ Fin 0) {L : FramedParenthesizedTangleB 1 0}
    {rightward : Bool} (hL : L.toFramedTangleB = .cup rightward) :
    qTangleIntegral hφ e L = completedChordsToJacobi K _
      (onComponent (e.symm (.inl 0)) (nu (associatorOfSeries K φ))) := by
  let l : Level := ⟨.cup (.of ()) 0 (hi := Nat.one_pos), .of (!rightward) * .of rightward, 1, rfl,
    rfl, by cases rightward <;> rfl⟩
  obtain ⟨D, hD, hl, ht⟩ := exists_isDiagram_level (l := l)
    (⟨fun _ _ _ => rfl, fun j => j.elim0⟩ : (FramedTangleB.cup rightward).IsBlackboard)
    (isMorseWord_cup rightward) (by cases rightward <;> rfl)
    ((by cases rightward <;> rfl : _ = [rightward, !rightward]).trans (cup_topWord rightward).symm)
    e hL
    (bracketing_eq_pair (length_unsigned_topParen hL (cup_topWord rightward)))
    (bracketing_eq_one (length_unsigned_botParen hL (cup_botWord rightward)))
  have hs (x : X) : x = e.symm (.inl 0) := by
    rw [Equiv.eq_symm_apply]
    rcases e x with i | i
    exacts [congrArg _ (Subsingleton.elim i 0), i.elim0]
  have hn : D.numMinima (e.symm (.inl 0)) = 1 := numMinima_eq_one hl ht rfl hs
  have hX : (Finset.univ : Finset X).toList = [e.symm (.inl 0)] := by
    rw [show (Finset.univ : Finset X) = {e.symm (.inl 0)} from Finset.ext fun x => by
      simpa using hs x, Finset.toList_singleton]
  rw [qTangleIntegral_eq hφ hD.presents hD.top hD.bottom, withNu, hX, List.map_singleton,
    List.prod_singleton, compositeValue_eq_one hl rfl, mul_one, hn, pow_one]

/-! ### Moved brackets -/

/-- The ends of vertical strands on the top line, from the left to the right. -/
theorem endRank_strands (w : List Bool) (i : Fin w.length) :
    endRank (strands w) (i, !w.get i) = i := by
  rw [endRank_eq_ncard_of_top (β := fun i => !w.get i) (strands_isTopEnd w)]
  simp only [strands_endPoint, add_lt_add_iff_left, Nat.cast_lt, Fin.val_fin_lt]
  rw [show {j | j < i} = (↑(Finset.Iio i) : Set (Fin w.length)) from (Finset.coe_Iio i).symm,
    Set.ncard_coe_finset, Fin.card_Iio]

/-- **Moved brackets.** -/
theorem qTangleIntegral_move {w : List Bool} (e : X ≃ Fin w.length ⊕ Fin 0)
    {L : FramedParenthesizedTangleB w.length 0} (hL : L.toFramedTangleB = .strands w)
    {A B C : FreeMagma Unit} (reverse : Bool)
    (ht : Level.unsigned (if reverse then L.botParen else L.topParen) =
      Level.Shape.rightWord A B C)
    (hb : Level.unsigned (if reverse then L.topParen else L.botParen) =
      Level.Shape.leftWord A B C) :
    qTangleIntegral hφ e L = completedChordsToJacobi K _ (CompletedChordAlgebra.glue K
      (fun i => (e.symm (.inl i), 0)) w.get
      (CompletedChordAlgebra.pull K (fun i : Fin w.length => some
        (if (i : ℕ) < A.length then 0 else if (i : ℕ) < A.length + B.length then 1 else 2))
        (if reverse then Ring.inverse (associatorOfSeries K φ) else associatorOfSeries K φ))) := by
  have hT : Level.signList L.topParen = w := by
    rw [Level.signList, L.toList_topParen, hL]
    exact strands_topWord w
  have hB : Level.signList L.botParen = w := by
    rw [Level.signList, L.toList_botParen, hL]
    exact strands_botWord w
  have hw : w.length = A.length + (B.length + C.length) := by
    refine Eq.trans ?_ (congrArg NonAssocWord.length ht)
    rw [← length_signList]
    cases reverse
    exacts [congrArg _ hT.symm, congrArg _ hB.symm]
  let s : Level.Shape := .move reverse (.of ()) 0 A B C (hi := Nat.one_pos)
  have htop : Level.unsigned L.topParen = s.above := by
    cases reverse
    exacts [ht, hb]
  have hbot : Level.unsigned L.botParen = s.below := by
    cases reverse
    exacts [hb, ht]
  obtain ⟨f, hf, -⟩ := Level.exists_signing
  obtain ⟨ht₁, ht₂⟩ := hf s.above (w.map not) (by
    rw [List.length_map, ← htop, ← length_signList, hT])
  obtain ⟨hb₁, hb₂⟩ := hf s.below (w.map not) (by
    rw [List.length_map, ← hbot, ← length_signList, hB])
  have hN : s.width = w.length := by
    rw [Level.Shape.width, ← htop, ← length_signList, hT]
  let l : Level := ⟨s, f _ _, f _ _, ht₁, hb₁, by
    rw [ht₂, hb₂, show s.row = List.replicate (w.map not).length .id by
      rw [List.length_map, ← hN]
      rfl]
    exact Diagram.orientedRow_append_replicate _ [] [] [] rfl⟩
  have hlt : (Level.signList l.top).map not = w := by
    rw [show Level.signList l.top = w.map not from ht₂]
    simp [Function.comp_def]
  obtain ⟨D, hD, hl, -⟩ := exists_isDiagram_level (l := l) (FramedTangleB.strands_isBlackboard w)
    (isMorseWord_strands w) rfl (hlt.trans (strands_topWord w).symm) e hL htop hbot
  have h (k : Fin l.shape.width) : (0, (k : ℕ)) ∈ D.walk (e.symm (.inl (k.cast hN))) ∧
      D.isUp (0, (k : ℕ)) = !(w.get (k.cast hN)) := by
    have hb : L.toTangleB.IsTopEnd (k.cast hN, !w.get (k.cast hN)) := by
      rw [hL]
      exact (strands_isTopEnd w _ _).2 rfl
    have h := mem_walk_of_isTopEnd hD (e.apply_symm_apply _) hb
    rw [hL] at h
    change (0, endRank (strands w) _) ∈ _ ∧ D.isUp (0, endRank (strands w) _) = _ at h
    rw [endRank_strands] at h
    exact h
  rw [qTangleIntegral_eq hφ hD.presents hD.top hD.bottom,
    BracketedIntegral.withNu_of_numMinima_eq_zero D _ (numMinima_eq_zero hl fun t i _ h => by
      cases h),
    compositeValue_level hl (fun i j h => Fin.ext (Fin.mk.inj (Sum.inl_injective
      (e.symm.injective h)))) h]
  have key : ∀ {N : ℕ} (hN : N = w.length) (Φ : CompletedChordAlgebra K (Fin 3)),
      CompletedChordAlgebra.glue K (fun k : Fin N => (e.symm (.inl (k.cast hN)), 0))
        (fun k => w.get (k.cast hN)) (CompletedChordAlgebra.pull K
          (Level.Shape.cabling 0 A.length B.length C.length) Φ) =
      CompletedChordAlgebra.glue K (fun i => (e.symm (.inl i), 0)) w.get
        (CompletedChordAlgebra.pull K (fun i : Fin w.length => some (if (i : ℕ) < A.length then 0
          else if (i : ℕ) < A.length + B.length then 1 else 2)) Φ) := by
    rintro _ rfl Φ
    refine congrArg (fun f => CompletedChordAlgebra.glue K _ _
      (CompletedChordAlgebra.pull K f Φ)) (funext fun i => ?_)
    have := i.2
    simp only [Level.Shape.cabling]
    split_ifs <;> first | rfl | omega
  exact congrArg _ (key hN _)

/-- **The values on the elementary q-tangles** are those that are printed. -/
theorem hasElementaryValues_qTangleIntegral
    {φ : GradedCompletion (FreeAlgebra.gradedPart K (Fin 2))}
    (hφ : Associator.IsDrinfeldAssociator (1 : K) φ) :
    HasElementaryValues φ (qTangleIntegral hφ) where
  crossing e _ _ _ _ hL := qTangleIntegral_crossing hφ e hL
  cap e _ _ hL := qTangleIntegral_cap hφ e hL
  cup e _ _ hL := qTangleIntegral_cup hφ e hL
  move e _ hL _ _ _ reverse ht hb := qTangleIntegral_move hφ e hL reverse ht hb

end FurtherNotions

end
