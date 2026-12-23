/-
The points of the diagram of a token path among the marks of its stage.
-/
import Canon.Lemmas.FoamCategories.Comparison.RawPieces
import Canon.Lemmas.FoamCategories.Comparison.StageMarks

/-!
# A diagram read on the marks of its stage

When the labels `n` of a path of tokens are forgotten, the marks with a strand become the points
of the diagram, in their order in each region.  Up to order the arcs of the diagram are the straight
strands of the layers, head first, and the turns, and its crossings are the corners of the layers.

* `FoamCat.map_stageMarkPairs_eq_flatMap`, `FoamCat.map_stageCorners_eq_flatMap`: the marks of
  the pieces, layer by layer.
* `FoamCat.exists_stagePoints`: **the points, arcs and crossings of the diagram on the marks**.
-/

noncomputable section

namespace FoamCat

open Diagram.Layered ColouredKR

variable {n : ℕ}

/-- The number of strands before a place of a word of tokens. -/
def strandRank (w : List (Option (Strand n))) (a : ℕ) : ℕ :=
  (w.take a).reduceOption.length

/-- Beyond a first part the strands of that part are counted. -/
theorem strandRank_append_add (u w : List (Option (Strand n))) (a : ℕ) :
    strandRank (u ++ w) (u.length + a) = u.reduceOption.length + strandRank w a := by
  simp [strandRank, List.take_append, List.take_of_length_le, List.reduceOption_append]

/-- Beyond two parts their strands are counted. -/
theorem strandRank_append_append_add (u v w : List (Option (Strand n))) (a : ℕ) :
    strandRank (u ++ v ++ w) (u.length + v.length + a) =
      u.reduceOption.length + v.reduceOption.length + strandRank w a := by
  rw [← List.length_append, strandRank_append_add, List.reduceOption_append, List.length_append]

/-- Inside a first part the rest does not count. -/
theorem strandRank_append_of_le (u w : List (Option (Strand n))) {a : ℕ} (ha : a ≤ u.length) :
    strandRank (u ++ w) a = strandRank u a := by
  rw [strandRank, List.take_append_of_le_length ha]
  rfl

/-- A strand is found in the word without labels `n` at its rank. -/
theorem getElem?_reduceOption_strandRank : ∀ {w : List (Option (Strand n))} {a : ℕ} {z : Strand n},
    w[a]? = some (some z) → w.reduceOption[strandRank w a]? = some z
  | [], _, _, h => by simp at h
  | x :: w, 0, _, h => by
    obtain rfl : x = some _ := by simpa using h
    simp [strandRank, List.reduceOption_cons_of_some]
  | none :: w, a + 1, _, h => by
    simpa [strandRank, List.reduceOption_cons_of_none] using
      getElem?_reduceOption_strandRank (w := w) (a := a) (by simpa using h)
  | some y :: w, a + 1, _, h => by
    simpa [strandRank, List.reduceOption_cons_of_some] using
      getElem?_reduceOption_strandRank (w := w) (a := a) (by simpa using h)

/-- Different strands have different ranks. -/
theorem strandRank_lt {w : List (Option (Strand n))} {a a' : ℕ} {z : Strand n}
    (h : w[a]? = some (some z)) (ha : a < a') : strandRank w a < strandRank w a' := by
  obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.1 h
  obtain ⟨c, rfl⟩ : ∃ c, a' = a + 1 + c := ⟨a' - (a + 1), by omega⟩
  simp only [strandRank, List.take_add, List.take_one, List.drop_eq_getElem_cons hl, he,
    List.reduceOption_append, List.length_append, List.head?_cons, Option.toList_some,
    List.reduceOption_cons_of_some, List.length_cons]
  omega

/-- Every strand of the word without labels `n` has its place among the tokens. -/
theorem exists_strandRank_eq : ∀ {w : List (Option (Strand n))} {j : ℕ},
    j < w.reduceOption.length → ∃ (a : ℕ) (z : Strand n), w[a]? = some (some z) ∧
      strandRank w a = j
  | [], j, h => by simp at h
  | none :: w, j, h => by
    obtain ⟨a, z, h₁, h₂⟩ := exists_strandRank_eq (w := w) (j := j)
      (by simpa [List.reduceOption_cons_of_none] using h)
    exact ⟨a + 1, z, by simpa using h₁,
      by simpa [strandRank, List.reduceOption_cons_of_none] using h₂⟩
  | some y :: w, 0, _ => ⟨0, y, rfl, rfl⟩
  | some y :: w, j + 1, h => by
    obtain ⟨a, z, h₁, h₂⟩ := exists_strandRank_eq (w := w) (j := j)
      (by simpa [List.reduceOption_cons_of_some] using h)
    exact ⟨a + 1, z, by simpa using h₁,
      by simpa [strandRank, List.reduceOption_cons_of_some] using h₂⟩

namespace TokenLayer

/-- The strand of a place runs forwards. -/
def endForward (l : TokenLayer n) (e : End l) : Bool :=
  (endToken l e).elim false Strand.forward

/-- A straight strand, head first. -/
def headFirst (l : TokenLayer n) (a : End l × End l) : End l × End l :=
  if endForward l a.1 then a else a.swap

/-- The coordinates of a place of a layer above the boundary `i`, counting strands only. -/
def endCoord (i : ℕ) (l : TokenLayer n) : End l → ℕ × ℕ :=
  Sum.elim (fun a => (i, strandRank (dom l) a)) fun a => (i + 1, strandRank (cod l) a)

/-- Strands that stay, on coordinates. -/
theorem map_filter_straight {E : Type*} (f : E → ℕ × ℕ) (fwd : E → Bool) (i : ℕ) :
    ∀ (w : List (Option (Strand n))) (a a' : ℕ) (top bottom : Fin w.length → E),
      (∀ j, fwd (top j) = (w[(j : ℕ)]).elim false Strand.forward) →
      (∀ j, f (top j) = (i + 1, a' + strandRank w j)) →
      (∀ j, f (bottom j) = (i, a + strandRank w j)) →
      ((((List.finRange w.length).filter fun j => w[j].isSome).map fun j => (top j, bottom j)).map
        fun p => Prod.map f f (if fwd p.1 then p else p.swap)) = straightArcs i w.reduceOption a a'
  | [], _, _, _, _, _, _, _ => rfl
  | o :: w, a, a', top, bottom, hw, ht, hb => by
    have hw0 := hw ⟨0, Nat.succ_pos _⟩
    have ht0 := ht ⟨0, Nat.succ_pos _⟩
    have hb0 := hb ⟨0, Nat.succ_pos _⟩
    have ih := fun b b' => map_filter_straight f fwd i w b b' (fun j => top j.succ)
      (fun j => bottom j.succ) (fun j => by simpa using hw j.succ)
    simp only [List.map_map, Function.comp_def] at ih ⊢
    rcases o with _ | z
    · rw [List.reduceOption_cons_of_none]
      refine Eq.trans ?_ (ih a a' (fun j => ?_) fun j => ?_)
      · simp [List.finRange_succ, List.filter_map, Function.comp_def]
      · simpa [strandRank, List.reduceOption_cons_of_none] using ht j.succ
      · simpa [strandRank, List.reduceOption_cons_of_none] using hb j.succ
    · rw [List.reduceOption_cons_of_some, straightArcs,
        ← ih (a + 1) (a' + 1) (fun j => ?_) fun j => ?_]
      · clear ih
        cases hz : z.forward <;>
          simp_all [List.finRange_succ, List.filter_cons, List.filter_map, Function.comp_def,
            coordPair, strandRank]
      · simpa [strandRank, List.reduceOption_cons_of_some, Nat.add_assoc, Nat.add_comm 1] using
          ht j.succ
      · simpa [strandRank, List.reduceOption_cons_of_some, Nat.add_assoc, Nat.add_comm 1] using
          hb j.succ

/-- The straight strands head first, the births and the deaths of a layer are its arcs without
labels `n`, on coordinates. -/
theorem map_layerEnds (i : ℕ) (l : TokenLayer n) :
    ((straightEnds l).map fun a => Prod.map (endCoord i l) (endCoord i l) (headFirst l a)) ++
        (splitEnds l).map (Prod.map (endCoord i l) (endCoord i l)) ++
        (mergeEnds l).map (fun a => Prod.map (endCoord i l) (endCoord i l) a.swap) =
      rawLayerArcs i (forget l) := by
  obtain ⟨p, pc, q⟩ := l
  simp only [straightEnds, List.map_append, rawLayerArcs, forget, List.append_assoc]
  refine congrArg₂ (· ++ ·) ?_ (congrArg₂ (· ++ ·) ?_ ?_)
  · refine map_filter_straight _ _ i p 0 0 _ _ (fun j => ?_) (fun j => ?_) fun j => ?_
    · show ((p ++ tokensOut pc ++ q)[(j : ℕ)]'(by simp; omega)).elim false Strand.forward = _
      simp only [List.getElem_append_left
          (show (j : ℕ) < (p ++ tokensOut pc).length by simp; omega),
        List.getElem_append_left j.isLt]
    all_goals
      simp [endCoord, pieceEnd, dom, cod, List.append_assoc, strandRank_append_of_le, j.isLt.le]
  · refine map_filter_straight _ _ i q _ _ _ _ (fun j => ?_) (fun j => ?_) fun j => ?_
    · show ((p ++ tokensOut pc ++ q)[p.length + (tokensOut pc).length + (j : ℕ)]'
        (by simp; omega)).elim false Strand.forward = _
      rw [List.getElem_append_right (by simp)]
      simp
    · rcases pc with f | z | z | ⟨x, y, over⟩
      · exact f.elim
      all_goals
        refine Prod.ext rfl ((strandRank_append_append_add p _ q j).trans ?_)
        simp [tokensOut, Piece.cod, List.reduceOption_cons_of_some,
          List.reduceOption_cons_of_none]
    · rcases pc with f | z | z | ⟨x, y, over⟩
      · exact f.elim
      all_goals
        refine Prod.ext rfl ((strandRank_append_append_add p _ q j).trans ?_)
        simp [tokensIn, Piece.dom, List.reduceOption_cons_of_some,
          List.reduceOption_cons_of_none]
  · rcases pc with f | z | z | ⟨x, y, over⟩
    · exact f.elim
    · cases hz : z.forward <;>
        simp [splitEnds, mergeEnds, turnArcs, coordPair, hz, endCoord, coreEnd, dom, tokensIn,
          Prod.map, List.take_of_length_le, List.append_assoc, strandRank,
          List.take_append, List.reduceOption_append, List.reduceOption_cons_of_some]
    · cases hz : z.forward <;>
        simp [splitEnds, mergeEnds, turnArcs, coordPair, hz, endCoord, coreEnd, cod, tokensOut,
          Prod.map, List.take_of_length_le, List.append_assoc, strandRank,
          List.take_append, List.reduceOption_append, List.reduceOption_cons_of_some]
    · rfl

/-- The crossing of a layer on coordinates. -/
theorem map_crossEnds (i : ℕ) : ∀ (l : TokenLayer n),
    (∀ p x y over q, l = (p, Piece.cross x y over, q) → x.forward = true ∧ y.forward = true) →
    (crossEnds l).map (fun C => (C.1, C.2.1, C.2.2.1, endCoord i l ∘ C.2.2.2)) =
      rawLayerCrossings i (forget l)
  | (_, .inl f, _), _ => f.elim
  | (_, .inr (.inl _), _), _ => rfl
  | (_, .inr (.inr (.inl _)), _), _ => rfl
  | (p, .inr (.inr (.inr (x, y, over))), q), h => by
    obtain ⟨hx, hy⟩ := h p x y over q rfl
    simp only [crossEnds, rawLayerCrossings, forget, hx, hy, if_true, List.map_cons, List.map_nil]
    refine List.singleton_inj.2 (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))
    funext j
    have e : ∀ z z' : Strand n,
        strandRank (p ++ [some z, some z'] ++ q) p.length = p.reduceOption.length ∧
          strandRank (p ++ [some z, some z'] ++ q) (p.length + 1) = p.reduceOption.length + 1 :=
      fun z z' => ⟨by simp [strandRank],
        by simp [strandRank, List.take_append, List.take_of_length_le, List.reduceOption_append,
          List.reduceOption_cons_of_some]⟩
    match j with
    | 0 => exact Prod.ext rfl (e x y).2
    | 1 => exact Prod.ext rfl (e x y).1
    | 2 => exact Prod.ext rfl (e y x).2
    | 3 => exact Prod.ext rfl (e y x).1

/-- The strands at the corners of the crossing of a layer have its colours. -/
theorem endToken_crossEnds : ∀ (l : TokenLayer n), ∀ C ∈ crossEnds l, ∀ j,
    ∃ z, endToken l (C.2.2.2 j) = some z ∧ z.colour = cornerColour C.1 C.2.1 j
  | (_, .inl f, _), _, _, _ => f.elim
  | (_, .inr (.inl _), _), C, h, _ => by simp [crossEnds] at h
  | (_, .inr (.inr (.inl _)), _), C, h, _ => by simp [crossEnds] at h
  | (p, .inr (.inr (.inr (x, y, over))), q), C, h, j => by
    simp only [crossEnds, List.mem_singleton] at h
    subst h
    have e : ∀ (z z' : Strand n) (k : ℕ)
        (hk : p.length + k < (p ++ [some z, some z'] ++ q).length) (hk' : k < 2),
        (p ++ [some z, some z'] ++ q)[p.length + k] = some (![z, z'] ⟨k, hk'⟩) :=
      fun z z' k hk hk' => by
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
        interval_cases k <;> simp
    match j with
    | 0 => exact ⟨y, e x y 1 _ (by omega), rfl⟩
    | 1 => exact ⟨x, e x y 0 _ (by omega), rfl⟩
    | 2 => exact ⟨x, e y x 1 _ (by omega), rfl⟩
    | 3 => exact ⟨y, e y x 0 _ (by omega), rfl⟩

end TokenLayer

variable {u v : List (Option (Strand n))} {ls : List (TokenLayer n)}

/-- A map of the pairs of marks with strands, layer by layer. -/
theorem map_stageMarkPairs_eq_flatMap {β : Type*} (h : IsTokenPath u ls v)
    {f : ∀ l : TokenLayer n, List (TokenLayer.End l × TokenLayer.End l)}
    (hsome : ∀ l, ∀ a ∈ f l,
      (TokenLayer.endToken l a.1).isSome ∧ (TokenLayer.endToken l a.2).isSome)
    (G : SomeMark u ls × SomeMark u ls → β)
    (G' : ∀ i : Fin ls.length, TokenLayer.End ls[(i : ℕ)] × TokenLayer.End ls[(i : ℕ)] → β)
    (hG : ∀ i a h₁ h₂, G (⟨layerMark h i a.1, h₁⟩, ⟨layerMark h i a.2, h₂⟩) = G' i a) :
    (stageMarkPairs h f).map G =
      (List.finRange ls.length).flatMap fun i : Fin ls.length => (f ls[(i : ℕ)]).map (G' i) := by
  rw [stageMarkPairs, List.map_filterMap, List.filterMap_flatMap]
  refine List.flatMap_congr fun i _ => ?_
  rw [List.filterMap_map, ← List.filterMap_eq_map]
  refine List.filterMap_congr fun a ha => ?_
  obtain ⟨h₁, h₂⟩ := hsome _ a ha
  rw [← markToken_layerMark h] at h₁ h₂
  simp only [Function.comp_apply, dif_pos (And.intro h₁ h₂), Option.map_some, hG]

/-- A map of the corners of the crossings on the marks with strands, layer by layer. -/
theorem map_stageCorners_eq_flatMap {β : Type*} (h : IsTokenPath u ls v)
    (G : ℕ × ℕ × Bool × (Fin 4 → SomeMark u ls) → β)
    (G' : ∀ i : Fin ls.length, ℕ × ℕ × Bool × (Fin 4 → TokenLayer.End ls[(i : ℕ)]) → β)
    (hG : ∀ i C (hC : ∀ j, (markToken (layerMark h i (C.2.2.2 j))).isSome),
      G (C.1, C.2.1, C.2.2.1, fun j => ⟨layerMark h i (C.2.2.2 j), hC j⟩) = G' i C) :
    ((stageCorners h fun x => (markStrand x).colour).map
        fun C => G (C.1, C.2.1, C.2.2.1, C.2.2.2.1)) =
      (List.finRange ls.length).flatMap fun i : Fin ls.length =>
        (TokenLayer.crossEnds ls[(i : ℕ)]).map (G' i) := by
  rw [stageCorners, List.map_filterMap, List.filterMap_flatMap]
  refine List.flatMap_congr fun i _ => ?_
  rw [List.filterMap_map, ← List.filterMap_eq_map]
  refine List.filterMap_congr fun C hC => ?_
  have hsome : ∀ j, (markToken (layerMark h i (C.2.2.2 j))).isSome := fun j => by
    obtain ⟨z, hz, -⟩ := TokenLayer.endToken_crossEnds _ C hC j
    rw [markToken_layerMark h, hz]
    rfl
  have hcol : ∀ j, (markStrand ⟨layerMark h i (C.2.2.2 j), hsome j⟩).colour =
      cornerColour C.1 C.2.1 j := fun j => by
    obtain ⟨z, hz, hz'⟩ := TokenLayer.endToken_crossEnds _ C hC j
    rw [← hz', Option.some.inj ((markToken_eq _).symm.trans ((markToken_layerMark h i _).trans hz))]
  simp only [Function.comp_apply, dif_pos hsome, dif_pos hcol, Option.map_some, hG]

/-- **The diagram of a path of tokens on the marks of its stage**: the marks with a strand are
its points, with the colour of the strand; up to order its arcs are the straight strands head
first and the turns of the layers, and its crossings are the corners of the layers. -/
theorem exists_stagePoints (h : IsTokenPath u ls v) (hu : u.reduceOption = [])
    (hf : ∀ p x y over q, ((p, Piece.cross x y over, q) : TokenLayer n) ∈ ls →
      x.forward = true ∧ y.forward = true)
    (D : LinkDiagram n) (hD : D.1 = ls.map TokenLayer.forget) :
    ∃ e : SomeMark u ls ≃ Point D,
      (∀ x, pointColour D (e x) = (markStrand x).colour) ∧
      ((arcs D).map fun A => (e.symm A.1.1, e.symm A.1.2)).Perm
        ((stageMarkPairs h TokenLayer.straightEnds).map
            (fun p => if (markStrand p.1).forward then p else p.swap) ++
          stageMarkPairs h TokenLayer.splitEnds ++
          (stageMarkPairs h TokenLayer.mergeEnds).map Prod.swap) ∧
      ((crossings D).map fun C => (C.1, C.2.1, C.2.2.1, e.symm ∘ C.2.2.2.1)).Perm
        ((stageCorners h fun x => (markStrand x).colour).map
          fun C => (C.1, C.2.1, C.2.2.1, C.2.2.2.1)) := by
  obtain ⟨D, hD'⟩ := D
  obtain rfl : D = ls.map TokenLayer.forget := hD
  -- the regions
  have hword : ∀ r ≤ ls.length,
      wordAt [] (ls.map TokenLayer.forget) r = (tokensAt u ls r).reduceOption := by
    intro r hr
    rcases r with _ | r
    · rw [wordAt, tokensAt, hu]
    · rw [wordAt_succ [] _ r (by simpa using hr), tokensAt_succ u ls r hr, List.getElem_map,
        (TokenLayer.dom_forget _).2]
  -- the coordinates
  let c : StageMark u ls → ℕ × ℕ := fun x =>
    ((x.1 : ℕ), strandRank (tokensAt u ls x.1) x.2)
  have hget : ∀ x : SomeMark u ls,
      (tokensAt u ls x.1.1)[(x.1.2 : ℕ)]? = some (some (markStrand x)) := fun x => by
    rw [List.getElem?_eq_getElem x.1.2.isLt]
    exact congrArg some (markToken_eq x)
  have hlt : ∀ x : SomeMark u ls, strandRank (tokensAt u ls x.1.1) x.1.2 <
        (wordAt [] (ls.map TokenLayer.forget) x.1.1).length := fun x => by
    rw [hword _ (Nat.le_of_lt_succ x.1.1.isLt)]
    exact (List.getElem?_eq_some_iff.1 (getElem?_reduceOption_strandRank (hget x))).1
  have hcinj : Function.Injective fun x : SomeMark u ls => c x.1 := by
    rintro ⟨⟨r, a⟩, hx⟩ ⟨⟨r', a'⟩, hy⟩ hc
    simp only [c, Prod.mk.injEq] at hc
    obtain rfl : r = r' := Fin.ext hc.1
    rcases lt_trichotomy (a : ℕ) a' with hl | hl | hl
    · exact absurd hc.2 (strandRank_lt (hget ⟨⟨r, a⟩, hx⟩) hl).ne
    · obtain rfl : a = a' := Fin.ext hl
      rfl
    · exact absurd hc.2 (strandRank_lt (hget ⟨⟨r, a'⟩, hy⟩) hl).ne'
  let g : SomeMark u ls → Point ⟨ls.map TokenLayer.forget, hD'⟩ :=
    fun x => ⟨Fin.cast (by simp) x.1.1, ⟨strandRank (tokensAt u ls x.1.1) x.1.2, hlt x⟩⟩
  have hg : Function.Bijective g := by
    refine ⟨fun x y hxy => hcinj (congrArg (markCoord ⟨_, hD'⟩) hxy), ?_⟩
    rintro ⟨r, j⟩
    have hr : (r : ℕ) < ls.length + 1 := by simpa using r.isLt
    obtain ⟨a, z, ha, hj⟩ := exists_strandRank_eq (w := tokensAt u ls r) (j := j) (by
      rw [← hword _ (Nat.le_of_lt_succ hr)]
      exact j.isLt)
    obtain ⟨hal, hae⟩ := List.getElem?_eq_some_iff.1 ha
    exact ⟨⟨⟨⟨r, hr⟩, ⟨a, hal⟩⟩, Option.isSome_iff_exists.2 ⟨z, hae⟩⟩,
      markCoord_injective _ (Prod.ext rfl hj)⟩
  let e := Equiv.ofBijective g hg
  have hcoord : ∀ p, c (e.symm p).1 = markCoord ⟨_, hD'⟩ p := fun p =>
    congrArg (markCoord ⟨_, hD'⟩) (e.apply_symm_apply p)
  have hmark : ∀ (i : Fin ls.length) (a : TokenLayer.End ls[(i : ℕ)]),
      c (layerMark h i a) = TokenLayer.endCoord i _ a := by
    rintro i (a | a)
    · simp [c, layerMark, TokenLayer.endCoord, tokensAt_eq_dom h i i.isLt]
    · simp [c, layerMark, TokenLayer.endCoord, tokensAt_succ u ls i i.isLt]
  -- layer by layer
  have hflat : ∀ (ls : List (TokenLayer n)) (i : ℕ),
      ((List.finRange ls.length).flatMap fun j : Fin ls.length =>
          rawLayerArcs (i + j) (TokenLayer.forget ls[(j : ℕ)])) =
        rawArcs i (ls.map TokenLayer.forget) ∧
      ((List.finRange ls.length).flatMap fun j : Fin ls.length =>
          rawLayerCrossings (i + j) (TokenLayer.forget ls[(j : ℕ)])) =
        rawCrossings i (ls.map TokenLayer.forget) := by
    intro ls
    induction ls with
    | nil => exact fun i => ⟨rfl, rfl⟩
    | cons l ls ih =>
      intro i
      obtain ⟨h₁, h₂⟩ := ih (i + 1)
      simp only [List.length_cons, List.finRange_succ, List.flatMap_cons, List.flatMap_map,
        List.map_cons, rawArcs, rawCrossings, ← h₁, ← h₂]
      simp [Nat.add_assoc, Nat.add_comm 1]
  obtain ⟨harcs, hcross⟩ := hflat ls 0
  simp only [Nat.zero_add] at harcs hcross
  have hforward : ∀ (i : Fin ls.length) (a : TokenLayer.End ls[(i : ℕ)])
      (ha : (markToken (layerMark h i a)).isSome),
      (markStrand ⟨layerMark h i a, ha⟩).forward = TokenLayer.endForward _ a := fun i a ha => by
    rw [TokenLayer.endForward, ← markToken_layerMark h, markToken_eq ⟨_, ha⟩]
    rfl
  refine ⟨e, fun x => ?_, ?_, ?_⟩
  · have h₁ := getElem?_reduceOption_strandRank (hget x)
    rw [← hword _ (Nat.le_of_lt_succ x.1.1.isLt)] at h₁
    exact congrArg Strand.colour (List.getElem?_eq_some_iff.1 h₁).2
  · refine (List.map_perm_map_iff (hcinj.prodMap hcinj)).1 ?_
    rw [List.map_map, show ((Prod.map (fun x : SomeMark u ls => c x.1) fun x => c x.1) ∘
        fun A : Arc (pointColour ⟨ls.map TokenLayer.forget, hD'⟩) =>
          (e.symm A.1.1, e.symm A.1.2)) = arcCoord ⟨_, hD'⟩ from
      funext fun A => Prod.ext (hcoord _) (hcoord _), (pieces_coord ⟨_, hD'⟩).1, ← harcs]
    rw [List.map_append, List.map_append, List.map_map, List.map_map,
      map_stageMarkPairs_eq_flatMap h
        (fun l a ha => by
          obtain ⟨z, h₁, h₂⟩ := TokenLayer.endToken_straightEnds ha
          simp [h₁, h₂]) _
        (fun i a => Prod.map (TokenLayer.endCoord i _) (TokenLayer.endCoord i _)
          (TokenLayer.headFirst _ a))
        (fun i a h₁ h₂ => by
          simp only [Function.comp_apply, hforward, TokenLayer.headFirst]
          split_ifs <;> exact Prod.ext (hmark i _) (hmark i _)),
      map_stageMarkPairs_eq_flatMap h
        (fun l a ha => by
          obtain ⟨z, -, h₁, h₂⟩ := TokenLayer.endToken_splitEnds ha
          simp [h₁, h₂]) _
        (fun i => Prod.map (TokenLayer.endCoord i _) (TokenLayer.endCoord i _))
        (fun i a h₁ h₂ => Prod.ext (hmark i _) (hmark i _)),
      map_stageMarkPairs_eq_flatMap h
        (fun l a ha => by
          obtain ⟨z, -, h₁, h₂⟩ := TokenLayer.endToken_mergeEnds ha
          simp [h₁, h₂]) _
        (fun i a => Prod.map (TokenLayer.endCoord i _) (TokenLayer.endCoord i _) a.swap)
        (fun i a h₁ h₂ => Prod.ext (hmark i _) (hmark i _))]
    refine List.Perm.trans (.of_eq (List.flatMap_congr fun i _ =>
      (TokenLayer.map_layerEnds i _).symm)) ?_
    exact (List.flatMap_append_perm _ _ _).symm.trans
      ((List.flatMap_append_perm _ _ _).symm.append_right _)
  · have hinj : Function.Injective fun C : ℕ × ℕ × Bool × (Fin 4 → SomeMark u ls) =>
        (C.1, C.2.1, C.2.2.1, fun j => c (C.2.2.2 j).1) := by
      rintro ⟨a, b, s, f⟩ ⟨a', b', s', f'⟩ hc
      simp only [Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl, rfl, hc⟩ := hc
      exact congrArg (fun f => (a, b, s, f)) (funext fun j => hcinj (congrFun hc j))
    refine (List.map_perm_map_iff hinj).1 (.of_eq ?_)
    rw [List.map_map, List.map_map]
    refine Eq.trans ?_ (((pieces_coord ⟨_, hD'⟩).2.trans hcross.symm).trans ?_)
    · exact List.map_congr_left fun C _ => Prod.ext rfl (Prod.ext rfl (Prod.ext rfl
        (funext fun j => hcoord _)))
    · refine Eq.trans (List.flatMap_congr fun i _ => (TokenLayer.map_crossEnds i _
        fun p x y over q e' => hf p x y over q (e' ▸ List.getElem_mem i.isLt)).symm) ?_
      exact (map_stageCorners_eq_flatMap h
        (fun C => (C.1, C.2.1, C.2.2.1, fun j => c (C.2.2.2 j).1)) _
        fun i C hC => Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun j => hmark i _)))).symm

end FoamCat

end
