/-
The cable of a directed diagram is a directed diagram.
-/
import Canon.Lemmas.FoamCategories.Kirby.CableSurgery
import Canon.Lemmas.FoamCategories.Kirby.CableTyping
import Canon.Lemmas.FoamCategories.Kirby.Invariance.LiftedRegion

/-!
# Cables are directed

Parallels of a strand are directed alternately.  In this way a cable, and the turnbacks in it that
join two neighbouring parallels, are again diagrams of directed strands: the ends of every cup and
cap, and the strands at the two sides of a layer, are directed as they must be.  So the annuli
between two neighbouring parallels are oriented.

## Main results

* `FoamCat.isPath_cableLayer`: a cabled layer is a directed diagram.
* `FoamCat.exists_isPath_junction`: so is a junction with its turnbacks.
-/

open Diagram.Layered

namespace FoamCat

variable {r : ℕ}

/-- The directed strands of a cable over a word `w` of strands, the strand number `i` having
`A i` parallels. -/
def directedStrands (w : List (TangleStrand r)) (A : List ℕ) : List (TangleStrand r) :=
  (w.zip A).flatMap fun z => parallelStrands z.2 z.1

/-- The parallels of the same strand run the other way. -/
theorem parallelStrands_reverse (n : ℕ) (x : TangleStrand r) :
    parallelStrands n x.reverse = ((parallelStrands n x).map TangleStrand.reverse).reverse := by
  obtain ⟨c, b⟩ := x
  cases b <;> simp [parallelStrands, TangleStrand.reverse, Function.comp_def]

/-- The parallels from left to right: they are directed alternately, the first one in the
direction of the strand, from its left, like the strand. -/
theorem parallelStrands_eq_map (n : ℕ) (x : TangleStrand r) :
    parallelStrands n x =
      (List.range n).map fun i => (x.1, decide (Even (if x.2 then i else n - i))) := by
  obtain ⟨c, b⟩ := x
  cases b
  · refine List.ext_getElem (by simp [parallelStrands]) fun i h h' => ?_
    have hi : i < n := by simpa using h'
    have e : n - i = n - 1 - i + 1 := by omega
    simp only [parallelStrands, Bool.false_eq_true, if_false, List.getElem_reverse,
      List.getElem_map, List.getElem_range, List.length_map, List.length_range,
      TangleStrand.reverse, e, Nat.even_add_one, decide_not]
  · simp [parallelStrands]

/-- Two more parallels are two neighbouring strands with opposite directions. -/
theorem parallelStrands_add_two (n : ℕ) (x : TangleStrand r) {c : ℕ} (hc : c ≤ n) :
    ∃ z, parallelStrands (n + 2) x =
      (parallelStrands n x).take c ++ [z, z.reverse] ++ (parallelStrands n x).drop c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hc
  obtain ⟨a, b⟩ := x
  refine ⟨(a, decide (Even (if b then c else d))), ?_⟩
  simp only [parallelStrands_eq_map]
  rw [show c + d + 2 = c + (2 + d) by omega, List.range_add, List.range_add, List.range_add]
  simp only [List.map_append, List.map_map, List.append_assoc]
  rw [List.take_left' (by simp), List.drop_left' (by simp)]
  congr 1
  · refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.1 hi
    cases b
    · simp [show c + (2 + d) - i = c + d - i + 2 by omega, Nat.even_add]
    · simp
  · congr 1
    · have e : c + (2 + d) - c = d + 2 := by omega
      have e' : c + (2 + d) - (c + 1) = d + 1 := by omega
      cases b <;> simp [List.range_succ, TangleStrand.reverse, e, e', Nat.even_add] <;>
        simp only [← decide_not, Nat.not_even_iff_odd]
    · refine List.map_congr_left fun i hi => ?_
      have hi := List.mem_range.1 hi
      cases b
      · simp [show c + (2 + d) - (c + 2 + i) = c + d - (c + i) by omega]
      · simp [Nat.even_add]

/-- Nested caps close strands against their reverses. -/
theorem isPath_caps (P Q : List (TangleStrand r)) : ∀ X : List (TangleStrand r),
    IsPath (N := PEmpty.{1}) TangleStrand.reverse PEmpty.elim PEmpty.elim
      (P ++ ((X.map TangleStrand.reverse).reverse ++ X) ++ Q)
      (X.mapIdx fun j z => (P ++ ((X.drop (j + 1)).map TangleStrand.reverse).reverse, .cap z,
        X.drop (j + 1) ++ Q)) (P ++ Q)
  | [] => by simp [IsPath]
  | z :: X => by
    rw [List.mapIdx_cons]
    exact ⟨by simp [Layer.dom, Piece.dom, Piece.cap],
      by simpa [Layer.cod, Piece.cod, Piece.cap] using isPath_caps P Q X⟩

/-- Nested cups open strands and their reverses. -/
theorem isPath_cups (P Q : List (TangleStrand r)) : ∀ X Y : List (TangleStrand r),
    IsPath (N := PEmpty.{1}) TangleStrand.reverse PEmpty.elim PEmpty.elim
      (P ++ (Y ++ (Y.map TangleStrand.reverse).reverse) ++ Q)
      (X.mapIdx fun j z => (P ++ (Y ++ X.take j), .cup z,
        ((Y ++ X.take j).map TangleStrand.reverse).reverse ++ Q))
      (P ++ (Y ++ X ++ ((Y ++ X).map TangleStrand.reverse).reverse) ++ Q)
  | [], Y => by simp [IsPath]
  | z :: X, Y => by
    rw [List.mapIdx_cons]
    exact ⟨by simp [Layer.dom, Piece.dom, Piece.cup],
      by simpa [Layer.cod, Piece.cod, Piece.cup] using isPath_cups P Q X (Y ++ [z])⟩

/-- A strand crosses others, among straight strands. -/
theorem isPath_pass_whisker (z : TangleStrand r) (o : Bool) (P Q : List (TangleStrand r)) :
    ∀ p ws : List (TangleStrand r),
      IsPath (N := PEmpty.{1}) TangleStrand.reverse PEmpty.elim PEmpty.elim
        (P ++ (p ++ z :: ws) ++ Q) ((Layer.pass z o p ws).map (Layer.whisker P Q))
        (P ++ (p ++ ws ++ [z]) ++ Q)
  | p, [] => by simp [IsPath, Layer.pass]
  | p, x :: ws => ⟨by simp [Layer.dom, Layer.whisker, Piece.dom, Piece.cross],
      by simpa [Layer.cod, Layer.whisker, Piece.cod, Piece.cross] using
        isPath_pass_whisker z o P Q (p ++ [x]) ws⟩

/-- A grid of crossings exchanges two bundles of strands. -/
theorem isPath_grid (o : Bool) (Y Q : List (TangleStrand r)) : ∀ X P : List (TangleStrand r),
    IsPath (N := PEmpty.{1}) TangleStrand.reverse PEmpty.elim PEmpty.elim (P ++ (X ++ Y) ++ Q)
      (X.mapIdx fun j z => (Layer.pass z o [] Y).map
        (Layer.whisker (P ++ X.take j) (X.drop (j + 1) ++ Q))).reverse.flatten
      (P ++ (Y ++ X) ++ Q)
  | [], P => by simp [IsPath]
  | z :: X, P => by
    rw [List.mapIdx_cons, List.reverse_cons, List.flatten_append]
    refine isPath_append_layers (S := P ++ (z :: (Y ++ X)) ++ Q) ?_ ?_
    · simpa using isPath_grid o Y Q X (P ++ [z])
    · simpa using isPath_pass_whisker z o P (X ++ Q) [] Y

/-- The cable over two words side by side. -/
theorem directedStrands_append {w : List (TangleStrand r)} {A : List ℕ} (h : w.length = A.length)
    (w' : List (TangleStrand r)) (A' : List ℕ) :
    directedStrands (w ++ w') (A ++ A') = directedStrands w A ++ directedStrands w' A' := by
  rw [directedStrands, List.zip_append h, List.flatMap_append]
  rfl

/-- The parallels of a row of segments. -/
theorem flatMap_eq_directedStrands (n : ℕ → ℕ) (e : ℕ → List (TangleStrand r)) :
    ∀ (w : List (TangleStrand r)) (k : ℕ),
      (∀ (i : ℕ) (hi : i < w.length), e (k + i) = parallelStrands (n (k + i)) w[i]) →
      (List.range w.length).flatMap (fun i => e (k + i)) =
        directedStrands w ((List.range' k w.length).map n)
  | [], _, _ => rfl
  | x :: w, k, h => by
    have ih := flatMap_eq_directedStrands n e w (k + 1) fun i hi => by
      have := h (i + 1) (by simpa using hi)
      simpa [Nat.add_assoc, Nat.add_comm 1] using this
    have h0 := h 0 (by simp)
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, h0,
      List.range'_succ, List.map_cons]
    rw [directedStrands, List.zip_cons_cons, List.flatMap_cons]
    refine congrArg₂ _ rfl ?_
    rw [← directedStrands, ← ih]
    simp [Nat.add_assoc, Nat.add_comm 1]

/-- The parallels of the strands before, in and after a piece. -/
theorem flatMap_parallelStrands (n : ℕ → ℕ) (p m q : List (TangleStrand r)) :
    let e := fun s => ((p ++ m ++ q)[s]?).elim [] (parallelStrands (n s))
    (List.range p.length).flatMap e = directedStrands p ((List.range p.length).map n) ∧
      (∀ (i : ℕ) (hi : i < m.length),
        e (p.length + i) = parallelStrands (n (p.length + i)) m[i]) ∧
      (List.range q.length).flatMap (fun i => e (p.length + m.length + i)) =
        directedStrands q ((List.range' (p.length + m.length) q.length).map n) := by
  intro e
  refine ⟨?_, fun i hi => ?_, flatMap_eq_directedStrands n e q _ fun i hi => ?_⟩
  · rw [List.range_eq_range', ← flatMap_eq_directedStrands n e p 0 fun i hi => ?_]
    · simp [List.range_eq_range']
    · simp [e, List.getElem?_append, hi]
  · simp [e, List.getElem?_append, hi]
  · have h : (p ++ m ++ q)[p.length + m.length + i]? = some q[i] := by
      rw [List.getElem?_append_right (by simp)]
      simp [hi]
    show ((p ++ m ++ q)[p.length + m.length + i]?).elim [] _ = _
    rw [h]
    rfl

/-- **A cabled layer is a directed diagram** from the parallels of the strands below it to those
of the strands above it. -/
theorem isPath_cableLayer (l : TangleLayer r) (j : ℕ) (n : ℕ → ℕ) :
    IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim
      (directedStrands (l.dom TangleStrand.reverse PEmpty.elim) ((bottomSlots l).map n))
      (cableLayer (fun s => ((layerSegments l j)[s]?).elim [] fun σ =>
        parallelStrands (n s) σ.strand) l)
      (directedStrands (l.cod TangleStrand.reverse PEmpty.elim) ((topSlots l).map n)) := by
  have he : ∀ s, ((layerSegments l j)[s]?).elim [] (fun σ => parallelStrands (n s) σ.strand) =
      (((layerSegments l j).map Segment.strand)[s]?).elim [] (parallelStrands (n s)) := fun s => by
    rw [List.getElem?_map]
    cases (layerSegments l j)[s]? <;> rfl
  simp only [he, map_strand_layerSegments]
  obtain ⟨p, piece, q⟩ := l
  rcases piece with f | x | x | ⟨x, y, o⟩
  · exact f.elim
  · obtain ⟨hP, hX, hQ⟩ := flatMap_parallelStrands n p [x] q
    have h := isPath_caps (directedStrands p ((List.range p.length).map n))
      (directedStrands q ((List.range' (p.length + 1) q.length).map n))
      (parallelStrands (n p.length) x)
    have hX := hX 0 (by simp)
    simp only [List.length_singleton, Nat.add_zero, List.getElem_cons_zero] at hP hX hQ
    simp only [cableLayer, hP, hX, hQ]
    convert h using 1
    · simp only [Layer.dom, Piece.dom, bottomSlots, List.map_append]
      rw [directedStrands_append (by simp), directedStrands_append (by simp)]
      simp [directedStrands, parallelStrands_reverse]
    · simp only [Layer.cod, Piece.cod, topSlots, List.map_append]
      rw [List.append_nil, directedStrands_append (by simp)]
  · obtain ⟨hP, hX, hQ⟩ := flatMap_parallelStrands n p [x] q
    have h := isPath_cups (directedStrands p ((List.range p.length).map n))
      (directedStrands q ((List.range' (p.length + 1) q.length).map n))
      (parallelStrands (n p.length) x) []
    have hX := hX 0 (by simp)
    simp only [List.length_singleton, Nat.add_zero, List.getElem_cons_zero] at hP hX hQ
    simp only [cableLayer, hP, hX, hQ]
    simp only [List.nil_append] at h
    convert h using 1
    · simp only [Layer.dom, Piece.dom, bottomSlots, List.map_append]
      rw [List.append_nil, directedStrands_append (by simp)]
      simp
    · simp only [Layer.cod, Piece.cod, topSlots, List.map_append]
      rw [directedStrands_append (by simp), directedStrands_append (by simp)]
      simp [directedStrands, parallelStrands_reverse]
  · obtain ⟨hP, hX, hQ⟩ := flatMap_parallelStrands n p [x, y] q
    have h := isPath_grid o (parallelStrands (n (p.length + 1)) y)
      (directedStrands q ((List.range' (p.length + 2) q.length).map n))
      (parallelStrands (n p.length) x) (directedStrands p ((List.range p.length).map n))
    have hY := hX 1 (by simp)
    have hX := hX 0 (by simp)
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, Nat.add_zero,
      List.getElem_cons_zero, List.getElem_cons_succ] at hP hX hY hQ
    simp only [cableLayer, hP, hX, hY, hQ]
    convert h using 1
    · simp only [Layer.dom, Piece.dom, bottomSlots, List.map_append]
      rw [directedStrands_append (by simp), directedStrands_append (by simp)]
      simp [directedStrands]
    · simp only [Layer.cod, Piece.cod, topSlots, List.map_append]
      rw [directedStrands_append (by simp), directedStrands_append (by simp)]
      simp [directedStrands]

/-- A turnback between two neighbouring parallels is a directed diagram. -/
theorem exists_isPath_turnback (P Q : List (TangleStrand r)) (x : TangleStrand r) {A B c : ℕ}
    (hc : c ≤ min A B) (h : B = A ∨ B = A + 2 ∨ A = B + 2) :
    ∃ D : List (TangleLayer r), IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim
        (P ++ parallelStrands A x ++ Q) D (P ++ parallelStrands B x ++ Q) ∧
      D.map PlanarPiece.ofLayer = if B = A + 2 then [.cup (P.length + c)]
        else if A = B + 2 then [.cap (P.length + c)] else [] := by
  rcases h with rfl | rfl | rfl
  · exact ⟨[], rfl, by simp⟩
  · obtain ⟨z, hz⟩ := parallelStrands_add_two A x (c := c) (by omega)
    have hL := List.take_append_drop c (parallelStrands A x)
    refine ⟨[(P ++ (parallelStrands A x).take c, .cup z, (parallelStrands A x).drop c ++ Q)],
      ⟨?_, ?_⟩, ?_⟩
    · conv_lhs => rw [← hL]
      simp only [Layer.dom, Piece.dom, Piece.cup, List.append_nil, List.append_assoc]
    · rw [hz]
      simp [Layer.cod, Piece.cod, Piece.cup, IsPath]
    · simp [PlanarPiece.ofLayer, Piece.cup, length_parallelStrands]
      omega
  · obtain ⟨z, hz⟩ := parallelStrands_add_two B x (c := c) (by omega)
    have hL := List.take_append_drop c (parallelStrands B x)
    refine ⟨[(P ++ (parallelStrands B x).take c, .cap z.reverse,
      (parallelStrands B x).drop c ++ Q)], ⟨?_, ?_⟩, ?_⟩
    · rw [hz]
      simp [Layer.dom, Piece.dom, Piece.cap, TangleStrand.reverse]
    · conv_rhs => rw [← hL]
      simp only [IsPath, Layer.cod, Piece.cod, Piece.cap, List.append_nil, List.append_assoc]
    · rw [if_neg (by omega), if_pos rfl]
      simp [PlanarPiece.ofLayer, Piece.cap, length_parallelStrands]
      omega

/-- **A junction is a directed diagram**: its turnbacks join neighbouring parallels, which are
directed oppositely. -/
theorem exists_isPath_junction (a : ℕ) {w : List (TangleStrand r)} {A B : List ℕ}
    (hA : A.length = w.length) (hB : B.length = w.length)
    (h : ∀ z ∈ A.zip B, z.2 = z.1 ∨ z.2 = z.1 + 2 ∨ z.1 = z.2 + 2) :
    ∃ D : List (TangleLayer r), IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim
        (directedStrands w A) D (directedStrands w B) ∧
      D.map PlanarPiece.ofLayer = junctionWord a 0 (w.zip (A.zip B)) := by
  suffices H : ∀ P : List (TangleStrand r), ∃ D : List (TangleLayer r),
      IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim
        (P ++ directedStrands w A) D (P ++ directedStrands w B) ∧
      D.map PlanarPiece.ofLayer = junctionWord a P.length (w.zip (A.zip B)) from H []
  induction w generalizing A B with
  | nil => exact fun P => ⟨[], rfl, rfl⟩
  | cons x w ih =>
    obtain _ | ⟨m, A⟩ := A
    · simp at hA
    obtain _ | ⟨n, B⟩ := B
    · simp at hB
    intro P
    obtain ⟨D, hD, eD⟩ := exists_isPath_turnback P (directedStrands w A) x
      (c := turnbackPlace a x m n) (by unfold turnbackPlace; split <;> omega)
      (h (m, n) List.mem_cons_self)
    obtain ⟨D', hD', eD'⟩ := ih (by simpa using hA) (by simpa using hB)
      (fun z hz => h z (List.mem_cons_of_mem _ hz)) (P ++ parallelStrands n x)
    refine ⟨D ++ D', ?_, ?_⟩
    · exact isPath_append_layers (by simpa [directedStrands] using hD)
        (by simpa [directedStrands] using hD')
    · rw [List.map_append, eD, eD']
      simp [junctionWord, length_parallelStrands]

/-- The cable over a word of strands, numbered from the left. -/
theorem directedStrands_eq_zipIdx {w : List (TangleStrand r)} {A : List ℕ}
    (h : A.length = w.length) :
    directedStrands w A = w.zipIdx.flatMap fun z => parallelStrands (A.getD z.2 0) z.1 := by
  have e : w.zip A = w.zipIdx.map fun z => (z.1, A.getD z.2 0) :=
    List.ext_getElem (by simp [h]) fun i h₁ h₂ => by
      have hA : i < A.length := by simp at h₁; omega
      simp [hA]
  rw [directedStrands, e, List.flatMap_map]

section Tower

variable {u v : List Bool} {ls : List (TangleLayer r)} {base : Option (Fin r) → ℕ} {μ : ℕ × ℕ → ℕ}

variable (u ls base μ) in
/-- The multiplicities of the strands between the stages of a cable tower. -/
def stageMultiplicities (s : ℕ) : List ℕ :=
  if Even s then belowMultiplicities u ls base μ (s / 2) else
    aboveMultiplicities u ls base μ (s / 2)

/-- The multiplicities at a level are those of the components there or two more. -/
theorem forall₂_stageMultiplicities
    (h : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (u.map fun b => (none, b)) ls
      (v.map fun b => (none, b)))
    (hμ : ∀ s σ, segmentAt ls s = some σ → μ s = base σ.strand.1 ∨ μ s = base σ.strand.1 + 2)
    {s : ℕ} (hs : s / 2 ≤ ls.length) :
    List.Forall₂ (fun x A => A = base x.1 ∨ A = base x.1 + 2) (levelWord u ls (s / 2))
      (stageMultiplicities u ls base μ s) := by
  have hslot : ∀ j l, ls[j]? = some l → ∀ s σ, (layerSegments l j)[s]? = some σ →
      μ (j, s) = base σ.strand.1 ∨ μ (j, s) = base σ.strand.1 + 2 := fun j l hl s σ hs =>
    hμ (j, s) σ (by simp [segmentAt, hl, hs])
  have hrow : ∀ w : List (TangleStrand r), List.Forall₂
      (fun x A => A = base x.1 ∨ A = base x.1 + 2) w (w.map fun x => base x.1) := fun w => by
    induction w with
    | nil => exact .nil
    | cons x w ih => exact .cons (.inl rfl) ih
  unfold stageMultiplicities
  generalize s / 2 = j at hs
  split_ifs
  · cases j with
    | zero => exact hrow _
    | succ i =>
      have hl : ls[i]? = some ls[i] := List.getElem?_eq_getElem _
      simp only [belowMultiplicities, levelWord, hl, Option.elim_some]
      exact forall₂_multiplicity _ i _ (hslot i _ hl) _ _ (map_topSlots _ i)
  · cases hl : ls[j]? with
    | none =>
      simp only [aboveMultiplicities, hl, Option.elim_none]
      exact hrow _
    | some l =>
      simp only [aboveMultiplicities, hl, Option.elim_some, (levelWord_eq h).1 j l hl]
      exact forall₂_multiplicity _ j _ (hslot j l hl) _ _ (map_bottomSlots _ j)

/-- A cable tower has two stages for each layer and one more. -/
theorem length_levelTower {a : ℕ} {q : ℕ → ℤ} :
    (levelTower u ls base μ a q).length = 2 * ls.length + 1 := by
  rw [levelTower, List.range_succ, List.flatMap_append, List.length_append,
    length_flatMap_levelStages _ _ _ _ le_rfl, List.flatMap_singleton, levelStages,
    List.getElem?_eq_none le_rfl]
  rfl

/-- **The stages of a cable tower are directed diagrams** between the parallels of the strands at
their ends. -/
theorem exists_isPath_stage
    (h : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (u.map fun b => (none, b)) ls
      (v.map fun b => (none, b)))
    (hμ : ∀ s σ, segmentAt ls s = some σ → μ s = base σ.strand.1 ∨ μ s = base σ.strand.1 + 2)
    (a : ℕ) (q : ℕ → ℤ) {s : ℕ} {x : TowerStage} (hx : (levelTower u ls base μ a q)[s]? = some x) :
    ∃ D : List (TangleLayer r), D.map PlanarPiece.ofLayer = x.word ∧
      IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim
        (directedStrands (levelWord u ls (s / 2)) (stageMultiplicities u ls base μ s)) D
        (directedStrands (levelWord u ls ((s + 1) / 2))
          (stageMultiplicities u ls base μ (s + 1))) := by
  have hs : s < 2 * ls.length + 1 := length_levelTower ▸ (List.getElem?_eq_some_iff.1 hx).1
  have hj : s / 2 ≤ ls.length := by omega
  have e : List.range (ls.length + 1) =
      List.range (s / 2) ++ s / 2 :: List.range' (s / 2 + 1) (ls.length - s / 2) := by
    rw [List.range_eq_range', List.range_eq_range', show ls.length + 1 =
      s / 2 + (ls.length - s / 2 + 1) by omega, ← List.range'_append_1, List.range'_succ,
      Nat.zero_add]
  rw [levelTower, e, List.flatMap_append, List.flatMap_cons, levelStages,
    List.getElem?_append_right (by rw [length_flatMap_levelStages _ _ _ _ hj]; omega),
    length_flatMap_levelStages _ _ _ _ hj] at hx
  have hb := forall₂_stageMultiplicities h hμ hj
  rcases Nat.even_or_odd' s with ⟨j, rfl | rfl⟩
  · have h₀ : 2 * j / 2 = j := by omega
    have h₁ : (2 * j + 1) / 2 = j := by omega
    have ha := forall₂_stageMultiplicities (s := 2 * j + 1) h hμ (by omega)
    rw [h₀, Nat.sub_self] at hx
    obtain rfl := Option.some.inj hx
    rw [h₀] at hb ⊢
    rw [h₁] at ha ⊢
    obtain ⟨D, hD, eD⟩ := exists_isPath_junction a hb.length_eq.symm ha.length_eq.symm
      fun z hz => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
        have hi := List.length_zip ▸ hi
        have hB := (List.forall₂_iff_get.1 hb).2 i (by have := hb.length_eq; omega) (by omega)
        have hA := (List.forall₂_iff_get.1 ha).2 i (by have := hb.length_eq; omega) (by omega)
        simp only [List.get_eq_getElem] at hA hB
        simp only [List.getElem_zip]
        omega
    refine ⟨D, eD.trans ?_, hD⟩
    simp [junctionStage, stageMultiplicities, TowerStage.word, h₀, h₁]
  · have h₀ : (2 * j + 1) / 2 = j := by omega
    have h₁ : (2 * j + 1 + 1) / 2 = j + 1 := by omega
    have hl : ls[j]? = some ls[j] := List.getElem?_eq_getElem (by omega)
    rw [h₀, show 2 * j + 1 - 2 * j = 1 by omega, hl] at hx
    obtain rfl := Option.some.inj hx
    refine ⟨_, rfl, ?_⟩
    have := isPath_cableLayer ls[j] j fun s => μ (j, s)
    rw [h₀, h₁, (levelWord_eq h).1 j _ hl, show levelWord u ls (j + 1) = _ by
      rw [levelWord, hl, Option.elim_some]]
    simpa [stageMultiplicities, h₀, h₁, aboveMultiplicities, belowMultiplicities, hl,
      Nat.even_add_one] using this

end Tower

end FoamCat
