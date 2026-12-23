/-
The lanes of a layer whose strands are replaced by one or two parallels.
-/
import Canon.Lemmas.FoamCategories.Kirby.CableTyping
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.LaneRuns

/-!
# The lanes of a doubled layer

When every strand of a layer is replaced by one or two strands, the layer becomes a block of
layers.  For each segment of the layer and each of its parallels there is a chain of segments in
the block from the parallel at one end of the segment to the parallel at the other end.  These
chains share no segment and together take up the whole block.

## Main definitions

* `FoamCat.laneBlock`: the block of a layer.
* `FoamCat.laneEnd`: the point of a parallel at an end of a segment.
* `FoamCat.IsLaneCover`: the chains of a block, in the order of the parallels from the left.

## Main results

* `FoamCat.exists_isLaneCover`: the chains of a doubled layer.
-/

open Diagram.Layered

namespace FoamCat

variable {r : ℕ} (D : TangleStrand r → List (TangleStrand r))

/-- The layers that replace a layer when every strand `x` becomes `D x`. -/
def laneBlock (l : TangleLayer r) : List (TangleLayer r) :=
  cableLayer (fun s => ((layerSegments l 0)[s]?).elim [] fun σ => D σ.strand) l

/-- The point of the lane `a` at the point `P` below or above the layer `l` between the levels
`j` and `j + 1`, when the block of the layer goes from the level `b` to the level `b'`. -/
def laneEnd (l : TangleLayer r) (j b b' : ℕ) (P : ℕ × ℕ) (a : ℕ) : ℕ × ℕ :=
  if P.1 = j then (b, lanePlace D (l.dom TangleStrand.reverse PEmpty.elim) P.2 a)
  else (b', lanePlace D (l.cod TangleStrand.reverse PEmpty.elim) P.2 a)

/-- The lists `path t a` for the segments `t` of the layer and the parallels `a`, one after the
other. -/
def allLanes (l : TangleLayer r) (path : ℕ → ℕ → List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range (layerSegments l 0).length).flatMap fun t =>
    (List.range (((layerSegments l 0)[t]?).elim [] fun σ => D σ.strand).length).flatMap (path t)

/-- The lists `path t a` are chains in `ls'` of the parallels `a` of the segments `t` of the
layer `l`, the parallels counted from the left and the chains read upwards, and they take up the
block between the levels `b` and `b'` without repetition. -/
structure IsLaneCover (ls' : List (TangleLayer r)) (l : TangleLayer r) (j b b' : ℕ)
    (path : ℕ → ℕ → List (ℕ × ℕ)) : Prop where
  /-- Each list is the chain of its parallel. -/
  joins : ∀ t σ, (layerSegments l j)[t]? = some σ → ∀ a z, (D σ.strand)[a]? = some z →
    ∃ A B, σ = Segment.ofUpward σ.strand A B ∧ Joins ls' z.1 z.2 (path t a)
      (laneEnd D l j b b' A (laneIndex (D σ.strand).length σ.strand.2 a))
      (laneEnd D l j b b' B (laneIndex (D σ.strand).length σ.strand.2 a))
  /-- No segment is taken twice. -/
  nodup : (allLanes D l path).Nodup
  /-- Every segment of the block is taken. -/
  mem_iff : ∀ s, s ∈ allLanes D l path ↔ b ≤ s.1 ∧ s.1 < b' ∧ (segmentAt ls' s).isSome

variable {D}

/-- The segments of all layers of a list. -/
def allSegments (C : List (TangleLayer r)) : List (ℕ × ℕ) :=
  (List.range C.length).flatMap fun k =>
    (List.range ((C[k]?).elim 0 fun l => (layerSegments l 0).length)).map (Prod.mk k)

theorem length_layerSegments (l : TangleLayer r) (j j' : ℕ) :
    (layerSegments l j).length = (layerSegments l j').length := by
  obtain ⟨p, g, q⟩ := l
  rcases g with f | x | x | ⟨x, y, o⟩
  · exact f.elim
  all_goals simp [layerSegments]

theorem mem_allSegments {C : List (TangleLayer r)} {s : ℕ × ℕ} :
    s ∈ allSegments C ↔ s.1 < C.length ∧ (segmentAt C s).isSome := by
  obtain ⟨k, i⟩ := s
  simp only [allSegments, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨k, hk, i, hi, rfl, rfl⟩
    refine ⟨hk, ?_⟩
    simp only [List.getElem?_eq_getElem hk, Option.elim_some] at hi
    simp [segmentAt, List.getElem?_eq_getElem hk,
      (length_layerSegments C[k] k 0).symm ▸ hi]
  · rintro ⟨hk, hi⟩
    refine ⟨k, hk, i, ?_, rfl, rfl⟩
    simpa [segmentAt, List.getElem?_eq_getElem hk, length_layerSegments C[k] k 0] using hi

/-- A cover of a list of layers by lists that are, altogether, its segments. -/
theorem isLaneCover_of_perm {C : List (TangleLayer r)} {l : TangleLayer r} {j K : ℕ}
    {path : ℕ → ℕ → List (ℕ × ℕ)} (hK : K = C.length)
    (hj : ∀ t σ, (layerSegments l j)[t]? = some σ → ∀ a z, (D σ.strand)[a]? = some z →
      ∃ A B, σ = Segment.ofUpward σ.strand A B ∧ Joins C z.1 z.2 (path t a)
        (laneEnd D l j 0 K A (laneIndex (D σ.strand).length σ.strand.2 a))
        (laneEnd D l j 0 K B (laneIndex (D σ.strand).length σ.strand.2 a)))
    (hp : (allLanes D l path).Perm (allSegments C)) (hn : (allSegments C).Nodup) :
    IsLaneCover D C l j 0 K path := by
  subst hK
  exact ⟨hj, hp.nodup_iff.2 hn, fun s => by simp [hp.mem_iff, mem_allSegments]⟩

/-- One or two parallels. -/
def IsDoubling (D : TangleStrand r → List (TangleStrand r)) : Prop :=
  ∀ x, D x.reverse = ((D x).map TangleStrand.reverse).reverse ∧
    ((∃ a, D x = [a]) ∨ ∃ a b, D x = [a, b])

theorem fst_reverse (x : TangleStrand r) : x.reverse.1 = x.1 := rfl

theorem snd_reverse (x : TangleStrand r) : x.reverse.2 = !x.2 := rfl

/-- The lanes of a piece without straight strands, with the words that they join. -/
theorem exists_pieceCover (hD : IsDoubling D) (g : Piece (TangleStrand r) PEmpty.{1}) :
    IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim
        ((g.dom TangleStrand.reverse PEmpty.elim).flatMap D) (laneBlock D ([], g, []))
        ((g.cod TangleStrand.reverse PEmpty.elim).flatMap D) ∧
      laneBlock D ([], g, []) ≠ [] ∧
      ∃ path, IsLaneCover D (laneBlock D ([], g, [])) ([], g, []) 0 0
        (laneBlock D ([], g, [])).length path := by
  rcases g with f | x | x | ⟨x, y, o⟩
  · exact f.elim
  · have hr := (hD x).1
    rcases (hD x).2 with ⟨a, ha⟩ | ⟨a, b, ha⟩
    · have hC : laneBlock D ([], .inr (.inl x), []) = [([], .cap a, [])] := by
        simp [laneBlock, cableLayer, layerSegments, strand_ofUpward, ha]
      rw [hC]
      refine ⟨?_, by simp, fun _ _ => [(0, 0)], isLaneCover_of_perm rfl ?_ ?_ ?_⟩
      · simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cap, hr, ha]
      · intro t σ ht i z hz
        obtain ⟨rfl, rfl⟩ : t = 0 ∧ σ = Segment.ofUpward x (0, 1) (0, 0) := by
          rcases t with _ | t <;> simp [layerSegments] at ht
          exact ⟨rfl, ht.symm⟩
        simp only [strand_ofUpward] at hz ⊢
        rw [ha] at hz
        obtain ⟨rfl, rfl⟩ : i = 0 ∧ a = z := by
          rcases i with _ | i <;> simp at hz
          exact ⟨rfl, hz⟩
        refine ⟨(0, 1), (0, 0), rfl, ?_⟩
        simpa [laneEnd, Layer.dom, Piece.dom, lanePlace, flatPlace, hr, ha, laneIndex,
          snd_reverse] using Joins.ofUpward (ls := [([], .cap a, [])]) (s := (0, 0))
            (A := (0, 1)) (B := (0, 0)) (x := a) rfl
      · simp [allLanes, allSegments, layerSegments, strand_ofUpward, ha, Piece.cap]
      · simp [allSegments, layerSegments, Piece.cap]
    · let C : List (TangleLayer r) := [([b.reverse], .cap a, [b]), ([], .cap b, [])]
      have hC : laneBlock D ([], .inr (.inl x), []) = C := by
        simp [C, laneBlock, cableLayer, layerSegments, strand_ofUpward, ha]
      rw [hC]
      refine ⟨?_, by simp [C], fun _ i => if i = 0 then [(0, 1)] else [(0, 2), (1, 0), (0, 0)],
        isLaneCover_of_perm rfl ?_ ?_ ?_⟩
      · simp [C, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cap, hr, ha]
      · intro t σ ht i z hz
        obtain ⟨rfl, rfl⟩ : t = 0 ∧ σ = Segment.ofUpward x (0, 1) (0, 0) := by
          rcases t with _ | t <;> simp [layerSegments] at ht
          exact ⟨rfl, ht.symm⟩
        simp only [strand_ofUpward] at hz ⊢
        rw [ha] at hz
        refine ⟨(0, 1), (0, 0), rfl, ?_⟩
        rcases i with _ | _ | i <;> simp at hz
        · subst hz
          have h := Joins.ofUpward (ls := C) (s := (0, 1)) (A := (0, 2)) (B := (0, 1)) (x := a) rfl
          cases hx : x.2 <;> simpa [laneEnd, Layer.dom, Piece.dom, lanePlace, flatPlace, hr, ha,
            laneIndex, snd_reverse, hx] using h
        · subst hz
          have h := ((Joins.ofUpward (ls := C) (s := (0, 2)) (A := (0, 3)) (B := (1, 1))
            (x := b) rfl).append (Joins.ofUpward (ls := C) (s := (1, 0)) (A := (1, 1))
            (B := (1, 0)) (x := b) rfl)).append (by
              simpa [fst_reverse, snd_reverse] using Joins.ofUpward' (ls := C) (s := (0, 0))
                (A := (0, 0)) (B := (1, 0)) (x := b.reverse) rfl)
          cases hx : x.2 <;> simpa [laneEnd, Layer.dom, Piece.dom, lanePlace, flatPlace, hr, ha,
            laneIndex, snd_reverse, hx] using h
      · simp [C, allLanes, allSegments, layerSegments, strand_ofUpward, ha, Piece.cap,
          List.range_succ]
        decide
      · simp [C, allSegments, layerSegments, Piece.cap, List.range_succ]
  · have hr := (hD x).1
    rcases (hD x).2 with ⟨a, ha⟩ | ⟨a, b, ha⟩
    · have hC : laneBlock D ([], .inr (.inr (.inl x)), []) = [([], .cup a, [])] := by
        simp [laneBlock, cableLayer, layerSegments, strand_ofUpward, ha]
      rw [hC]
      refine ⟨?_, by simp, fun _ _ => [(0, 0)], isLaneCover_of_perm rfl ?_ ?_ ?_⟩
      · simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cup, hr, ha]
      · intro t σ ht i z hz
        obtain ⟨rfl, rfl⟩ : t = 0 ∧ σ = Segment.ofUpward x (1, 1) (1, 0) := by
          rcases t with _ | t <;> simp [layerSegments] at ht
          exact ⟨rfl, ht.symm⟩
        simp only [strand_ofUpward] at hz ⊢
        rw [ha] at hz
        obtain ⟨rfl, rfl⟩ : i = 0 ∧ a = z := by
          rcases i with _ | i <;> simp at hz
          exact ⟨rfl, hz⟩
        refine ⟨(1, 1), (1, 0), rfl, ?_⟩
        simpa [laneEnd, Layer.cod, Piece.cod, lanePlace, flatPlace, hr, ha, laneIndex,
          snd_reverse] using Joins.ofUpward (ls := [([], .cup a, [])]) (s := (0, 0))
            (A := (1, 1)) (B := (1, 0)) (x := a) rfl
      · simp [allLanes, allSegments, layerSegments, strand_ofUpward, ha, Piece.cup]
      · simp [allSegments, layerSegments, Piece.cup]
    · let C : List (TangleLayer r) := [([], .cup a, []), ([a], .cup b, [a.reverse])]
      have hC : laneBlock D ([], .inr (.inr (.inl x)), []) = C := by
        simp [C, laneBlock, cableLayer, layerSegments, strand_ofUpward, ha]
      rw [hC]
      refine ⟨?_, by simp [C], fun _ i => if i = 0 then [(1, 2), (0, 0), (1, 0)] else [(1, 1)],
        isLaneCover_of_perm rfl ?_ ?_ ?_⟩
      · simp [C, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cup, hr, ha]
      · intro t σ ht i z hz
        obtain ⟨rfl, rfl⟩ : t = 0 ∧ σ = Segment.ofUpward x (1, 1) (1, 0) := by
          rcases t with _ | t <;> simp [layerSegments] at ht
          exact ⟨rfl, ht.symm⟩
        simp only [strand_ofUpward] at hz ⊢
        rw [ha] at hz
        refine ⟨(1, 1), (1, 0), rfl, ?_⟩
        rcases i with _ | _ | i <;> simp at hz
        · subst hz
          have h₀ : Joins C a.1 a.2 [(1, 2)] (2, 3) (1, 1) := by
            simpa [fst_reverse, snd_reverse] using Joins.ofUpward' (ls := C) (s := (1, 2))
              (A := (1, 1)) (B := (2, 3)) (x := a.reverse) rfl
          have h := (h₀.append (Joins.ofUpward (ls := C) (s := (0, 0)) (A := (1, 1))
            (B := (1, 0)) (x := a) rfl)).append (Joins.ofUpward (ls := C) (s := (1, 0))
              (A := (1, 0)) (B := (2, 0)) (x := a) rfl)
          cases hx : x.2 <;> simpa [C, laneEnd, Layer.cod, Piece.cod, lanePlace, flatPlace, hr, ha,
            laneIndex, snd_reverse, hx] using h
        · subst hz
          have h := Joins.ofUpward (ls := C) (s := (1, 1)) (A := (2, 2)) (B := (2, 1)) (x := b) rfl
          cases hx : x.2 <;> simpa [C, laneEnd, Layer.cod, Piece.cod, lanePlace, flatPlace, hr, ha,
            laneIndex, snd_reverse, hx] using h
      · simp [C, allLanes, allSegments, layerSegments, strand_ofUpward, ha, Piece.cup,
          List.range_succ]
        decide
      · simp [C, allSegments, layerSegments, Piece.cup, List.range_succ]
  · rcases (hD x).2 with ⟨a, ha⟩ | ⟨a, b, ha⟩ <;> rcases (hD y).2 with ⟨u, hu⟩ | ⟨u, v, hu⟩
    · let C : List (TangleLayer r) := [([], .cross a u o, [])]
      have hC : laneBlock D ([], .inr (.inr (.inr (x, y, o))), []) = C := by
        simp [C, laneBlock, cableLayer, layerSegments, strand_ofUpward, ha, hu, Layer.pass,
          Layer.whisker]
      rw [hC]
      refine ⟨?_, by simp [C],
        fun t _ => if t = 0 then [(0, 0)] else [(0, 1)],
        isLaneCover_of_perm rfl ?_ ?_ ?_⟩
      · simp [C, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cross, ha, hu]
      · intro t σ ht i z hz
        rcases t with _ | _ | t <;> simp [layerSegments] at ht <;> subst ht <;>
          simp only [strand_ofUpward] at hz ⊢
        · rw [ha] at hz
          refine ⟨(0, 0), (1, 1), rfl, ?_⟩
          rcases i with _ | i <;> simp at hz
          subst hz
          have h := (Joins.ofUpward (ls := C) (s := (0, 0)) (A := (0, 0)) (B := (1, 1))
              (x := a) rfl)
          cases hd : x.2 <;> simpa [C, laneEnd, Layer.dom, Layer.cod, Piece.dom, Piece.cod,
            lanePlace, flatPlace, ha, hu, laneIndex, hd] using h
        · rw [hu] at hz
          refine ⟨(0, 1), (1, 0), rfl, ?_⟩
          rcases i with _ | i <;> simp at hz
          subst hz
          have h := (Joins.ofUpward (ls := C) (s := (0, 1)) (A := (0, 1)) (B := (1, 0))
              (x := u) rfl)
          cases hd : y.2 <;> simpa [C, laneEnd, Layer.dom, Layer.cod, Piece.dom, Piece.cod,
            lanePlace, flatPlace, ha, hu, laneIndex, hd] using h
      · simp [C, allLanes, allSegments, layerSegments, strand_ofUpward, ha, hu, Piece.cross,
          List.range_succ]
      · simp [C, allSegments, layerSegments, Piece.cross, List.range_succ]
    · let C : List (TangleLayer r) :=
        [([], .cross a u o, [v]), ([u], .cross a v o, [])]
      have hC : laneBlock D ([], .inr (.inr (.inr (x, y, o))), []) = C := by
        simp [C, laneBlock, cableLayer, layerSegments, strand_ofUpward, ha, hu, Layer.pass,
          Layer.whisker]
      rw [hC]
      refine ⟨?_, by simp [C],
        fun t i => if t = 0 then [(0, 0), (1, 1)]
          else if i = 0 then [(0, 1), (1, 0)] else [(0, 2), (1, 2)],
        isLaneCover_of_perm rfl ?_ ?_ ?_⟩
      · simp [C, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cross, ha, hu]
      · intro t σ ht i z hz
        rcases t with _ | _ | t <;> simp [layerSegments] at ht <;> subst ht <;>
          simp only [strand_ofUpward] at hz ⊢
        · rw [ha] at hz
          refine ⟨(0, 0), (1, 1), rfl, ?_⟩
          rcases i with _ | i <;> simp at hz
          subst hz
          have h := ((Joins.ofUpward (ls := C) (s := (0, 0)) (A := (0, 0)) (B := (1, 1))
              (x := a) rfl).append
            (Joins.ofUpward (ls := C) (s := (1, 1)) (A := (1, 1)) (B := (2, 2)) (x := a) rfl))
          cases hd : x.2 <;> simpa [C, laneEnd, Layer.dom, Layer.cod, Piece.dom, Piece.cod,
            lanePlace, flatPlace, ha, hu, laneIndex, hd] using h
        · rw [hu] at hz
          refine ⟨(0, 1), (1, 0), rfl, ?_⟩
          rcases i with _ | _ | i <;> simp at hz
          · subst hz
            have h := ((Joins.ofUpward (ls := C) (s := (0, 1)) (A := (0, 1)) (B := (1, 0))
                (x := u) rfl).append
              (Joins.ofUpward (ls := C) (s := (1, 0)) (A := (1, 0)) (B := (2, 0)) (x := u) rfl))
            cases hd : y.2 <;> simpa [C, laneEnd, Layer.dom, Layer.cod, Piece.dom, Piece.cod,
              lanePlace, flatPlace, ha, hu, laneIndex, hd] using h
          · subst hz
            have h := ((Joins.ofUpward (ls := C) (s := (0, 2)) (A := (0, 2)) (B := (1, 2))
                (x := v) rfl).append
              (Joins.ofUpward (ls := C) (s := (1, 2)) (A := (1, 2)) (B := (2, 1)) (x := v) rfl))
            cases hd : y.2 <;> simpa [C, laneEnd, Layer.dom, Layer.cod, Piece.dom, Piece.cod,
              lanePlace, flatPlace, ha, hu, laneIndex, hd] using h
      · simp [C, allLanes, allSegments, layerSegments, strand_ofUpward, ha, hu, Piece.cross,
          List.range_succ]
        decide
      · simp [C, allSegments, layerSegments, Piece.cross, List.range_succ]
    · let C : List (TangleLayer r) :=
        [([a], .cross b u o, []), ([], .cross a u o, [b])]
      have hC : laneBlock D ([], .inr (.inr (.inr (x, y, o))), []) = C := by
        simp [C, laneBlock, cableLayer, layerSegments, strand_ofUpward, ha, hu, Layer.pass,
          Layer.whisker]
      rw [hC]
      refine ⟨?_, by simp [C],
        fun t i => if t = 0 then if i = 0 then [(0, 0), (1, 0)] else [(0, 1), (1, 2)]
          else [(0, 2), (1, 1)],
        isLaneCover_of_perm rfl ?_ ?_ ?_⟩
      · simp [C, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cross, ha, hu]
      · intro t σ ht i z hz
        rcases t with _ | _ | t <;> simp [layerSegments] at ht <;> subst ht <;>
          simp only [strand_ofUpward] at hz ⊢
        · rw [ha] at hz
          refine ⟨(0, 0), (1, 1), rfl, ?_⟩
          rcases i with _ | _ | i <;> simp at hz
          · subst hz
            have h := ((Joins.ofUpward (ls := C) (s := (0, 0)) (A := (0, 0)) (B := (1, 0))
                (x := a) rfl).append
              (Joins.ofUpward (ls := C) (s := (1, 0)) (A := (1, 0)) (B := (2, 1)) (x := a) rfl))
            cases hd : x.2 <;> simpa [C, laneEnd, Layer.dom, Layer.cod, Piece.dom, Piece.cod,
              lanePlace, flatPlace, ha, hu, laneIndex, hd] using h
          · subst hz
            have h := ((Joins.ofUpward (ls := C) (s := (0, 1)) (A := (0, 1)) (B := (1, 2))
                (x := b) rfl).append
              (Joins.ofUpward (ls := C) (s := (1, 2)) (A := (1, 2)) (B := (2, 2)) (x := b) rfl))
            cases hd : x.2 <;> simpa [C, laneEnd, Layer.dom, Layer.cod, Piece.dom, Piece.cod,
              lanePlace, flatPlace, ha, hu, laneIndex, hd] using h
        · rw [hu] at hz
          refine ⟨(0, 1), (1, 0), rfl, ?_⟩
          rcases i with _ | i <;> simp at hz
          subst hz
          have h := ((Joins.ofUpward (ls := C) (s := (0, 2)) (A := (0, 2)) (B := (1, 1))
              (x := u) rfl).append
            (Joins.ofUpward (ls := C) (s := (1, 1)) (A := (1, 1)) (B := (2, 0)) (x := u) rfl))
          cases hd : y.2 <;> simpa [C, laneEnd, Layer.dom, Layer.cod, Piece.dom, Piece.cod,
            lanePlace, flatPlace, ha, hu, laneIndex, hd] using h
      · simp [C, allLanes, allSegments, layerSegments, strand_ofUpward, ha, hu, Piece.cross,
          List.range_succ]
        decide
      · simp [C, allSegments, layerSegments, Piece.cross, List.range_succ]
    · let C : List (TangleLayer r) :=
        [([a], .cross b u o, [v]), ([a, u], .cross b v o, []),
          ([], .cross a u o, [v, b]), ([u], .cross a v o, [b])]
      have hC : laneBlock D ([], .inr (.inr (.inr (x, y, o))), []) = C := by
        simp [C, laneBlock, cableLayer, layerSegments, strand_ofUpward, ha, hu, Layer.pass,
          Layer.whisker]
      rw [hC]
      refine ⟨?_, by simp [C],
        fun t i => if t = 0 then if i = 0 then [(0, 0), (1, 0), (2, 0), (3, 1)]
          else [(0, 1), (1, 2), (2, 3), (3, 3)]
          else if i = 0 then [(0, 2), (1, 1), (2, 1), (3, 0)] else [(0, 3), (1, 3), (2, 2), (3, 2)],
        isLaneCover_of_perm rfl ?_ ?_ ?_⟩
      · simp [C, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cross, ha, hu]
      · intro t σ ht i z hz
        rcases t with _ | _ | t <;> simp [layerSegments] at ht <;> subst ht <;>
          simp only [strand_ofUpward] at hz ⊢
        · rw [ha] at hz
          refine ⟨(0, 0), (1, 1), rfl, ?_⟩
          rcases i with _ | _ | i <;> simp at hz
          · subst hz
            have h := ((((Joins.ofUpward (ls := C) (s := (0, 0)) (A := (0, 0)) (B := (1, 0))
                (x := a) rfl).append
              (Joins.ofUpward (ls := C) (s := (1, 0)) (A := (1, 0)) (B := (2, 0))
                  (x := a) rfl)).append
              (Joins.ofUpward (ls := C) (s := (2, 0)) (A := (2, 0)) (B := (3, 1))
                  (x := a) rfl)).append
              (Joins.ofUpward (ls := C) (s := (3, 1)) (A := (3, 1)) (B := (4, 2)) (x := a) rfl))
            cases hd : x.2 <;> simpa [C, laneEnd, Layer.dom, Layer.cod, Piece.dom, Piece.cod,
              lanePlace, flatPlace, ha, hu, laneIndex, hd] using h
          · subst hz
            have h := ((((Joins.ofUpward (ls := C) (s := (0, 1)) (A := (0, 1)) (B := (1, 2))
                (x := b) rfl).append
              (Joins.ofUpward (ls := C) (s := (1, 2)) (A := (1, 2)) (B := (2, 3))
                  (x := b) rfl)).append
              (Joins.ofUpward (ls := C) (s := (2, 3)) (A := (2, 3)) (B := (3, 3))
                  (x := b) rfl)).append
              (Joins.ofUpward (ls := C) (s := (3, 3)) (A := (3, 3)) (B := (4, 3)) (x := b) rfl))
            cases hd : x.2 <;> simpa [C, laneEnd, Layer.dom, Layer.cod, Piece.dom, Piece.cod,
              lanePlace, flatPlace, ha, hu, laneIndex, hd] using h
        · rw [hu] at hz
          refine ⟨(0, 1), (1, 0), rfl, ?_⟩
          rcases i with _ | _ | i <;> simp at hz
          · subst hz
            have h := ((((Joins.ofUpward (ls := C) (s := (0, 2)) (A := (0, 2)) (B := (1, 1))
                (x := u) rfl).append
              (Joins.ofUpward (ls := C) (s := (1, 1)) (A := (1, 1)) (B := (2, 1))
                  (x := u) rfl)).append
              (Joins.ofUpward (ls := C) (s := (2, 1)) (A := (2, 1)) (B := (3, 0))
                  (x := u) rfl)).append
              (Joins.ofUpward (ls := C) (s := (3, 0)) (A := (3, 0)) (B := (4, 0)) (x := u) rfl))
            cases hd : y.2 <;> simpa [C, laneEnd, Layer.dom, Layer.cod, Piece.dom, Piece.cod,
              lanePlace, flatPlace, ha, hu, laneIndex, hd] using h
          · subst hz
            have h := ((((Joins.ofUpward (ls := C) (s := (0, 3)) (A := (0, 3)) (B := (1, 3))
                (x := v) rfl).append
              (Joins.ofUpward (ls := C) (s := (1, 3)) (A := (1, 3)) (B := (2, 2))
                  (x := v) rfl)).append
              (Joins.ofUpward (ls := C) (s := (2, 2)) (A := (2, 2)) (B := (3, 2))
                  (x := v) rfl)).append
              (Joins.ofUpward (ls := C) (s := (3, 2)) (A := (3, 2)) (B := (4, 1)) (x := v) rfl))
            cases hd : y.2 <;> simpa [C, laneEnd, Layer.dom, Layer.cod, Piece.dom, Piece.cod,
              lanePlace, flatPlace, ha, hu, laneIndex, hd] using h
      · simp [C, allLanes, allSegments, layerSegments, strand_ofUpward, ha, hu, Piece.cross,
          List.range_succ]
        decide
      · simp [C, allSegments, layerSegments, Piece.cross, List.range_succ]

/-- **The block of a layer** is that of its piece among straight strands. -/
theorem laneBlock_eq (pw qw : List (TangleStrand r)) (g : Piece (TangleStrand r) PEmpty.{1}) :
    laneBlock D (pw, g, qw) =
      (laneBlock D ([], g, [])).map (Layer.whisker (pw.flatMap D) (qw.flatMap D)) := by
  have hfun : ∀ l : TangleLayer r,
      (fun s : ℕ => ((layerSegments l 0)[s]?).elim [] fun σ : Segment r => D σ.strand) =
        fun s : ℕ => (((layerSegments l 0).map Segment.strand)[s]?).elim [] D :=
    fun l => funext fun s => by
    rw [List.getElem?_map]; cases (layerSegments l 0)[s]? <;> rfl
  simp only [laneBlock, hfun]
  generalize he : (fun s : ℕ =>
    (((layerSegments (pw, g, qw) 0).map Segment.strand)[s]?).elim [] D) = e
  generalize he₀ : (fun s : ℕ =>
    (((layerSegments ([], g, []) 0).map Segment.strand)[s]?).elim [] D) = e₀
  replace he : ∀ s, e s = (((layerSegments (pw, g, qw) 0).map Segment.strand)[s]?).elim [] D :=
    fun s => (congrFun he s).symm
  replace he₀ : ∀ s, e₀ s = (((layerSegments ([], g, []) 0).map Segment.strand)[s]?).elim [] D :=
    fun s => (congrFun he₀ s).symm
  have hP : (List.range pw.length).flatMap e = pw.flatMap D := by
    rw [List.flatMap_def, List.flatMap_def]
    refine congrArg List.flatten (List.ext_getElem (by simp) fun i h h' => ?_)
    simp at h
    simp [he, map_strand_layerSegments, List.getElem?_append, h]
  have hQ : ∀ mid : List (TangleStrand r),
      (layerSegments (pw, g, qw) 0).map Segment.strand = pw ++ mid ++ qw →
      (List.range qw.length).flatMap (fun i => e (pw.length + mid.length + i)) = qw.flatMap D := by
    intro mid hmid
    rw [List.flatMap_def, List.flatMap_def]
    refine congrArg List.flatten (List.ext_getElem (by simp) fun i h h' => ?_)
    simp only [List.length_map, List.length_range] at h
    rw [List.getElem_map, List.getElem_map, List.getElem_range, he, hmid,
      ← List.length_append, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem h, Option.elim_some]
  have hS := map_strand_layerSegments (pw, g, qw) 0
  rcases g with f | x | x | ⟨x, y, o⟩
  · exact f.elim
  all_goals
    have hQ' := hQ _ hS
    simp only [List.length_cons, List.length_nil, Nat.zero_add] at hQ'
    simp only [cableLayer, hP, hQ', List.length_nil, List.range_zero, List.flatMap_nil,
      List.nil_append, List.append_nil, Nat.zero_add]
    simp [he, he₀, map_strand_layerSegments, map_mapIdx, Layer.whisker, List.map_flatten,
      List.map_reverse, List.append_assoc, Function.comp_def]
  refine congrArg (fun F => (List.mapIdx F (D x)).reverse.flatten) (funext fun j => funext fun z =>
    List.map_congr_left fun L _ => ?_)
  simp [Layer.whisker]

/-- The straight strands of a block join the two levels, layer by layer. -/
theorem joins_straight {ls' : List (TangleLayer r)} (P Q : List (TangleStrand r)) :
    ∀ (C : List (TangleLayer r)), C ≠ [] → ∀ (a c : List (TangleStrand r)) (b : ℕ),
      IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim a C c →
      (∀ k < C.length, ls'[b + k]? = (C[k]?).map (Layer.whisker P Q)) →
      (∀ i z, P[i]? = some z → Joins ls' z.1 z.2
        ((List.range C.length).map fun k => (b + k, i)) (b, i) (b + C.length, i)) ∧
      ∀ i z, Q[i]? = some z → Joins ls' z.1 z.2
        ((List.range C.length).map fun k =>
          (b + k, P.length + ((C[k]?).elim 0 fun l => (layerSegments l 0).length) + i))
        (b, P.length + a.length + i) (b + C.length, P.length + c.length + i)
  | [], h => absurd rfl h
  | l :: C, _ => by
    intro a c b hp hb
    obtain ⟨rfl, hp⟩ := hp
    have h0 : ls'[b]? = some (l.whisker P Q) := by simpa using hb 0 (by simp)
    have hseg : ∀ n, segmentAt ls' (b, n) = (layerSegments (l.whisker P Q) (b + 0))[n]? :=
      fun n => by
      simp [segmentAt, h0]
    have hl : (layerSegments l 0).length = (layerSegments l 0).length := rfl
    have first : (∀ i z, P[i]? = some z → Joins ls' z.1 z.2 [(b, i)] (b, i) (b + 1, i)) ∧
        ∀ i z, Q[i]? = some z → Joins ls' z.1 z.2
          [(b, P.length + (layerSegments l 0).length + i)]
          (b, P.length + (l.dom TangleStrand.reverse PEmpty.elim).length + i)
          (b + 1, P.length + (l.cod TangleStrand.reverse PEmpty.elim).length + i) := by
      refine ⟨fun i z h => ?_, fun i z h => ?_⟩ <;>
        refine Joins.ofUpward ?_ <;> rw [hseg, layerSegments_whisker]
      · obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
        simp [List.getElem?_append, hi]
      · obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
        simp [List.getElem?_append, List.getElem?_eq_getElem hi, Nat.add_assoc]
    rcases C with _ | ⟨l', C⟩
    · obtain rfl : l.cod TangleStrand.reverse PEmpty.elim = c := hp
      exact ⟨fun i z h => by simpa using first.1 i z h, fun i z h => by simpa using first.2 i z h⟩
    · have ih := joins_straight P Q (l' :: C) (by simp) _ c (b + 1) hp fun k hk => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb (k + 1) (by simpa using hk)
      refine ⟨fun i z h => ?_, fun i z h => ?_⟩
      · have := (first.1 i z h).append (ih.1 i z h)
        simpa [List.range_succ_eq_map, Function.comp_def, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm] using this
      · have := (first.2 i z h).append (ih.2 i z h)
        simpa [List.range_succ_eq_map, Function.comp_def, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm] using this

/-- The ends of the segments of a piece lie on its two words. -/
theorem pieceEnd_bound {g : Piece (TangleStrand r) PEmpty.{1}} {t : ℕ} {x : TangleStrand r}
    {A B : ℕ × ℕ}
    (h : (layerSegments ([], g, []) 0)[t]? = some (Segment.ofUpward x A B)) :
    ∀ P, P = A ∨ P = B → (P.1 = 0 ∧ P.2 < (g.dom TangleStrand.reverse PEmpty.elim).length) ∨
      (P.1 = 1 ∧ P.2 < (g.cod TangleStrand.reverse PEmpty.elim).length) := by
  intro P hP
  rcases g with f | y | y | ⟨y, z, o⟩
  · exact f.elim
  all_goals
    rcases t with _ | _ | t <;> simp [layerSegments, Segment.ofUpward] at h
    all_goals
      split_ifs at h <;> simp only [Prod.mk.injEq] at h <;>
        rcases hP with rfl | rfl <;> obtain ⟨-, rfl, rfl⟩ := h <;> simp [Piece.dom, Piece.cod]

/-- A family of columns, one for each place. -/
theorem nodup_columns {b K N : ℕ} {off : ℕ → ℕ} :
    ((List.range N).flatMap fun n => (List.range K).map fun k => (b + k, off k + n)).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun n _ => List.nodup_range.map fun k k' e => by
    simpa using congrArg Prod.fst e, List.nodup_range.imp fun {n n'} hne => ?_⟩
  intro s hs hs'
  simp only [List.mem_map, List.mem_range] at hs hs'
  obtain ⟨k, -, rfl⟩ := hs
  obtain ⟨k', -, e⟩ := hs'
  simp only [Prod.mk.injEq] at e
  obtain rfl : k' = k := by omega
  omega

/-- The columns of the places of a word, taken letter by letter. -/
theorem flatMap_columns (w : List (TangleStrand r)) (col : ℕ → List (ℕ × ℕ)) :
    ((List.range w.length).flatMap fun t =>
        (List.range ((w[t]?).elim 0 fun x => (D x).length)).flatMap fun a =>
          col (flatPlace D w t a)) =
      (List.range (w.flatMap D).length).flatMap col := by
  rw [← flatMap_flatPlace, List.flatMap_assoc]
  simp [List.flatMap_map]

/-- **The lanes of a doubled layer.** -/
theorem exists_isLaneCover (hD : IsDoubling D) (l : TangleLayer r) (j b : ℕ)
    {ls' : List (TangleLayer r)}
    (hblock : ∀ k < (laneBlock D l).length, ls'[b + k]? = (laneBlock D l)[k]?) :
    0 < (laneBlock D l).length ∧
      ∃ path, IsLaneCover D ls' l j b (b + (laneBlock D l).length) path := by
  obtain ⟨pw, g, qw⟩ := l
  obtain ⟨hp, hne, p₀, h₀⟩ := exists_pieceCover hD g
  rw [laneBlock_eq] at hblock ⊢
  generalize laneBlock D ([], g, []) = C at *
  rw [List.length_map] at hblock ⊢
  refine ⟨List.length_pos_iff.2 hne, ?_⟩
  have hb : ∀ k < C.length,
      ls'[b + k]? = (C[k]?).map (Layer.whisker (pw.flatMap D) (qw.flatMap D)) := fun k hk => by
    rw [hblock k hk, List.getElem?_map]
  obtain ⟨hleft, hright⟩ := joins_straight (pw.flatMap D) (qw.flatMap D) C hne _ _ b hp hb
  let P := pw.flatMap D
  let M := (layerSegments (([], g, []) : TangleLayer r) 0).length
  let cnt : ℕ → ℕ := fun k => (C[k]?).elim 0 fun l => (layerSegments l 0).length
  let sh : ℕ × ℕ → ℕ × ℕ := fun s => (b + s.1, P.length + s.2)
  let path : ℕ → ℕ → List (ℕ × ℕ) := fun t a =>
    if t < pw.length then (List.range C.length).map fun k => (b + k, flatPlace D pw t a)
    else if t < pw.length + M then (p₀ (t - pw.length) a).map sh
    else (List.range C.length).map fun k =>
      (b + k, P.length + cnt k + flatPlace D qw (t - (pw.length + M)) a)
  refine ⟨path, ?_⟩
  have hl : ((pw, g, qw) : TangleLayer r) = Layer.whisker pw qw ([], g, []) := by
    simp [Layer.whisker]
  have hsegs : layerSegments (pw, g, qw) j =
      pw.mapIdx (fun i x => .ofUpward x (j, i) (j + 1, i)) ++
        (layerSegments ([], g, []) 0).map (shiftSegment j pw.length) ++
      qw.mapIdx fun i x => .ofUpward x
        (j, pw.length + (g.dom TangleStrand.reverse PEmpty.elim).length + i)
        (j + 1, pw.length + (g.cod TangleStrand.reverse PEmpty.elim).length + i) := by
    have h := layerSegments_whisker pw qw ([], g, []) j 0
    simp only [Nat.add_zero, ← hl] at h
    simpa [Layer.dom, Layer.cod] using h
  have hlen : (layerSegments (pw, g, qw) 0).length = pw.length + M + qw.length := by
    rw [length_layerSegments _ 0 j, hsegs]
    simp [M, Nat.add_assoc]
  have hmap : ∀ s σ, segmentAt C s = some σ →
      segmentAt ls' (sh s) = some ⟨σ.1, sh σ.tail, sh σ.head⟩ := by
    intro s σ hs
    obtain ⟨lk, hlk, hσ⟩ := Option.bind_eq_some_iff.1 hs
    obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.1 hlk
    simp only [segmentAt, sh, hb _ hk, hlk, Option.map_some, Option.bind_some]
    rw [layerSegments_whisker]
    obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.1 hσ
    simp [P, List.getElem?_append, hn, shiftSegment]
  refine ⟨fun t σ ht a z hz => ?_, ?_, ?_⟩
  · rw [hsegs] at ht
    obtain ⟨hts, -⟩ := List.getElem?_eq_some_iff.1 ht
    simp only [List.length_append, List.length_mapIdx, List.length_map] at hts
    have ha : a < (D σ.strand).length := (List.getElem?_eq_some_iff.1 hz).1
    by_cases hL : t < pw.length
    · simp [List.getElem?_append, hL] at ht
      subst ht
      simp only [strand_ofUpward] at hz ha ⊢
      refine ⟨(j, t), (j + 1, t), rfl, ?_⟩
      have e : path t a = (List.range C.length).map fun k => (b + k, flatPlace D pw t a) := by
        simp [path, hL]
      rw [e]
      have hg : (pw.flatMap D)[flatPlace D pw t a]? = some z :=
        (getElem?_flatMap_flatPlace (List.getElem?_eq_getElem hL) ha).trans hz
      simpa [laneEnd, Layer.dom, Layer.cod, lanePlace_append_left hL, List.append_assoc,
        lanePlace_eq (List.getElem?_eq_getElem hL), laneIndex_laneIndex _ ha] using hleft _ z hg
    by_cases hM : t < pw.length + M
    · have ht₀ : ∃ σ₀, (layerSegments ([], g, []) 0)[t - pw.length]? = some σ₀ ∧
          σ = shiftSegment j pw.length σ₀ := by
        simp [List.getElem?_append, hL, M] at ht hM
        simp [show t - pw.length < (layerSegments (([], g, []) : TangleLayer r) 0).length by
          omega] at ht
        exact ⟨_, List.getElem?_eq_getElem (by omega), ht.symm⟩
      obtain ⟨σ₀, h₀', rfl⟩ := ht₀
      obtain ⟨A, B, eσ, hj⟩ := h₀.joins _ _ h₀' a z (by simpa [shiftSegment] using hz)
      have hAB := pieceEnd_bound (eσ ▸ h₀')
      refine ⟨(j + A.1, pw.length + A.2), (j + B.1, pw.length + B.2), ?_, ?_⟩
      · conv_lhs => rw [eσ, shiftSegment_ofUpward]
        rfl
      have e : path t a = (p₀ (t - pw.length) a).map sh := by simp [path, hL, hM]
      rw [e]
      have hend : ∀ Q : ℕ × ℕ, Q = A ∨ Q = B → ∀ i,
          laneEnd D (pw, g, qw) j b (b + C.length) (j + Q.1, pw.length + Q.2) i =
            sh (laneEnd D ([], g, []) 0 0 C.length Q i) := by
        intro Q hQ i
        rcases hAB Q hQ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          simp [laneEnd, sh, P, Layer.dom, Layer.cod, h1, List.append_assoc,
            lanePlace_append_right (v := pw) (show Q.2 < (_ ++ qw).length by
              simp only [List.length_append]; exact Nat.lt_add_right _ h2),
            lanePlace_append_left h2]
      rw [hend A (.inl rfl), hend B (.inr rfl)]
      exact hj.map hmap
    · obtain ⟨i, rfl⟩ : ∃ i, t = pw.length + M + i := ⟨t - (pw.length + M), by omega⟩
      have hi : i < qw.length := by omega
      rw [List.getElem?_append_right (by simp [M]), List.getElem?_mapIdx] at ht
      simp [M, List.getElem?_eq_getElem hi] at ht
      subst ht
      simp only [strand_ofUpward] at hz ha ⊢
      refine ⟨_, _, rfl, ?_⟩
      have e : path (pw.length + M + i) a = (List.range C.length).map fun k =>
          (b + k, P.length + cnt k + flatPlace D qw i a) := by
        simp only [path]
        rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
      rw [e]
      have hg : (qw.flatMap D)[flatPlace D qw i a]? = some z :=
        (getElem?_flatMap_flatPlace (List.getElem?_eq_getElem hi) ha).trans hz
      have hd : ∀ w : List (TangleStrand r), ∀ k,
          lanePlace D (pw ++ (w ++ qw)) (pw.length + w.length + i) k =
            P.length + (w.flatMap D).length +
              flatPlace D qw i (laneIndex (D qw[i]).length qw[i].2 k) :=
        fun w k => by
          rw [← List.length_append, ← List.append_assoc, lanePlace_append_right hi,
            lanePlace_eq (List.getElem?_eq_getElem hi)]
          simp [P]
      simpa [laneEnd, Layer.dom, Layer.cod, hd, laneIndex_laneIndex _ ha, P, cnt] using
        hright _ z hg
  all_goals
    have hall : allLanes D (pw, g, qw) path =
        ((List.range P.length).flatMap fun n =>
          (List.range C.length).map fun k => (b + k, 0 + n)) ++
        (allLanes D ([], g, []) p₀).map sh ++
        (List.range (qw.flatMap D).length).flatMap fun n =>
          (List.range C.length).map fun k => (b + k, P.length + cnt k + n) := by
      have hstr : ∀ t : ℕ,
          ((layerSegments (pw, g, qw) 0)[t]?).elim [] (fun σ : Segment r => D σ.strand) =
            ((layerSegments (pw, g, qw) j)[t]?).elim [] (fun σ : Segment r => D σ.strand) :=
        fun t => by
        have h := (map_strand_layerSegments (pw, g, qw) 0).trans
          (map_strand_layerSegments (pw, g, qw) j).symm
        have h := congrArg (fun L => (L[t]?).elim [] D) h
        simp only [List.getElem?_map] at h
        cases h1 : (layerSegments (pw, g, qw) 0)[t]? <;>
          cases h2 : (layerSegments (pw, g, qw) j)[t]? <;> simp_all
      rw [allLanes, hlen, List.range_add, List.range_add, List.flatMap_append,
        List.flatMap_append, List.flatMap_map, List.flatMap_map,
        ← flatMap_columns pw, ← flatMap_columns qw, allLanes, List.map_flatMap]
      congr 1
      congr 1
      all_goals refine List.flatMap_congr fun t ht => ?_
      · have ht : t < pw.length := List.mem_range.1 ht
        simp [hstr, hsegs, List.getElem?_append, ht, strand_ofUpward, path]
      · have ht : t < M := List.mem_range.1 ht
        rw [hstr, hsegs, List.append_assoc, List.getElem?_append_right (by simp)]
        simp [List.getElem?_append, M] at ht ⊢
        simp [ht, List.map_flatMap, path, M, shiftSegment]
      · have ht : t < qw.length := List.mem_range.1 ht
        rw [hstr, hsegs, List.getElem?_append_right (by simp [M])]
        have hsub : ∀ N, pw.length + (N + t) - (pw.length + N) = t := fun N => by omega
        simp [M, List.getElem?_eq_getElem ht, strand_ofUpward, path, Nat.add_assoc, hsub]
  · rw [hall]
    have hmid : ∀ s ∈ (allLanes D ([], g, []) p₀).map sh, ∃ k, k < C.length ∧ s.1 = b + k ∧
        P.length ≤ s.2 ∧ s.2 < P.length + cnt k := by
      intro s hs
      obtain ⟨⟨k, n⟩, hkn, rfl⟩ := List.mem_map.1 hs
      obtain ⟨-, hk, hsome⟩ := (h₀.mem_iff _).1 hkn
      refine ⟨k, hk, rfl, Nat.le_add_right _ _, ?_⟩
      simpa [cnt, sh, segmentAt, List.getElem?_eq_getElem hk,
        length_layerSegments C[k] 0 k] using hsome
    refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨nodup_columns, h₀.nodup.map ?_, ?_⟩,
      nodup_columns, ?_⟩
    · intro s s' e
      simpa [sh, Prod.ext_iff] using e
    · intro s hs s' hs' e
      subst e
      obtain ⟨k, -, -, h1, -⟩ := hmid s hs'
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hs
      obtain ⟨n, hn, k', -, rfl⟩ := hs
      omega
    · intro s hs s' hs' e
      subst e
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hs'
      obtain ⟨n', -, k', -, rfl⟩ := hs'
      rcases List.mem_append.1 hs with hs | hs
      · simp only [List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq] at hs
        obtain ⟨n, hn, k, -, -, e⟩ := hs
        omega
      · obtain ⟨k, -, e, -, h2⟩ := hmid _ hs
        obtain rfl : k' = k := by simpa using e
        simp only at h2
        omega
  · intro s
    rw [hall]
    obtain ⟨u, n⟩ := s
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
    constructor
    · intro h
      suffices ∃ k, k < C.length ∧ u = b + k ∧ n < P.length + cnt k + (qw.flatMap D).length by
        obtain ⟨k, hk, rfl, hn⟩ := this
        refine ⟨Nat.le_add_right _ _, by omega, ?_⟩
        simp only [segmentAt, hb k hk, List.getElem?_eq_getElem hk, Option.map_some,
          Option.bind_some, layerSegments_whisker]
        simpa [cnt, P, List.getElem?_eq_getElem hk, length_layerSegments C[k] 0 k,
          Nat.add_assoc] using hn
      rcases h with (⟨n', hn, k, hk, e1, e2⟩ | ⟨⟨k, n'⟩, hkn, e⟩) | ⟨n', hn, k, hk, e1, e2⟩
      · exact ⟨k, hk, e1.symm, by omega⟩
      · obtain ⟨-, hk, hsome⟩ := (h₀.mem_iff _).1 hkn
        simp only [sh, Prod.mk.injEq] at e
        have : n' < cnt k := by
          simpa [cnt, segmentAt, List.getElem?_eq_getElem hk,
            length_layerSegments C[k] 0 k] using hsome
        exact ⟨k, hk, e.1.symm, by omega⟩
      · exact ⟨k, hk, e1.symm, by omega⟩
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨k, rfl⟩ : ∃ k, u = b + k := ⟨u - b, by omega⟩
      have hk : k < C.length := by omega
      simp only [segmentAt, hb k hk, List.getElem?_eq_getElem hk, Option.map_some,
        Option.bind_some, layerSegments_whisker] at h3
      have hn : n < P.length + cnt k + (qw.flatMap D).length := by
        simpa [cnt, P, List.getElem?_eq_getElem hk, length_layerSegments C[k] 0 k,
          Nat.add_assoc] using h3
      by_cases hP : n < P.length
      · exact .inl (.inl ⟨n, hP, k, hk, rfl, by simp⟩)
      by_cases hm : n < P.length + cnt k
      · refine .inl (.inr ⟨(k, n - P.length), (h₀.mem_iff _).2 ⟨Nat.zero_le _, hk, ?_⟩, ?_⟩)
        · simp only [segmentAt, List.getElem?_eq_getElem hk, Option.bind_some]
          simp [cnt, List.getElem?_eq_getElem hk] at hm
          simpa [length_layerSegments C[k] k 0] using (show n - P.length < _ by omega)
        · simp [sh]; omega
      · exact .inr ⟨n - (P.length + cnt k), by omega, k, hk, rfl, by omega⟩

end FoamCat
