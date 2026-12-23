import Canon.Bridge.Proofs.Diagram.DiagramWord
import Canon.Bridge.Proofs.Diagram.SlicedClosureCode
import Canon.Diagram.BottomTangleClosure
import Canon.Lemmas.FoamCategories.Sl2.SmoothedStrands
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Serpentine

/-!
# Closures of bottom tangles

The proofs close a diagram `T` of a bottom tangle by arcs below it and put `|f i|` curls of the sign
of `f i` on the arc of the component `i`.  The official closure of the word of a bottom tangle is
the word with a row of minima below it, and its directed components.  The two agree up to isotopy:
without curls `T` closes to the official closure of its word, and with curls to that of the bottom
tangle that has these curls at its right end points.

## Main definitions

* `diagram`: the sliced diagram of the official closure, directed along its components.
* `arcCurls`: curls at the right end points of a bottom tangle.

## Main results

* `equivalent_framedClosure_zero`: the closures without curls agree.
* `exists_equivalent_framedClosure`: the closures with any curls are official closures.
-/

open Canon Canon.SlicedTangle Canon.BottomTangleDiagram Diagram Diagram.Sliced
open FoamCat (Leads mem_orbit_iff_leads)

namespace Published2.Links.BottomClosure

universe u

variable {w : List (List Elementary)} {n : ℕ} {κ κ' : Type u}

/-! ### The closure without curls -/

/-- The direction at a point of a line of a diagram with given directed components. -/
def direction (C : Fin n → List (ℕ × Bool × ℕ)) (pt : ℕ × ℕ) : TangleEnd Unit :=
  ((), decide (∃ i, (pt.1 - 1, false, pt.2) ∈ C i))

/-- The components of the official closure run through the same ends as the walks from the right
end points of the tangle. -/
theorem mem_bottomClosure_iff (hw : IsBottomTangle w n) {z : ℕ × Bool × ℕ} :
    (∃ i, z ∈ (bottomClosure w n hw).2 i) ↔ z ∈ forwardEnds w n := by
  have hW : IsSliced (Sliced.closure w n) 0 0 := isSliced_closure_of_isSliced hw.1
  have key : ∀ i < n, z ∈ orbit (Sliced.closure w n) (w.length, true, 2 * i) ↔
      z ∈ orbit (Sliced.closure w n) (w.length - 1, false, 2 * i + 1) := fun i hi => by
    obtain ⟨h₁, h₂⟩ := hw.bottom_mem_forwardEnds hi
    have e₁ := hw.isEnd_of_mem_forwardEnds h₁
    have e₂ := hw.isEnd_of_mem_forwardEnds h₂
    have h : Leads (Sliced.closure w n) (w.length - 1, false, 2 * i + 1) (w.length, true, 2 * i) :=
      (mem_orbit_iff_leads hW e₁).1 (by rw [hw.orbit_closure_eq_append hi]; simp)
    rw [mem_orbit_iff_leads hW e₁, mem_orbit_iff_leads hW e₂]
    exact ⟨h.trans, (h.symm hW e₁).trans⟩
  simp only [forwardEnds, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨_, ⟨i, i.2, rfl⟩, (key i i.2).1 hi⟩
  · rintro ⟨_, ⟨i, hi, rfl⟩, hz⟩
    exact ⟨⟨i, hi⟩, (key i hi).2 hz⟩

/-- The directions of the official closure are those of the tangle. -/
theorem direction_bottomClosure (hw : IsBottomTangle w n) :
    direction (bottomClosure w n hw).2 = pointDir w n := by
  funext pt
  simp only [direction, pointDir, lineUp, mem_bottomClosure_iff hw]

/-- A row of minima, read from the right. -/
def cups (n : ℕ) : List (Slice Unit (NoCoupon Unit)) :=
  (List.range n).map fun i => ⟨[], .cup ((), false), bottomEnds i⟩

/-- The last minimum read is the one furthest left. -/
theorem cups_succ (n : ℕ) : cups (n + 1) = cups n ++ [⟨[], .cup ((), false), bottomEnds n⟩] := by
  simp [cups, List.range_succ]

/-- A row of minima is the row of arcs without curls. -/
theorem wordIsotopic_cups : ∀ n : ℕ,
    WordIsotopic [] (bottomEnds n) (cups n) (framedArcs (0 : Fin n → ℤ)).slices
  | 0 => .refl rfl
  | n + 1 => by
    have hcup : IsPath [] [(⟨[], .cup ((), false), []⟩ : Slice Unit (NoCoupon Unit))]
        (bottomEnds 1) := ⟨rfl, rfl⟩
    have h := wordIsotopic_comm hcup (framedArcs (0 : Fin n → ℤ)).isPath []
    have h' := (wordIsotopic_cups n).appendRight
      (v := [(⟨[], .cup ((), false), bottomEnds n⟩ : Slice Unit (NoCoupon Unit))])
      (u := bottomEnds (n + 1)) ⟨rfl, rfl⟩
    have e : (framedArcs (0 : Fin (n + 1) → ℤ)).slices =
        ⟨[], .cup ((), false), []⟩ ::
          (framedArcs (0 : Fin n → ℤ)).slices.map (Slice.whisker · (bottomEnds 1) []) := by
      rw [slices_framedArcs_zero, slices_framedArcs_zero, List.range_succ_eq_map]
      simp [Slice.whisker, bottomEnds, List.replicate_succ]
    rw [cups_succ, e]
    refine h'.trans (WordIsotopic.cast (s := []) (t := bottomEnds 1 ++ bottomEnds n) ?_ rfl rfl)
    simpa [Slice.whisker] using h.symm

/-- The slices of the closing row. -/
theorem toSlices_rowPieces (hw : IsBottomTangle w n) : ∀ k i : ℕ, i + k = n →
    toSlices (pointDir w n) (rowPieces w.length (List.replicate i Elementary.min)
      (List.replicate k Elementary.min)) = cups k
  | 0, _, _ => rfl
  | k + 1, i, h => by
    have hdir : ∀ q < 2 * n, pointDir w n (w.length, q) = ((), decide (q % 2 = 1)) := fun q hq => by
      have := List.getElem_of_eq hw.pointDir_bottom (i := q) (by simpa [linePoints] using hq)
      simpa [linePoints, flatten_replicate_arc] using this
    have ih := toSlices_rowPieces hw k (i + 1) (by omega)
    rw [List.replicate_succ'] at ih
    rw [List.replicate_succ, rowPieces, toSlices, List.flatMap_append, ← toSlices, ih, cups_succ]
    refine congrArg (_ ++ ·) ?_
    have h0 := hdir (2 * i) (by omega)
    have h1 : ∀ q ∈ List.range (2 * k),
        pointDir w n (w.length, 2 * i + 2 + q) = ((), decide (q % 2 = 1)) := fun q hq => by
      rw [hdir _ (by have := List.mem_range.1 hq; omega)]
      exact congrArg _ (decide_eq_decide.2 (by omega))
    rw [Nat.mul_mod_right] at h0
    simpa [Piece.slices, Piece.gen, Piece.leftPoints, Piece.rightPoints, Piece.upperPoint,
      simpleEnds, Elementary.ends, bottomEnds, flatten_replicate_arc, Function.comp_def,
      Nat.mul_comm _ 2, h0] using h1

/-- The slices of the official closure are those of the tangle above a row of minima. -/
theorem toSlices_bottomClosure (hw : IsBottomTangle w n) :
    toSlices (direction (bottomClosure w n hw).2) (wordPieces 0 (bottomClosure w n hw).1.1) =
      cups n ++ hw.toDiagram.diagram.slices := by
  rw [direction_bottomClosure, bottomClosure, wordPieces_append_singleton, Nat.zero_add, toSlices,
    List.flatMap_append]
  exact congrArg (· ++ _) (toSlices_rowPieces hw n 0 (Nat.zero_add n))

/-- The sliced diagram of the official closure, directed along its components. -/
def diagram (hw : IsBottomTangle w n) : SlicedTangle Unit (NoCoupon Unit) [] [] :=
  ⟨toSlices (direction (bottomClosure w n hw).2) (wordPieces 0 (bottomClosure w n hw).1.1),
    toSlices_bottomClosure hw ▸
      (wordIsotopic_cups n).isPath_left.append hw.toDiagram.diagram.isPath⟩

/-- **Closures of bottom tangles.**  The closure without curls of the diagram of a word is isotopic
to the official closure of the word, for every word of a bottom tangle: they differ in the heights
of the minima below the tangle. -/
theorem equivalent_framedClosure_zero (hw : IsBottomTangle w n) :
    Equivalent (hw.toDiagram.framedClosure 0) (diagram hw) := by
  have h := (wordIsotopic_cups n).symm.appendRight hw.toDiagram.diagram.isPath
  rw [← toSlices_bottomClosure hw] at h
  exact h.2.2

/-! ### Curls -/

/-- `|z|` curls of the sign of `z` on the right one of two ends. -/
def endCurls (a : κ) (z : ℤ) : List (Slice κ (NoCoupon κ)) :=
  (List.replicate z.natAbs
    ((curlWord (a, true) (decide (0 < z))).map (Slice.whisker · [(a, false)] []))).flatten

/-- The curls on the right end points of the arcs of a bottom tangle: `|f i|` curls of the sign of
`f i` for the arc `i`. -/
def arcCurls : ∀ {n : ℕ}, (Fin n → κ) → (Fin n → ℤ) → List (Slice κ (NoCoupon κ))
  | 0, _, _ => []
  | _ + 1, c, f => (endCurls (c 0) (f 0)).map (Slice.whisker · [] (pairEnds fun i => c i.succ)) ++
      (arcCurls (fun i => c i.succ) fun i => f i.succ).map
        (Slice.whisker · [(c 0, false), (c 0, true)] [])

/-- Curls lead from two ends to the same ends. -/
theorem isPath_endCurls (a : κ) (z : ℤ) :
    IsPath [(a, false), (a, true)] (endCurls a z) [(a, false), (a, true)] :=
  (isPath_colouredArc a z).2

/-- The curls lead from the bottom line to the same line. -/
theorem isPath_arcCurls : ∀ {n : ℕ} (c : Fin n → κ) (f : Fin n → ℤ),
    IsPath (pairEnds c) (arcCurls c f) (pairEnds c)
  | 0, _, _ => rfl
  | _ + 1, c, f => by
    have h := (isPath_arcCurls (fun i => c i.succ) fun i => f i.succ).whisker
      [(c 0, false), (c 0, true)] []
    simp only [List.append_nil] at h
    exact ((isPath_endCurls (c 0) (f 0)).whisker [] _).append h

/-- The curls can be moved above the arcs. -/
theorem wordIsotopic_colouredArcs : ∀ {n : ℕ} (c : Fin n → κ) (f : Fin n → ℤ),
    WordIsotopic [] (pairEnds c) (colouredArcs c f) (colouredArcs c 0 ++ arcCurls c f)
  | 0, _, _ => .refl rfl
  | n + 1, c, f => by
    have hcup : IsPath [] [(⟨[], .cup (c 0, false), []⟩ : Slice κ (NoCoupon κ))]
        [(c 0, false), (c 0, true)] := ⟨rfl, rfl⟩
    have ih := ((wordIsotopic_colouredArcs (fun i => c i.succ) fun i => f i.succ).whisker
      [(c 0, false), (c 0, true)] []).appendLeft (isPath_endCurls (c 0) (f 0))
    have hp := (isPath_arcCurls (fun i => c i.succ) fun i => f i.succ).whisker
      [(c 0, false), (c 0, true)] []
    rw [List.append_nil] at hp
    have h := (wordIsotopic_comm (isPath_endCurls (c 0) (f 0))
      (isPath_colouredArcs (fun i => c i.succ) 0) []).appendRight hp
    simp only [List.append_nil, List.nil_append, List.map_append, map_whisker_nil,
      List.append_assoc] at ih h
    exact ((ih.trans h).appendLeft hcup)

/-- New colours give the curls in these colours. -/
theorem colourStrands_endCurls (g : κ → κ') (a : κ) (z : ℤ) :
    (endCurls a z).map (Slice.colourStrands g) = endCurls (g a) z := by
  simp [endCurls, List.map_flatten, Slice.colourStrands, Generator.colourStrands,
    Slice.whisker, curlWord, TangleEnd.flip]

/-- New colours give the curls in these colours. -/
theorem colourStrands_arcCurls (g : κ → κ') : ∀ {n : ℕ} (c : Fin n → κ) (f : Fin n → ℤ),
    (arcCurls c f).map (Slice.colourStrands g) = arcCurls (g ∘ c) f
  | 0, _, _ => rfl
  | _ + 1, c, f => by
    have ih := colourStrands_arcCurls g (fun i => c i.succ) fun i => f i.succ
    rw [arcCurls, arcCurls, List.map_append]
    refine congrArg₂ (· ++ ·) ?_ ?_
    · simp [Function.comp_def, Slice.colourStrands_whisker, ← colourStrands_endCurls,
        map_pairEndsLine]
    · rw [show arcCurls (fun i => (g ∘ c) i.succ) (fun i => f i.succ) = _ from ih.symm]
      simp [Function.comp_def, Slice.colourStrands_whisker]

/-- Curls on one end keep the colours of the two strands. -/
theorem traces_endCurls {α : Type*} {a : κ} {z : ℤ} {x y : α} {T C : List α}
    (h : Traces (endCurls a z) [x, y] T C) : T = [x, y] ∧ ∀ c ∈ C, c = y := by
  rw [endCurls] at h
  generalize z.natAbs = m at h
  induction m generalizing C with
  | zero => exact ⟨h.1.symm, fun c hc => by simp [h.2] at hc⟩
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons] at h
    obtain ⟨V, D₁, D₂, hV, hrest, rfl⟩ := Traces.exists_of_append h
    simp [curlWord, Traces, Slice.whisker, TangleEnd.flip] at hV
    obtain ⟨rfl, rfl⟩ := hV
    obtain ⟨hT, hD₂⟩ := ih hrest
    refine ⟨hT, fun c hc => ?_⟩
    rcases List.mem_append.1 hc with hc | hc
    · simpa using hc
    · exact hD₂ c hc

/-- The number of end points of `n` coloured arcs. -/
theorem length_pairEnds :
    ∀ {n : ℕ} (c : Fin n → κ), (BottomTangleDiagram.pairEnds c).length = 2 * n
  | 0, _ => rfl
  | n + 1, c => by
    rw [BottomTangleDiagram.pairEnds, List.length_cons, List.length_cons, length_pairEnds]
    omega

/-- The curls keep the colours of the strands. -/
theorem traces_arcCurls {α : Type*} : ∀ {n : ℕ} {c : Fin n → κ} {f : Fin n → ℤ} {S T C : List α},
    Traces (arcCurls c f) S T C → S.length = 2 * n → T = S ∧ ∀ z ∈ C, z ∈ S
  | 0, _, _, _, _, _, h, _ => ⟨h.1.symm, fun c hc => by simp [h.2] at hc⟩
  | n + 1, c, f, S, T, C, h, hS => by
    obtain ⟨x, y, S, rfl⟩ : ∃ x y S', S = x :: y :: S' := by
      match S, hS with
      | x :: y :: S', _ => exact ⟨x, y, S', rfl⟩
    have hS' : S.length = 2 * n := by simp at hS; omega
    obtain ⟨U, C₁, C₂, h₁, h₂, rfl⟩ := Traces.exists_of_append h
    obtain ⟨N, hN, rfl⟩ := Traces.exists_of_whisker (L := []) (M := [x, y]) (R := S)
      h₁ rfl rfl (by rw [length_pairEnds, hS'])
    obtain ⟨rfl, hC₁⟩ := traces_endCurls hN
    obtain ⟨N', hN', rfl⟩ := Traces.exists_of_whisker (L := [x, y]) (M := S) (R := [])
      h₂ (by simp) rfl rfl
    obtain ⟨rfl, hC₂⟩ := traces_arcCurls hN' hS'
    refine ⟨by simp, fun z hz => ?_⟩
    rcases List.mem_append.1 hz with hz | hz
    · simp [hC₁ z hz]
    · simp [hC₂ z hz]

/-- The number of end points of `n` arcs. -/
theorem length_bottomEnds (n : ℕ) : (bottomEnds n).length = 2 * n := by
  simp [List.length_flatten, mul_comm]

open StrandTrace in
/-- The strands of a bottom tangle join neighbouring end points. -/
theorem traces_diagram {α : Type*} (T : BottomTangleDiagram n) {S C : List α}
    (h : Traces T.diagram.slices S [] C) (hS : S.length = 2 * n) :
    ∃ d : Fin n → α, S = pairColours d ∧ ∀ z ∈ C, z ∈ Set.range d := by
  have hlen := length_bottomEnds n
  let g : Fin (StrandTrace.initial (bottomEnds n)).numPieces → α := fun j =>
    S[j.1]'(by have : j.1 < (bottomEnds n).length := j.2; omega)
  have hg : S = List.ofFn fun j => g ((StrandTrace.initial (bottomEnds n)).top j) :=
    List.ext_getElem (by rw [List.length_ofFn]; omega) fun j _ _ => by
      rw [List.getElem_ofFn]; rfl
  rw [hg] at h
  obtain ⟨g', -, hb, -, hC⟩ := h.exists_pieceColours T.diagram.isPath _ _
  have hb' : ∀ (j : ℕ) (hj : j < (bottomEnds n).length),
      g' (T.diagram.strandTrace.bottom ⟨j, hj⟩) = S[j]'(by omega) := fun j hj => hb ⟨j, hj⟩
  refine ⟨fun i => S[2 * i.1 + 1]'(by omega), List.ext_getElem (by rw [length_pairColours]; omega)
    fun j hj _ => ?_, fun z hz => ?_⟩
  · rw [getElem_pairColours _ _ _ (by omega)]
    rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
    · simp only [Nat.mul_div_cancel_left i (by omega : 0 < 2)]
      rw [← hb' _ (by omega), ← hb' _ (by omega)]
      exact congrArg g' (T.component_pair ⟨i, by omega⟩)
    · congr 1
      simp
      omega
  · obtain ⟨y, rfl⟩ := hC z hz
    obtain ⟨i, rfl⟩ := T.bijective_component.2 y
    exact ⟨i, (hb' _ _).symm⟩

open StrandTrace in
/-- A diagram is one of a bottom tangle if its strands join neighbouring end points and can have
different colours. -/
theorem exists_bottomTangleDiagram (d : SlicedTangle Unit (NoCoupon Unit) (bottomEnds n) [])
    (hd : ∀ {α : Type} {S C : List α}, Traces d.slices S [] C → S.length = 2 * n →
      ∃ c : Fin n → α, S = pairColours c ∧ ∀ z ∈ C, z ∈ Set.range c)
    (hc : ∃ C, Traces d.slices (pairColours (_root_.id : Fin n → Fin n)) [] C) :
    ∃ T : BottomTangleDiagram n, T.diagram = d := by
  have hlen := length_bottomEnds n
  obtain ⟨f, C, hT, hb, hr⟩ := exists_traces_pieces d.isPath
    (StrandTrace.initial (bottomEnds n)) fun z => z
  have hnil : (List.ofFn fun j => d.strandTrace.top j) = [] := by simp
  rw [show (List.ofFn fun j => ((StrandTrace.initial (bottomEnds n)).addWord d.slices
    d.isPath).top j) = [] from hnil] at hT
  obtain ⟨e, he, hC⟩ := hd hT (by rw [List.length_ofFn, hlen])
  have hf : ∀ (j : ℕ) (hj : j < (bottomEnds n).length),
      d.strandTrace.bottom ⟨j, hj⟩ = e ⟨j / 2, by omega⟩ := fun j hj => by
    have h₂ := List.getElem_of_eq he (i := j) (by rwa [List.length_ofFn])
    rw [List.getElem_ofFn, getElem_pairColours _ _ _ (by omega)] at h₂
    exact (hb ⟨j, hj⟩).trans h₂
  have hf' : ∀ i : Fin n, d.strandTrace.bottom ⟨2 * i.1 + 1, by omega⟩ = e i := fun i => by
    rw [hf]
    exact congrArg e (Fin.ext (by simp; omega))
  refine ⟨⟨d, ⟨fun i i' hii => ?_, fun z => ?_⟩, fun i => ?_⟩, rfl⟩
  · obtain ⟨C', hC'⟩ := hc
    let g : Fin (initial (bottomEnds n)).numPieces → Fin n := fun z =>
      ⟨z.1 / 2, by have : z.1 < (bottomEnds n).length := z.2; omega⟩
    have hS : pairColours (_root_.id : Fin n → Fin n) =
        List.ofFn fun j => g ((initial (bottomEnds n)).top j) := by
      refine List.ext_getElem (by rw [List.length_ofFn, length_pairColours]) fun j hj _ => ?_
      rw [getElem_pairColours _ _ _ (by rw [length_pairColours, hlen] at hj; omega),
        List.getElem_ofFn]
      rfl
    rw [hS] at hC'
    obtain ⟨g', -, hg', -⟩ := hC'.exists_pieceColours d.isPath (initial (bottomEnds n)) g
    have h := congrArg Fin.val ((hg' _).symm.trans ((congrArg g' hii).trans (hg' _)))
    change (2 * (i : ℕ) + 1) / 2 = (2 * (i' : ℕ) + 1) / 2 at h
    exact Fin.ext (by omega)
  · obtain ⟨j, hj⟩ | hz := hr z
    · have hj' : (j : ℕ) < (bottomEnds n).length := j.2
      have h₂ := List.getElem_of_eq he (i := (j : ℕ)) (by rw [List.length_ofFn]; exact hj')
      rw [List.getElem_ofFn, getElem_pairColours _ _ _ (by omega)] at h₂
      exact ⟨⟨(j : ℕ) / 2, by omega⟩, (hf' _).trans (h₂.symm.trans hj)⟩
    · obtain ⟨i, hi⟩ := hC z hz
      exact ⟨i, (hf' i).trans hi⟩
  · rw [hf' i, hf]
    exact congrArg e (Fin.ext (by simp))

/-- The bottom tangle diagram with curls on its right end points. -/
theorem exists_arcCurls (T : BottomTangleDiagram n) (f : Fin n → ℤ) :
    ∃ T' : BottomTangleDiagram n,
      T'.diagram.slices = arcCurls (fun _ => ()) f ++ T.diagram.slices := by
  have hp : IsPath (bottomEnds n) (arcCurls (fun _ : Fin n => ()) f) (bottomEnds n) :=
    pairEnds_unit n ▸ isPath_arcCurls (fun _ => ()) f
  obtain ⟨v, hv, hrec, -⟩ := T.exists_componentColouring
  obtain ⟨C, hC, -⟩ :=
    exists_traces ((isPath_arcCurls (_root_.id : Fin n → Fin n) f).append hv) rfl
  rw [fst_pairEnds, ← traces_colourStrands fun _ => (), List.map_append, colourStrands_arcCurls,
    hrec] at hC
  obtain ⟨T', hT'⟩ := exists_bottomTangleDiagram ⟨_, hp.append T.diagram.isPath⟩
    (fun h hS => by
      obtain ⟨U, C₁, C₂, h₁, h₂, rfl⟩ := Traces.exists_of_append h
      obtain ⟨rfl, hC₁⟩ := traces_arcCurls h₁ hS
      obtain ⟨d, rfl, hC₂⟩ := traces_diagram T h₂ hS
      refine ⟨d, rfl, fun z hz => ?_⟩
      rcases List.mem_append.1 hz with hz | hz
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 (hC₁ z hz)
        exact ⟨_, (getElem_pairColours d j hj (by omega)).symm⟩
      · exact hC₂ z hz) ⟨C, hC⟩
  exact ⟨T', congrArg SlicedTangle.slices hT'⟩

/-- **Closures of bottom tangles with curls.**  For every diagram `T` of a bottom tangle and all
integers `f` the diagram `T` with curls `f` at its right end points is that of a word, and the
closure of `T` with these curls is isotopic to the official closure of this word. -/
theorem exists_equivalent_framedClosure (T : BottomTangleDiagram n) (f : Fin n → ℤ) :
    ∃ (w : List (List Elementary)) (hw : IsBottomTangle w n),
      hw.toDiagram.diagram.slices = arcCurls (fun _ => ()) f ++ T.diagram.slices ∧
        Equivalent (T.framedClosure f) (diagram hw) := by
  obtain ⟨T', hT'⟩ := exists_arcCurls T f
  obtain ⟨w, hw, rfl⟩ := T'.exists_toDiagram_eq
  refine ⟨w, hw, hT', ?_⟩
  have h := ((wordIsotopic_colouredArcs (fun _ : Fin n => ()) f).cast rfl
    (pairEnds_unit n)).appendRight T.diagram.isPath
  rw [colouredArcs_unit, colouredArcs_unit, List.append_assoc, ← hT'] at h
  exact h.2.2.trans _ _ _ (equivalent_framedClosure_zero hw)

end Published2.Links.BottomClosure
