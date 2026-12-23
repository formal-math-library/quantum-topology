/-
A triangular prism in the three-sphere, with guides for strings.
-/
import Canon.Lemmas.CombinatorialMap.EdgeWord
import Canon.Lemmas.CombinatorialMap.PlaquetteSystemExamples
import Canon.Lemmas.LatticeConjectures.Modular.LoopVisits
import Canon.Lemmas.LatticeConjectures.PlaquetteCurves.OfSystem
import Canon.FurtherNotions.BoundaryStrings.StringPath
import Canon.FurtherNotions.BoundaryStrings.Subsystem

/-!
# Strings in a prism

The five faces of a triangular prism cut a closed three-manifold into two balls. The prism is drawn
in the plane with the triangle `3` inside and the triangle `4` outside, and the curves of all faces
lie in the top sheet. Strings run along three more curves:

* `5` follows the vertices `3`, `0`, `1`, `2` and `5` in the top sheet, between the curves of the
  faces;
* `6` follows the triangle `3` on the other side of its curve;
* `7` lies beside `6` on the edge from `0` to `1` and goes back below the graph, by `4` and `3`.

## Main definitions

* `FurtherTheorems.WalkerWang.Prism.faces`: the curves of the faces.
* `FurtherTheorems.WalkerWang.Prism.curves`: the same curves and those for the strings.
* `FurtherTheorems.WalkerWang.Prism.through`, `FurtherTheorems.WalkerWang.Prism.inAndOut`,
  `FurtherTheorems.WalkerWang.Prism.inOnly`: strings that go through the triangle `3`.
* `FurtherTheorems.WalkerWang.Prism.along`: a string along the curve of this triangle.
-/

namespace FurtherTheorems.WalkerWang.Prism

open CombinatorialMapB LatticeConjectures FurtherNotions.BoundaryStrings

/-! ### Curves with numbers -/

section

variable {D V E F P : Type*} [Fintype D] {Γ : CombinatorialMapB D V E F}

/-- The curves through the points are the given ones, if their numbers are constant along them. -/
theorem cover_of_labels {mid : E → Bool → ℕ} {corner : D → ℕ}
    {chord : Equiv.Perm (Γ.SidePoint mid corner)} {start : P → Γ.SidePoint mid corner}
    (c : Γ.SidePoint mid corner → P) (hs : ∀ p, c (start p) = p) (hj : ∀ x, c (joinPoint x) = c x)
    (hc : ∀ x, c (chord x) = c x)
    (h : ∀ x, ∃ n < 6, (fun y => joinPoint (chord y))^[n] (start (c x)) = x ∨
      (fun y => joinPoint (chord y))^[n] (start (c x)) = chord x) (x : Γ.SidePoint mid corner) :
    ∃! p, ∃ n, (fun y => joinPoint (chord y))^[n] (start p) = x ∨
      (fun y => joinPoint (chord y))^[n] (start p) = chord x := by
  have hp (p : P) (m : ℕ) : c ((fun y => joinPoint (chord y))^[m] (start p)) = p := by
    induction m with
    | zero => exact hs p
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact ((hj _).trans (hc _)).trans ih
  obtain ⟨n, -, hn⟩ := h x
  refine ⟨c x, ⟨n, hn⟩, fun p ⟨m, hm⟩ => ?_⟩
  rcases hm with hm | hm
  · rw [← hp p m, hm]
  · rw [← hp p m, hm, hc]

variable [DecidableEq D] (L : PlaquetteCurves Γ P) (c : Γ.SidePoint L.mid L.corner → P)
  (hs : ∀ p, c (L.start p) = p) (hj : ∀ x, c (joinPoint x) = c x) (hc : ∀ x, c (L.chord x) = c x)
include hs hj hc

/-- The points of a curve are those with its number, if the numbers are constant along curves. -/
theorem mem_loop_of_labels (p : P) (x : Γ.SidePoint L.mid L.corner) :
    x ∈ L.loop p ∨ L.chord x ∈ L.loop p ↔ c x = p := by
  have hp (q : P) (m : ℕ) : c (L.next^[m] (L.start q)) = q := by
    induction m with
    | zero => exact hs q
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact ((hj _).trans (hc _)).trans ih
  simp only [L.mem_loop_iff_iterate]
  constructor
  · rintro (⟨n, rfl⟩ | ⟨n, hn⟩)
    · exact hp p n
    · rw [← hc, ← hn, hp]
  · rintro rfl
    obtain ⟨q, ⟨n, hn⟩, -⟩ := L.cover x
    have hq : q = c x := by
      rcases hn with hn | hn
      · exact (hp q n).symm.trans (congrArg c hn)
      · exact ((hp q n).symm.trans (congrArg c hn)).trans (hc x)
    subst hq
    exact hn.imp (fun h => ⟨n, h⟩) fun h => ⟨n, h⟩

omit hs hj hc in
/-- The vertices of a two-cell. -/
theorem mem_plaquetteVertices_iff [DecidableEq V] (p : P) (v : V) :
    v ∈ L.plaquetteVertices p ↔
      ∃ x, (x ∈ L.loop p ∨ L.chord x ∈ L.loop p) ∧ Γ.vert x.1 = v := by
  simp only [PlaquetteCurves.plaquetteVertices, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, Or.inl hx, rfl⟩
  · rintro ⟨x, hx | hx, rfl⟩
    · exact ⟨x, hx, rfl⟩
    · exact ⟨_, hx, L.chord_vert x⟩

end

/-! ### Steps over curves -/

/-- Two successive members of a list. -/
theorem pair_infix_iff {α : Type*} {x y a : α} {l : List α} :
    [x, y] <:+: a :: l ↔ (x, y) ∈ (a :: l).zip l := by
  induction l generalizing a with
  | nil => simp [List.infix_cons_iff, List.cons_prefix_cons]
  | cons b l ih =>
    rw [List.infix_cons_iff, ih]
    simp [List.cons_prefix_cons]

/-- The points over which a path steps, in terms of their numbers. -/
theorem exists_step_iff {D V E F Q : Type*} [Fintype D] [DecidableEq D]
    {Γ : CombinatorialMapB D V E F} {K : PlaquetteCurves Γ Q} (C : StringPath K)
    (w : Γ.SidePoint K.mid K.corner) :
    (∃ x y, [x, y] <:+: C.start :: (C.inner ++ [C.stop]) ∧ ∃ d top i j, ∃ k ∈ Set.uIoo i j,
      K.next x = ⟨d, false, top, i⟩ ∧ y = ⟨d, false, top, j⟩ ∧ w = ⟨d, false, top, k⟩) ↔
    ∃ q ∈ (C.start :: (C.inner ++ [C.stop])).zip (C.inner ++ [C.stop]),
      (w.2.1 = false ∧ ∀ z ∈ [K.next q.1, q.2], z.1 = w.1 ∧ z.2.1 = false ∧ z.2.2.1 = w.2.2.1) ∧
        ((K.next q.1).2.2.2.1 < w.2.2.2.1 ∧ w.2.2.2.1 < q.2.2.2.2.1 ∨
          q.2.2.2.2.1 < w.2.2.2.1 ∧ w.2.2.2.1 < (K.next q.1).2.2.2.1) := by
  have hk {n : ℕ} {i j k : Fin n} :
      k ∈ Set.uIoo i j ↔ i.1 < k.1 ∧ k.1 < j.1 ∨ j.1 < k.1 ∧ k.1 < i.1 := by
    rw [Set.uIoo, Set.mem_Ioo, inf_lt_iff, lt_sup_iff]
    simp only [Fin.lt_def]
    omega
  simp only [pair_infix_iff, hk]
  constructor
  · rintro ⟨x, y, hxy, d, top, i, j, k, hk, hx, rfl, rfl⟩
    refine ⟨_, hxy, ⟨rfl, by simp [hx]⟩, ?_⟩
    generalize K.next x = n at hx
    subst hx
    exact hk
  · rintro ⟨⟨x, y⟩, hxy, ⟨hw, hz⟩, hk⟩
    obtain ⟨d, c, top, k⟩ := w
    obtain rfl : c = false := hw
    generalize hn : K.next x = n at hz hk
    obtain ⟨d₁, c₁, top₁, i⟩ := n
    obtain ⟨d₂, c₂, top₂, j⟩ := y
    simp at hz
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ := hz
    exact ⟨x, _, hxy, _, _, i, j, k, hk, hn, rfl, rfl⟩

/-! ### The prism -/

/-- The `k`-th dart after `d` at the same vertex. The vertices of the inner triangle have the darts
`0` to `8`: at each of them a spoke to the outer triangle, then the edges to the next and to the
last vertex. At the vertices of the outer triangle the edge to the next vertex comes first. -/
abbrev turn (k : ℕ) (d : Fin 18) : Fin 18 := Fin.ofNat 18 (3 * (d / 3) + (d + k) % 3)

/-- The other end of an edge. -/
abbrev otherEnd (d : Fin 18) : Fin 18 :=
  Fin.ofNat 18 (match (d : ℕ) / 9, (d : ℕ) % 3 with
    | 0, 0 => d + 10
    | 0, 1 => (d + 4) % 9
    | 0, _ => (d + 5) % 9
    | _, 0 => 9 + (d + 5) % 9
    | _, 1 => d - 10
    | _, _ => 9 + (d + 4) % 9)

/-- The edges: three spokes, the inner triangle and the outer one. -/
abbrev edgeOf (d : Fin 18) : Fin 9 :=
  Fin.ofNat 9 (match (d : ℕ) / 9, (d : ℕ) % 3 with
    | 0, 0 => d / 3
    | 0, 1 => 3 + d / 3
    | 0, _ => 3 + (d / 3 + 2) % 3
    | _, 0 => 6 + (d / 3) % 3
    | _, 1 => (d / 3) % 3
    | _, _ => 6 + (d / 3 + 2) % 3)

/-- The face to the left of a dart: three squares and the triangles `3` and `4`. -/
abbrev faceOf (d : Fin 18) : Fin 5 :=
  Fin.ofNat 5 (match (d : ℕ) / 9, (d : ℕ) % 3 with
    | 0, 0 => d / 3
    | 0, 1 => 3
    | 0, _ => (d / 3 + 2) % 3
    | _, 0 => (d / 3) % 3
    | _, 1 => (d / 3 + 2) % 3
    | _, _ => 4)

/-- The edges of a triangular prism, drawn in the sphere. -/
def graph : CombinatorialMapB (Fin 18) (Fin 6) (Fin 9) (Fin 5) :=
  ofTables ⟨turn 1, turn 2, by decide +kernel, by decide +kernel⟩
    ⟨otherEnd, otherEnd, by decide +kernel, by decide +kernel⟩
    (fun d => Fin.ofNat 6 (d / 3)) edgeOf faceOf 4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- The curves on the middle of an edge in the top sheet to the left of a dart: that of the face
beside it and, round the inner triangle, the guides `6` and `7` beyond. -/
abbrev beside (d : Fin 18) : List (Fin 8) :=
  Fin.castAdd 3 (faceOf d) :: if faceOf d = 3 then 6 :: if d = 1 then [7] else [] else []

/-- The curves on a side of a hexagon, in order. -/
abbrev curvesOn (d : Fin 18) (c top : Bool) : List (Fin 8) :=
  bif c then if d = 1 ∨ d = 4 then [7] else []
  else bif top then (beside (otherEnd d)).reverse ++
    ((if edgeOf d ∈ [0, 2, 3, 4, 8] then [5] else []) ++ beside d)
  else if edgeOf d ∈ [0, 1, 6] then [7] else []

/-- The number of points on an edge. -/
abbrev points (e : Fin 9) (top : Bool) : ℕ :=
  bif top then ![3, 2, 3, 5, 4, 3, 2, 2, 3] e else if e ∈ [0, 1, 6] then 1 else 0

/-- The number of points on a corner. -/
abbrev corners (d : Fin 18) : ℕ := if d = 1 ∨ d = 4 then 1 else 0

/-- The curve of a point. -/
abbrev curveOf (x : graph.SidePoint points corners) : Fin 8 :=
  (curvesOn x.1 x.2.1 x.2.2.1).getD x.2.2.2 0

/-- The other side of the hexagon on which the curve of a point has a point. -/
abbrev otherSide (x : graph.SidePoint points corners) : Fin 18 × Bool :=
  ([(x.1, !x.2.1), (turn 1 x.1, false), (turn 1 x.1, true), (turn 2 x.1, false),
    (turn 2 x.1, true)].find? fun s => curveOf x ∈ curvesOn s.1 s.2 x.2.2.1).getD default

theorem idxOf_lt : ∀ x : graph.SidePoint points corners,
    (curvesOn (otherSide x).1 (otherSide x).2 x.2.2.1).idxOf (curveOf x) <
      graph.sidePoints points corners (otherSide x).1 (otherSide x).2 x.2.2.1 := by
  decide +kernel

/-- The other point of its curve in the hexagon of a point. -/
def partner (x : graph.SidePoint points corners) : graph.SidePoint points corners :=
  ⟨_, _, x.2.2.1, ⟨_, idxOf_lt x⟩⟩

theorem partner_partner : ∀ x, partner (partner x) = x := by
  decide +kernel

theorem noncrossing : ∀ x z, graph.vert z.1 = graph.vert x.1 → z.2.2.1 = x.2.2.1 → z ≠ x →
    arcPosition x z < arcPosition x (partner x) →
      arcPosition x (partner z) < arcPosition x (partner x) := by
  decide +kernel

/-- The curves of the faces and the three guides. -/
def curves : PlaquetteCurves graph (Fin 8) where
  trivalent := by decide +kernel
  mid := points
  corner := corners
  chord := ⟨partner, partner, partner_partner, partner_partner⟩
  start q := ⟨![0, 3, 6, 1, 11, 0, 1, 1] q, false, true,
    ⟨![2, 1, 2, 2, 2, 1, 3, 4] q, by revert q; decide +kernel⟩⟩
  chord_chord := partner_partner
  chord_ne := by decide +kernel
  chord_vert := by decide +kernel
  chord_sheet _ := rfl
  noncrossing := noncrossing
  start_mid _ := rfl
  cover := cover_of_labels curveOf (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- The number of points on an edge without the guides. -/
abbrev facePoints (_ : Fin 9) (top : Bool) : ℕ := bif top then 2 else 0

/-- The face of a point. -/
abbrev faceAt (x : graph.SidePoint facePoints fun _ => 0) : Fin 5 :=
  faceOf (if x.2.2.2 = (1 : ℕ) then x.1 else otherEnd x.1)

/-- The last point of a leg is joined to the first one of the next leg. -/
def facePartner (x : graph.SidePoint facePoints fun _ => 0) :
    graph.SidePoint facePoints fun _ => 0 :=
  ⟨if x.2.2.2 = (1 : ℕ) then turn 1 x.1 else turn 2 x.1, x.2.1, x.2.2.1,
    ⟨1 - x.2.2.2, by revert x; decide +kernel⟩⟩

theorem facePartner_facePartner : ∀ x, facePartner (facePartner x) = x := by
  decide +kernel

/-- The curves of the faces. None of them runs along an edge twice. -/
def faceSystem : graph.PlaquetteSystem (Fin 5) where
  trivalent := by decide +kernel
  mid := facePoints
  corner _ := 0
  chord := ⟨facePartner, facePartner, facePartner_facePartner, facePartner_facePartner⟩
  start p := ⟨![0, 3, 6, 1, 11] p, false, true, ⟨1, by revert p; decide +kernel⟩⟩
  chord_chord := facePartner_facePartner
  chord_ne := by decide +kernel
  chord_vert := by decide +kernel
  chord_sheet _ := rfl
  noncrossing := by decide +kernel
  start_mid _ := rfl
  once := once_of_periodic _ _ 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  cover := cover_of_labels faceAt
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The curves of the faces as plaquette curves. -/
def faces : PlaquetteCurves graph (Fin 5) := ofSystem faceSystem

/-- The points of the faces among those of all curves. -/
def place (d : Fin 18) (c top : Bool) : Fin (graph.sidePoints faces.mid faces.corner d c top) ↪o
    Fin (graph.sidePoints curves.mid curves.corner d c top) :=
  OrderEmbedding.ofStrictMono
    (fun j => ⟨(curvesOn d c top).idxOf (Fin.castAdd 3 (if j = (1 : ℕ) then faceOf d
      else faceOf (otherEnd d))), by revert d c top j; decide +kernel⟩)
    (by revert d c top; decide +kernel)

/-- The curves of the faces are among all curves. -/
theorem isSubsystem : IsSubsystem (Fin.castAdd 3) faces curves place := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- A string that starts at the vertex `3`, goes through the triangle `3` on the edge from `0` to
`1` and ends at the vertex `4`. -/
def through : StringPath curves where
  start := ⟨0, false, true, ⟨1, by decide +kernel⟩⟩
  inner := [⟨5, false, true, ⟨0, by decide +kernel⟩⟩, ⟨4, true, false, ⟨0, by decide +kernel⟩⟩]
  stop := ⟨13, false, false, ⟨0, by decide +kernel⟩⟩
  source := 3
  target := 4
  ends_mid := ⟨rfl, rfl⟩
  source_eq := rfl
  target_eq := rfl
  isChain := by decide +kernel
  once := by decide +kernel
  closed_or_open := by decide +kernel

/-- A string that goes through the triangle `3` on the edge from `0` to `1`, comes back through it
on the edge from `1` to `2` and ends at the vertex `5`. -/
def inAndOut : StringPath curves where
  start := ⟨0, false, true, ⟨1, by decide +kernel⟩⟩
  inner := [⟨5, false, true, ⟨1, by decide +kernel⟩⟩, ⟨8, false, true, ⟨2, by decide +kernel⟩⟩]
  stop := ⟨16, false, true, ⟨1, by decide +kernel⟩⟩
  source := 3
  target := 5
  ends_mid := ⟨rfl, rfl⟩
  source_eq := rfl
  target_eq := rfl
  isChain := by decide +kernel
  once := by decide +kernel
  closed_or_open := by decide +kernel

/-- A string that goes through the triangle `3` and ends at one of its vertices. -/
def inOnly : StringPath curves where
  start := ⟨0, false, true, ⟨1, by decide +kernel⟩⟩
  inner := [⟨5, false, true, ⟨1, by decide +kernel⟩⟩]
  stop := ⟨8, false, true, ⟨0, by decide +kernel⟩⟩
  source := 3
  target := 2
  ends_mid := ⟨rfl, rfl⟩
  source_eq := rfl
  target_eq := rfl
  isChain := by decide +kernel
  once := by decide +kernel
  closed_or_open := by decide +kernel

/-- A string along the curve of the triangle `3`. -/
def along : StringPath curves where
  start := ⟨1, false, true, ⟨2, by decide +kernel⟩⟩
  inner := []
  stop := ⟨7, false, true, ⟨1, by decide +kernel⟩⟩
  source := 1
  target := 2
  ends_mid := ⟨rfl, rfl⟩
  source_eq := rfl
  target_eq := rfl
  isChain := by decide +kernel
  once := by decide +kernel
  closed_or_open := by decide +kernel

/-- The points of a curve, at both ends of its chords, are those with its number. -/
theorem mem_loop (q : Fin 8) (x : graph.SidePoint curves.mid curves.corner) :
    x ∈ curves.loop q ∨ curves.chord x ∈ curves.loop q ↔ curveOf x = q :=
  mem_loop_of_labels curves curveOf (by decide +kernel) (by decide +kernel) (by decide +kernel) q x

/-- The points of the curve of a face, at both ends of its chords. -/
theorem mem_loop_faces (p : Fin 5) (x : graph.SidePoint faces.mid faces.corner) :
    x ∈ faces.loop p ∨ faces.chord x ∈ faces.loop p ↔ faceAt x = p :=
  mem_loop_of_labels faces faceAt (by decide +kernel) (by decide +kernel) (by decide +kernel) p x

/-- The vertices of a face. -/
theorem mem_plaquetteVertices (p : Fin 5) (v : Fin 6) :
    v ∈ faces.plaquetteVertices p ↔ ∃ x, faceAt x = p ∧ graph.vert x.1 = v :=
  (mem_plaquetteVertices_iff faces p v).trans
    (exists_congr fun x => and_congr_left' (mem_loop_faces p x))

end FurtherTheorems.WalkerWang.Prism
