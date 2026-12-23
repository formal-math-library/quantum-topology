/-
The oriented tangle diagram of directed layers.
-/
import Canon.Lemmas.BarNatan.DirectedTangle
import Canon.Lemmas.FoamCategories.Kirby.Planar.WordDiagram
import Canon.Lemmas.FoamCategories.Kirby.WordIsotopy

/-!
# The oriented tangle diagram of directed layers

Directed layers of cups, caps and crossings, such as those of a cable, are a picture of a tangle.
Here they get an oriented tangle diagram in the sense of Bar-Natan.  Its Khovanov complex is the
bracket of the planar word of the layers, moved by the signs of the crossings.

## Main definitions

* `FoamCat.directedDiagram`: the oriented tangle diagram of directed layers.

## Main results

* `FoamCat.isDirected_layersStart`: the strands of the layers direct the diagram.
* `FoamCat.signCount_layersStart`: its crossings have the signs of those of the layers.
* `FoamCat.nonempty_wordComplex_iso_dottedKhovanovComplex`: the Khovanov complex of the layers.
-/

open BarNatan CategoryTheory Diagram.Layered FoamCat.WordIsotopy TemperleyLiebB

noncomputable section

namespace FoamCat

variable {r : ℕ}

/-- Whether the strand at the place `i` of a word runs upwards. -/
def upAt (X : List (TangleStrand r)) (i : ℕ) : Bool := (X[i]?).elim false Prod.snd

/-- The strands of two words side by side. -/
theorem upAt_append (X Y : List (TangleStrand r)) (i : ℕ) :
    upAt (X ++ Y) i = if i < X.length then upAt X i else upAt Y (i - X.length) := by
  rw [upAt, List.getElem?_append]
  split_ifs <;> rfl

/-- Whether a strand enters the square at an end, the strands `X` being below and `Y` above it. -/
def sideStart (X Y : List (TangleStrand r)) {a b : ℕ} : Fin a ⊕ Fin b → Bool :=
  Sum.elim (fun i => upAt X i) fun j => !upAt Y j

/-- The same, for the ends numbered counterclockwise from the lower left corner. -/
def endStart (X Y : List (TangleStrand r)) (a b : ℕ) (q : Fin (a + b)) : Bool :=
  if (q : ℕ) < a then upAt X q else !upAt Y (a + b - 1 - q)

/-- The two numberings of the ends give the same directions. -/
theorem endStart_boundaryEquiv (X Y : List (TangleStrand r)) {a b : ℕ} (z : Fin a ⊕ Fin b) :
    endStart X Y a b (boundaryEquiv a b z) = sideStart X Y z := by
  rw [endStart, val_boundaryEquiv]
  rcases z with i | j
  · simp [boundaryPos, sideStart]
  · have h : boundaryPos (Sum.inr j : Fin a ⊕ Fin b) = a + (b - 1 - j) := rfl
    have h' : a + b - 1 - boundaryPos (Sum.inr j : Fin a ⊕ Fin b) = j := by omega
    rw [if_neg (by omega), h']
    rfl

section Outer

variable {a b : ℕ} {X Y : List (TangleStrand r)} {T : TangleDiagram (a + b)}

variable (X Y T) in
/-- The directions of a diagram whose crossings lie on arcs to the ends, from those at the ends. -/
def outerStart : T.MarkedPoint → Bool :=
  Sum.elim (endStart X Y a b) fun y =>
    (T.arcs.pair (.inr y)).elim (fun q => !endStart X Y a b q) fun _ => false

/-- The ends direct a diagram when every strand starts at one of its two ends. -/
theorem isDirected_outerStart (h₁ : ∀ y, ∃ q, T.arcs.pair (.inr y) = .inl q)
    (h₂ : ∀ q q', T.arcs.pair (.inl q) = .inl q' → endStart X Y a b q' = !endStart X Y a b q)
    (h₃ : ∀ c p q q', T.arcs.pair (.inr ⟨c, p⟩) = .inl q → T.arcs.pair (.inr ⟨c, p + 2⟩) = .inl q' →
      endStart X Y a b q' = !endStart X Y a b q) :
    T.IsDirected (outerStart X Y T) where
  pair x := by
    rcases x with q | y
    · rcases h : T.arcs.pair (.inl q) with q' | y
      · exact h₂ q q' h
      · have h' : T.arcs.pair (.inr y) = .inl q := h ▸ T.arcs.pair_pair _
        simp [outerStart, h']
    · obtain ⟨q, h⟩ := h₁ y
      simp [outerStart, h]
  opp c p := by
    obtain ⟨q, h⟩ := h₁ ⟨c, p⟩
    obtain ⟨q', h'⟩ := h₁ ⟨c, p + 2⟩
    simp [outerStart, h, h', h₃ c p q q' h h']

/-- Crossingless strands. -/
theorem isDirected_flat (D : TemperleyLiebB.Diagram a b)
    (h : ∀ z, sideStart X Y (D.1 z) = !sideStart X Y z) :
    (TangleDiagram.ofArcs (isDrawable_flatArcs D) Fin.elim0).IsDirected (outerStart X Y _) := by
  refine isDirected_outerStart (fun y => y.1.elim0) (fun q q' hq => ?_) fun c => c.elim0
  obtain rfl : boundaryEquiv a b (D.1 ((boundaryEquiv a b).symm q)) = q' := Sum.inl_injective hq
  rw [endStart_boundaryEquiv, h, ← endStart_boundaryEquiv, Equiv.apply_symm_apply]

end Outer

/-- A cap joins two strands of opposite directions, the others going on. -/
theorem sideStart_capAt {n i : ℕ} (hi : i ≤ n) {X Y : List (TangleStrand r)}
    (h : upAt X (i + 1) = !upAt X i)
    (h' : ∀ k : Fin n, upAt X (skipTwo i k : Fin (n + 2)) = upAt Y k)
    (z : Fin (n + 2) ⊕ Fin n) :
    sideStart X Y ((Diagram.capAt i hi).1 z) = !sideStart X Y z := by
  change sideStart X Y (capAtPartner i hi z) = _
  rcases z with k | k
  · obtain rfl | rfl | ⟨k, rfl⟩ := eq_or_eq_or_exists_skipTwo hi k
    · rw [capAtPartner_inl_left hi]
      exact h
    · rw [capAtPartner_inl_right hi]
      simp [sideStart, h]
    · rw [capAtPartner_inl_skipTwo hi]
      simp [sideStart, h']
  · rw [capAtPartner_inr]
    simp [sideStart, h']

/-- A cup joins two strands of opposite directions, the others going on. -/
theorem sideStart_cupAt {n i : ℕ} (hi : i ≤ n) {X Y : List (TangleStrand r)}
    (h : upAt Y (i + 1) = !upAt Y i)
    (h' : ∀ k : Fin n, upAt Y (skipTwo i k : Fin (n + 2)) = upAt X k)
    (z : Fin n ⊕ Fin (n + 2)) :
    sideStart X Y ((Diagram.cupAt i hi).1 z) = !sideStart X Y z := by
  have e : ∀ w : Fin (n + 2) ⊕ Fin n, sideStart X Y w.swap = !sideStart Y X w := by
    rintro (w | w) <;> simp [sideStart]
  change sideStart X Y ((Diagram.capAt i hi).1 z.swap).swap = _
  rw [e, sideStart_capAt hi h h', ← e, Sum.swap_swap]

section Cross

variable {n i : ℕ} {X Y : List (TangleStrand r)} (h : i + 1 < n) (o : Bool)

/-- Two strands cross, the others going on. -/
theorem isDirected_cross (h₁ : upAt Y i = upAt X (i + 1)) (h₂ : upAt Y (i + 1) = upAt X i)
    (h₃ : ∀ k, k ≠ i → k ≠ i + 1 → upAt Y k = upAt X k) :
    (TangleDiagram.ofArcs (isDrawable_crossingArcs i h) fun _ => o).IsDirected
      (outerStart X Y _) := by
  refine isDirected_outerStart (fun _ => ⟨_, rfl⟩) (fun q q' hq => ?_) fun c p q q' hq hq' => ?_
  · change crossingPair i h (.inl q) = _ at hq
    unfold crossingPair at hq
    dsimp only at hq
    split_ifs at hq with h₄ h₅ h₆ h₇
    obtain rfl := Sum.inl_injective hq
    have hq := q.2
    have hr : ((q.rev : Fin (n + n)) : ℕ) = n + n - 1 - q := by rw [Fin.val_rev]; omega
    rw [endStart, endStart, hr]
    by_cases hn : (q : ℕ) < n
    · rw [if_neg (by omega), if_pos hn, show n + n - 1 - (n + n - 1 - q) = (q : ℕ) by omega,
        h₃ _ h₄ h₅]
    · rw [if_pos (by omega), if_neg hn, h₃ _ (by omega) (by omega), Bool.not_not]
  · obtain rfl := Sum.inl_injective hq
    obtain rfl := Sum.inl_injective hq'
    have e₁ : n + n - 1 - (n + n - 2 - i) = i + 1 := by omega
    have e₂ : n + n - 1 - (n + n - 1 - i) = i := by omega
    have e₃ : ¬ n + n - 2 - i < n := by omega
    have e₄ : ¬ n + n - 1 - i < n := by omega
    have e₅ : i < n := by omega
    fin_cases p <;> simp [endStart, e₁, e₂, e₃, e₄, e₅, h, h₁, h₂]

/-- The sign of a crossing. -/
theorem signCount_cross (ε : ℤ) :
    (TangleDiagram.ofArcs (isDrawable_crossingArcs i h) fun _ => o).signCount
      (outerStart X Y _) ε =
      if (if (upAt X i == upAt X (i + 1)) != o then (1 : ℤ) else -1) = ε then 1 else 0 := by
  refine (Finset.card_filter _ _).trans ((Fin.sum_univ_one _).trans ?_)
  have e (b c : Bool) : ((!b) == !c) = (b == c) := by cases b <;> cases c <;> rfl
  have e₀ : endStart X Y n n ⟨i, by omega⟩ = upAt X i := if_pos (by simp; omega)
  have e₁ : endStart X Y n n ⟨i + 1, by omega⟩ = upAt X (i + 1) := if_pos h
  rw [← e (upAt X i), ← e₀, ← e₁]
  rfl

end Cross

/-! ### Layers -/

/-- The strands beside a cup or a cap. -/
theorem upAt_skipTwo (P Q : List (TangleStrand r)) (x y : TangleStrand r) {n : ℕ} (k : Fin n) :
    upAt (P ++ [x, y] ++ Q) (skipTwo P.length k : Fin (n + 2)) = upAt (P ++ [] ++ Q) k := by
  rw [skipTwo_val, List.append_assoc, List.append_assoc, upAt_append P ([x, y] ++ Q),
    upAt_append P ([] ++ Q)]
  split_ifs with h₁ h₂
  · rfl
  · omega
  · rw [show (k : ℕ) + 2 - P.length = k - P.length + 2 by omega]
    rfl

section Layer

variable {n : ℕ} (l : TangleLayer r)

/-- The strands below a layer. -/
abbrev lowerStrands : List (TangleStrand r) := l.dom TangleStrand.reverse PEmpty.elim

/-- The strands above a layer. -/
abbrev upperStrands : List (TangleStrand r) := l.cod TangleStrand.reverse PEmpty.elim

/-- The strands of a layer direct the diagram of its piece. -/
theorem isDirected_piece (h : (PlanarPiece.ofLayer l).place + (PlanarPiece.ofLayer l).ins ≤ n)
    (hn : (lowerStrands l).length = n) :
    (pieceDiagram n (.ofLayer l) h).IsDirected
      (outerStart (lowerStrands l) (upperStrands l) _) := by
  obtain ⟨P, f | x | x | ⟨x, y, o⟩, Q⟩ := l
  · exact f.elim
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨P.length + Q.length, hn.symm.trans (by
      simp [Layer.dom, Piece.dom, Nat.add_assoc])⟩
    refine isDirected_flat (Diagram.capAt P.length _) (sideStart_capAt _ ?_ fun k => ?_)
    · simp [upAt, Layer.dom, Piece.dom, TangleStrand.reverse]
    · exact upAt_skipTwo P Q _ _ k
  · refine isDirected_flat (Diagram.cupAt P.length _) (sideStart_cupAt _ ?_ fun k => ?_)
    · simp [upAt, Layer.cod, Piece.cod, TangleStrand.reverse]
    · exact upAt_skipTwo P Q _ _ k
  · refine isDirected_cross (i := P.length) _ _ ?_ ?_ fun k h₁ h₂ => ?_
    · simp [upAt, Layer.dom, Layer.cod, Piece.dom, Piece.cod]
    · simp [upAt, Layer.dom, Layer.cod, Piece.dom, Piece.cod]
    · simp only [Layer.dom, Layer.cod, Piece.dom, Piece.cod, List.append_assoc]
      rw [upAt_append P ([y, x] ++ Q), upAt_append P ([x, y] ++ Q)]
      split_ifs with h₃
      · rfl
      · obtain ⟨j, hj⟩ : ∃ j, k - P.length = j + 2 := ⟨k - P.length - 2, by omega⟩
        rw [hj]
        rfl

/-- A layer has one crossing or none. -/
theorem signCount_piece (h : (PlanarPiece.ofLayer l).place + (PlanarPiece.ofLayer l).ins ≤ n)
    (ε : ℤ) : (pieceDiagram n (.ofLayer l) h).signCount
      (outerStart (lowerStrands l) (upperStrands l) _) ε = crossingCount ε [l] := by
  obtain ⟨P, f | x | x | ⟨x, y, o⟩, Q⟩ := l
  · exact f.elim
  · exact Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun c => c.elim0)
  · exact Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun c => c.elim0)
  · refine (signCount_cross (i := P.length) _ _ ε).trans ?_
    have e : (if (x.2 == y.2) != !o then (1 : ℤ) else -1) = crossingSign x y o := by
      unfold crossingSign
      cases x.2 <;> cases y.2 <;> cases o <;> rfl
    have e₀ : upAt (lowerStrands (P, .inr (.inr (.inr (x, y, o))), Q)) P.length = x.2 := by
      simp [upAt, Layer.dom, Piece.dom]
    have e₁ : upAt (lowerStrands (P, .inr (.inr (.inr (x, y, o))), Q)) (P.length + 1) = y.2 := by
      simp [upAt, Layer.dom, Piece.dom]
    rw [e₀, e₁, e]
    simp [crossingCount, List.countP_cons]

end Layer

/-! ### Sequences of layers -/

/-- The directions of the arcs between a tangle and one above it, with the strands `X` below, `Y`
between them and `Z` above. -/
def stackStart (X Y Z : List (TangleStrand r)) (a b c : ℕ) :
    ArcEnd (Fin 2) (stackSizes a b c) (a + c) → Bool
  | .inl q => endStart X Z a c q
  | .inr ⟨⟨0, _⟩, p⟩ => !endStart Y Z b c p
  | .inr ⟨⟨1, _⟩, p⟩ => !endStart X Y a b p

/-- Each arc between the two tangles starts at one of its ends. -/
theorem stackStart_stackPair (X Y Z : List (TangleStrand r)) (a b c : ℕ)
    (x : ArcEnd (Fin 2) (stackSizes a b c) (a + c)) :
    stackStart X Y Z a b c (stackPair a b c x) = !stackStart X Y Z a b c x := by
  rcases x with q | ⟨⟨_ | _ | i, hi⟩, p⟩
  · by_cases h : (q : ℕ) < a
    · simp [stackPair, stackStart, endStart, h]
    · have e : b + c - 1 - (b + (q - a)) = a + c - 1 - q := by omega
      simp [stackPair, stackStart, endStart, h, e]
  · have hp : (p : ℕ) < b + c := p.2
    by_cases h : (p : ℕ) < b
    · have e : a + b - 1 - (a + (b - 1 - p)) = p := by omega
      simp [stackPair, stackStart, endStart, h, e]
    · have e : a + c - 1 - (a + (p - b)) = b + c - 1 - p := by omega
      simp [stackPair, stackStart, endStart, h, e]
  · have hp : (p : ℕ) < a + b := p.2
    by_cases h : (p : ℕ) < a
    · simp [stackPair, stackStart, endStart, h]
    · have e : a + b - 1 - p < b := by omega
      simp [stackPair, stackStart, endStart, h, e]
  · omega

/-- The directions of the strands of directed layers. -/
def layersStart (Z : List (TangleStrand r)) : (n : ℕ) → (X : List (TangleStrand r)) →
    (ls : List (TangleLayer r)) → (h : Fits n (ls.map .ofLayer)) →
      (planarDiagram n (ls.map .ofLayer) h).MarkedPoint → Bool
  | _, X, [], _ => outerStart X Z _
  | n, X, l :: ls, h => ArcDiagram.wireStart
      (T := diagramPair (planarDiagram _ (ls.map .ofLayer) h.2) (pieceDiagram n (.ofLayer l) h.1))
      (stackStart X (upperStrands l) Z _ _ _) fun
        | ⟨0, _⟩ => layersStart Z _ (upperStrands l) ls h.2
        | ⟨1, _⟩ => outerStart X (upperStrands l) (pieceDiagram n (.ofLayer l) h.1)

/-- At the ends these are the directions of the strands below and above. -/
theorem layersStart_inl (Z : List (TangleStrand r)) : ∀ (n : ℕ) (X : List (TangleStrand r))
    (ls : List (TangleLayer r)) (h : Fits n (ls.map .ofLayer)) (q : Fin (n + _)),
      layersStart Z n X ls h (.inl q) = endStart X Z _ _ q
  | _, _, [], _, _ => rfl
  | _, _, _ :: _, _, _ => rfl

/-- **The strands of directed layers direct the diagram.** -/
theorem isDirected_layersStart {Z : List (TangleStrand r)} : ∀ {n : ℕ} {X : List (TangleStrand r)}
    {ls : List (TangleLayer r)} (h : Fits n (ls.map .ofLayer)), IsDiagram X ls Z → X.length = n →
      (planarDiagram n (ls.map .ofLayer) h).IsDirected (layersStart Z n X ls h)
  | n, X, [], h, hd, hn => by
    obtain rfl : X = Z := hd
    refine isDirected_flat _ ?_
    rintro (i | i)
    · rfl
    · exact (Bool.not_not _).symm
  | n, X, l :: ls, h, hd, hn => by
    obtain ⟨rfl, hd⟩ := hd
    refine ArcDiagram.isDirected_wireStart _ (stackStart_stackPair _ _ _ _ _ _) ?_ ?_
    · rintro ⟨_ | _ | i, hi⟩
      · exact isDirected_layersStart h.2 hd ((length_layer_cod l).trans (congrArg _ hn))
      · exact isDirected_piece l h.1 hn
      · omega
    · rintro ⟨_ | _ | i, hi⟩ p
      · exact congrArg not (layersStart_inl _ _ _ _ h.2 p).symm
      · rfl
      · omega

/-- **The crossings of a sign.** -/
theorem signCount_layersStart {Z : List (TangleStrand r)} (ε : ℤ) : ∀ {n : ℕ}
    {X : List (TangleStrand r)} {ls : List (TangleLayer r)} (h : Fits n (ls.map .ofLayer)),
      IsDiagram X ls Z → (planarDiagram n (ls.map .ofLayer) h).signCount
        (layersStart Z n X ls h) ε = crossingCount ε ls
  | n, X, [], h, hd => Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun c => c.elim0)
  | n, X, l :: ls, h, hd => by
    obtain ⟨rfl, hd⟩ := hd
    refine (ArcDiagram.signCount_wireStart _ ε).trans ((Fin.sum_univ_two _).trans ?_)
    refine (congrArg₂ _ (signCount_layersStart ε h.2 hd) (signCount_piece l h.1 ε)).trans ?_
    rw [Nat.add_comm]
    exact (List.countP_append (l₁ := [l])).symm

/-- Directed layers have room, and end on their upper strands. -/
theorem fits_map_ofLayer {Z : List (TangleStrand r)} : ∀ {X : List (TangleStrand r)}
    {ls : List (TangleLayer r)}, IsDiagram X ls Z → Fits X.length (ls.map .ofLayer) ∧
      wordAfter X.length (ls.map .ofLayer) = Z.length
  | _, [], rfl => ⟨trivial, rfl⟩
  | _, l :: ls, ⟨e, hd⟩ => by
    subst e
    have h := fits_map_ofLayer hd
    rw [length_layer_cod] at h
    refine ⟨⟨?_, h.1⟩, h.2⟩
    rw [← length_eq_place (g := l.2.1) (b := l.2.2), ← length_dom (a := l.1) (b := l.2.2)]
    simp [Layer.dom]

/-- The directions at the ends of a tangle with the strands `X` below and `Z` above,
counterclockwise from the lower left corner: `true` where a strand enters. -/
def strandEnds (X Z : List (TangleStrand r)) : List Bool :=
  X.map Prod.snd ++ (Z.map fun x => !x.2).reverse

/-- The directions at the ends, as a list. -/
theorem endStart_eq_get (X Z : List (TangleStrand r)) {b : ℕ} (hb : b = Z.length)
    (h : X.length + b = (strandEnds X Z).length) (q : Fin (X.length + b)) :
    endStart X Z X.length b q = (strandEnds X Z).get (q.cast h) := by
  subst hb
  obtain ⟨i, hi⟩ := q
  have hi' : i < (X.map Prod.snd ++ (Z.map fun x => !x.2).reverse).length := by simpa using hi
  change (if i < X.length then upAt X i else !upAt Z (X.length + Z.length - 1 - i)) =
    (X.map Prod.snd ++ (Z.map fun x => !x.2).reverse)[i]'hi'
  by_cases hX : i < X.length
  · simp [upAt, hX]
  · have e : X.length + Z.length - 1 - i = Z.length - 1 - (i - X.length) := by omega
    have e' : Z.length - 1 - (i - X.length) < Z.length := by omega
    rw [if_neg hX, e, upAt, List.getElem?_eq_getElem e',
      List.getElem_append_right (by simpa using hX)]
    simp

/-- **The oriented tangle diagram of directed layers.** -/
def directedDiagram {X Z : List (TangleStrand r)} {ls : List (TangleLayer r)}
    (h : IsDiagram X ls Z) : OrientedTangleDiagram (strandEnds X Z) :=
  (planarDiagram X.length (ls.map .ofLayer) (fits_map_ofLayer h).1).orient
    (isDirected_layersStart _ h rfl) (by simp [strandEnds, (fits_map_ofLayer h).2]) fun q =>
      (layersStart_inl _ _ _ _ _ q).trans (endStart_eq_get X Z (fits_map_ofLayer h).2 _ q)

/-! ### Complexes -/

variable (k : Type) [CommRing k]

variable {k} in
/-- A complex with its number of ends renamed along an equality. -/
def castEnds {a b : ℕ} (h : a = b) (X : TangleKom k a) : TangleKom k b := h ▸ X

/-- The Khovanov complex of a directed diagram from the complexes of its crossings. -/
theorem nonempty_crossingsComplex_iso_orient [Nontrivial k] {N : ℕ} {T : TangleDiagram N}
    {σ : T.MarkedPoint → Bool} (h : T.IsDirected σ) {s : List Bool} (hN : N = s.length)
    (hs : ∀ q : Fin N, σ (.inl q) = s.get (q.cast hN)) {X : TangleKom k N}
    (e : X.1 ≅ T.crossingsComplex k) (lo : LinearOrder (T.orient h hN hs).Crossing)
    (so : LinearOrder (T.orient h hN hs).State) :
    Nonempty ((castEnds hN (X.shift (-T.signCount σ (-1))
        (T.signCount σ 1 - 2 * T.signCount σ (-1)))).1 ≅
      (dottedKhovanovComplex k (T.orient h hN hs) lo so).obj) := by
  subst hN
  obtain ⟨f⟩ := nonempty_dottedKhovanovComplex_iso_crossingsComplex k (T.orient h rfl hs) lo so
  exact ⟨shiftMapIso (Y := ⟨T.crossingsComplex k, boundedAbove_boundedAboveOperation _ _ _ _ _⟩)
    e _ _ ≪≫ f.symm⟩

/-- **The Khovanov complex of directed layers** is the bracket of their planar word, moved by the
signs of the crossings. -/
theorem nonempty_wordComplex_iso_dottedKhovanovComplex [Nontrivial k] {X Z : List (TangleStrand r)}
    {ls : List (TangleLayer r)} (h : IsDiagram X ls Z) {n : ℕ} (hn : X.length = n)
    (hN : n + wordAfter n (ls.map .ofLayer) = (strandEnds X Z).length)
    (lo : LinearOrder (directedDiagram h).Crossing) (so : LinearOrder (directedDiagram h).State) :
    Nonempty ((castEnds hN ((wordComplex k n (ls.map .ofLayer)).shift
        (-crossingCount (-1) ls) (crossingCount 1 ls - 2 * crossingCount (-1) ls))).1 ≅
      (dottedKhovanovComplex k (directedDiagram h) lo so).obj) := by
  subst hn
  obtain ⟨e⟩ := nonempty_wordComplex_iso_crossingsComplex k (fits_map_ofLayer h).1
  have := nonempty_crossingsComplex_iso_orient k (isDirected_layersStart _ h rfl) _
    (fun q => (layersStart_inl _ _ _ _ _ q).trans
      (endStart_eq_get X Z (fits_map_ofLayer h).2 hN q)) e lo so
  rwa [signCount_layersStart _ _ h, signCount_layersStart _ _ h] at this

end FoamCat
