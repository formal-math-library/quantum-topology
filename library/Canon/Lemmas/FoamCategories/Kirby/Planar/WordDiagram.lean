/-
The Bar-Natan bracket of a planar word is that of its tangle diagram.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.WordDiagram
import Canon.Lemmas.FoamCategories.Kirby.ShiftLaws
import Canon.Lemmas.FoamCategories.Kirby.WordMoves

/-!
# The tangle diagram of a planar word

The pieces of a planar word, stacked with the first lowest, make up a tangle diagram.  The bracket
of the word, which is made by stacking complexes, is the formal complex of the cube of smoothings
of this diagram.

## Main definitions

* `FoamCat.planarDiagram`: the tangle diagram of a planar word.

## Main results

* `FoamCat.nonempty_wordComplex_iso_cubeComplex`: its bracket is the complex of the word.
-/

open CategoryTheory BarNatan

noncomputable section

namespace BarNatan

/-- A tangle diagram with the arcs `A` in which the bits `o` tell the over strands.  Its regions are
chosen among the possible ones. -/
def TangleDiagram.ofArcs {m N : ℕ} {A : ArcDiagram (Fin m) (fun _ => 4) N} (hA : A.IsDrawable)
    (o : Fin m → Bool) : TangleDiagram N where
  numCrossings := m
  arcs := A
  oddOver := o
  regions := hA.exists_isRegions.choose
  region := hA.exists_isRegions.choose_spec.choose
  base := hA.exists_isRegions.choose_spec.choose_spec.choose
  sides := hA.exists_isRegions.choose_spec.choose_spec.choose_spec.choose
  isRegions := hA.exists_isRegions.choose_spec.choose_spec.choose_spec.choose_spec

/-- **The complex of a composite diagram** is composed from those of its parts. -/
theorem ArcDiagram.nonempty_crossingsComplex_wireAct (R : Type) [CommRing R] {d N : ℕ}
    {ks : Fin d → ℕ} (D : ArcDiagram (Fin d) ks N) (hD : D.IsDrawable)
    (T : ∀ i, TangleDiagram (ks i)) :
    Nonempty ((D.wireAct hD T).crossingsComplex R ≅
      boundedAboveOperation (D.shiftedDotOp hD) (isSlotAdditive_shiftedDotOp R D hD) (Or.inl rfl)
        (fun i => (T i).crossingsComplex R)
        fun _ => boundedAbove_boundedAboveOperation _ _ _ _ _) :=
  nonempty_boundedAboveOperation_compose D hD (fun i => (T i).arcs) (fun i => (T i).planar)
    finSigmaFinEquiv (fun _ => rfl) (D.wireAct hD T).arcs (D.wireAct hD T).planar
    (fun x => congrArg (fun y => reindexEnd finSigmaFinEquiv ((D.subst fun i => (T i).arcs).pair y))
      (reindexEndSymm_reindexEnd finSigmaFinEquiv x)) rfl (Or.inl rfl)
    (fun i j => crossingBracket R ((T i).oddOver j))
    (fun _ _ => boundedAbove_crossingBracket R _) _ _ fun _ => HEq.rfl

end BarNatan

namespace FoamCat

/-- The tangle diagram of a piece with room among `n` strands. -/
def pieceDiagram (n : ℕ) : (p : PlanarPiece) → p.place + p.ins ≤ n → TangleDiagram (n + p.after n)
  | .cup i, h => .ofArcs (isDrawable_flatArcs (TemperleyLiebB.Diagram.cupAt i h)) Fin.elim0
  | .cap i, h => .ofArcs (isDrawable_flatArcs (capDiagram n i h)) Fin.elim0
  | .cross i o, h => .ofArcs (isDrawable_crossingArcs i h) fun _ => !o

/-- An upper and a lower tangle diagram. -/
def diagramPair {a b c : ℕ} (S : TangleDiagram (b + c)) (T : TangleDiagram (a + b)) :
    ∀ i, TangleDiagram (stackSizes a b c i)
  | ⟨0, _⟩ => S
  | ⟨1, _⟩ => T

/-- **The tangle diagram of a planar word** whose pieces have room: they are placed one above
another, the first lowest. -/
def planarDiagram : (n : ℕ) → (w : List PlanarPiece) → Fits n w → TangleDiagram (n + wordAfter n w)
  | n, [], _ => .ofArcs (isDrawable_flatArcs (TemperleyLiebB.Diagram.id n)) Fin.elim0
  | n, p :: w, h => (stackArcs n (p.after n) (wordAfter (p.after n) w)).wireAct
      (isDrawable_stackArcs _ _ _)
      (diagramPair (planarDiagram (p.after n) w h.2) (pieceDiagram n p h.1))

variable (k : Type) [CommRing k]

/-- The complex of a crossingless tangle. -/
theorem nonempty_single_iso {a b : ℕ} (D : TemperleyLiebB.Diagram a b) :
    Nonempty ((TangleKom.single (k := k) (Smoothing.ofDiagram D) 0 0).1 ≅
      (TangleDiagram.ofArcs (isDrawable_flatArcs D) Fin.elim0).crossingsComplex k) := by
  obtain ⟨e⟩ := nonempty_boundedAboveOperation_isEmpty (c := ComplexShape.up ℤ)
    (ArcDiagram.isSlotAdditive_shiftedDotOp k _ (isDrawable_flatArcs D)) (Or.inl rfl)
    (fun i : Fin 0 => crossingBracket k (Fin.elim0 i)) fun _ => boundedAbove_crossingBracket k _
  exact ⟨oneSummandMapIso 0 (flatArcsObjIso D _).symm ≪≫ e.symm⟩

/-- The complex of a piece. -/
theorem nonempty_pieceComplex_iso (n : ℕ) : ∀ (p : PlanarPiece) (h : p.place + p.ins ≤ n),
    Nonempty ((pieceComplex k n p).1 ≅ (pieceDiagram n p h).crossingsComplex k)
  | .cup i, h => by
    rw [pieceComplex, dif_pos (show i ≤ n from h)]
    exact nonempty_single_iso k _
  | .cap i, h => by
    rw [pieceComplex, dif_pos (show i + 1 < n from h)]
    exact nonempty_single_iso k _
  | .cross i o, h => by
    have h' : i + 1 < n := h
    rw [pieceComplex, dif_pos h']
    have hpq : (ComplexShape.up ℤ).Rel 0 1 := by simp
    have := additive_mapMat (oneHoleOp (R := k) (crossingArcs (n := n) i h')
      (isDrawable_crossingArcs i h'))
    obtain ⟨eC⟩ := nonempty_mapped_holeEdge_iso (R := k) (Or.inl rfl) i h' (!o) 0 hpq
    have : (Functor.pi' (fun _ : Fin 1 => 𝟭 (ShiftedDotted k 4)) ⋙
        (crossingArcs (n := n) i h').shiftedDotOp (isDrawable_crossingArcs i h')).Additive :=
      oneHoleOp_additive (R := k) _ (isDrawable_crossingArcs i h')
    obtain ⟨eU⟩ := nonempty_boundedAboveOperation_unique
      (ArcDiagram.isSlotAdditive_shiftedDotOp k _ (isDrawable_crossingArcs (n := n) i h'))
      (Or.inl rfl) (crossingBracket k (!o)) (boundedAbove_crossingBracket k (!o))
    exact ⟨eC.symm ≪≫ eU.symm⟩

/-- The complex of a planar word is composed from those of its crossings. -/
theorem nonempty_wordComplex_iso_crossingsComplex : ∀ {n : ℕ} {w : List PlanarPiece} (h : Fits n w),
    Nonempty ((wordComplex k n w).1 ≅ (planarDiagram n w h).crossingsComplex k)
  | _, [], _ => nonempty_single_iso k _
  | n, p :: w, h => by
    obtain ⟨e⟩ := nonempty_wordComplex_iso_crossingsComplex h.2
    obtain ⟨f⟩ := nonempty_pieceComplex_iso k n p h.1
    obtain ⟨g⟩ := ArcDiagram.nonempty_crossingsComplex_wireAct k
      (stackArcs n (p.after n) (wordAfter (p.after n) w)) (isDrawable_stackArcs _ _ _)
      (diagramPair (planarDiagram (p.after n) w h.2) (pieceDiagram n p h.1))
    refine ⟨boundedAboveMapIso (hF := isSlotAdditive_stackOp) (hc := Or.inl rfl) _ _ ?_ ≪≫ g.symm⟩
    rintro ⟨s, hs⟩
    match s, hs with
    | 0, _ => exact e
    | 1, _ => exact f

/-- **The bracket of a planar word is Bar-Natan's bracket of its tangle diagram**: the formal
complex of the cube of smoothings of the diagram, a smoothing of height `h` being in degree `h` with
the shift `h`.  The Khovanov complex of the diagram, oriented in any way, is the complex of the same
cube, moved by the signs of the crossings (`BarNatan.dottedKhovanovComplexIso`). -/
theorem nonempty_wordComplex_iso_cubeComplex [Nontrivial k] {n : ℕ} {w : List PlanarPiece}
    (h : Fits n w) {T : TangleDiagram (n + wordAfter n w)} (hT : T.CodeIso (planarDiagram n w h))
    (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) :
    Nonempty ((wordComplex k n w).1 ≅
      cubeComplex (T.dottedEdge k 0) (T.isCommCube_dottedEdge k 0) lo so 0) := by
  let so' : LinearOrder (planarDiagram n w h).State :=
    LinearOrder.lift' _ (Fintype.equivFin (planarDiagram n w h).State).injective
  obtain ⟨e⟩ := nonempty_wordComplex_iso_crossingsComplex k h
  obtain ⟨e₁⟩ := (planarDiagram n w h).nonempty_cubeComplex_iso_crossingsComplex k 0 0
    Fin.instLinearOrder so'
  obtain ⟨e₂⟩ := hT.nonempty_dottedCubeComplex_iso (R := k) (c := 0) rfl (shift := 0) rfl lo so
    Fin.instLinearOrder so'
  obtain ⟨z⟩ := nonempty_shift_zero (⟨(planarDiagram n w h).crossingsComplex k,
    boundedAbove_boundedAboveOperation _ _ _ _ _⟩ : TangleKom k _)
  exact ⟨e ≪≫ z.symm ≪≫ e₁.symm ≪≫ ((ObjectProperty.ι _).mapIso e₂).symm⟩

end FoamCat

end
