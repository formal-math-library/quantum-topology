import Canon.Bridge.Proofs.BorderedKnot.SlabWordCode
import Canon.Lemmas.Checks.SlicedSigns
import Canon.Lemmas.FoamCategories.Sl2.SmoothedStrands

/-!
# Slices that follow the strands of a sliced diagram

The proofs read a link diagram as a word of slices, from the bottom up, and build its code slice by
slice.  The official sliced diagrams are rows of elementary pieces, with directions on the lines
between them, and their code is read off by following the strands.  If the code of the slices
follows the strands of a directed sliced diagram and has as many free circles, then both codes are
the same up to the numbering of the crossings.

## Main results

* `exists_isIso`: slices that follow the strands of a directed sliced diagram draw its code.
-/

namespace Published2.Links.SlicedSlices

open Canon Canon.SlicedTangle Canon.SlicedTangle.PartialCode
open _root_.Diagram _root_.Diagram.Sliced

variable {W : List (List Elementary)} {o : List (List Bool)}

/-- The direction at a point of a line of a directed sliced diagram, as an end of a slice. -/
def pointEnd (o : List (List Bool)) (x : ℕ × ℕ) : TangleEnd Unit :=
  ((), (o.getD x.1 []).getD x.2 false)

/-- Whether the strand at the end of a piece enters it. -/
theorem along_endOf (o : List (List Bool)) (P : Sliced.Piece) (side : Bool) (loc : ℕ) :
    along o (P.endOf side loc) =
      if side then !(pointEnd o (P.upperPoint loc)).2 else (pointEnd o (P.lowerPoint loc)).2 := by
  cases side <;> rfl

/-- The directions of a diagram fit its pieces. -/
theorem oriented_piece (ho : IsOrientation W o) {P : Sliced.Piece} (hP : P.Mem W) :
    P.Oriented (pointEnd o) := by
  have key : ∀ side loc, loc < P.kind.ends side →
      along o (P.endOf (P.kind.through (side, loc)).1 (P.kind.through (side, loc)).2) =
        !along o (P.endOf side loc) := fun side loc hl => by
    rw [← hP.exit_endOf hl, Checks.SlicedSigns.along_exit ho (hP.isEnd hl)]
  obtain ⟨j, l, e, r⟩ := P
  cases e
  case id =>
    have h₀ := key false 0 (by simp [Elementary.ends])
    simp only [along_endOf, Elementary.through] at h₀
    exact Prod.ext rfl (by simpa using h₀.symm)
  case max =>
    have h₀ := key false 0 (by simp [Elementary.ends])
    simp only [along_endOf, Elementary.through] at h₀
    exact Prod.ext rfl (by simpa [TangleEnd.flip] using h₀)
  case min =>
    have h₀ := key true 0 (by simp [Elementary.ends])
    simp only [along_endOf, Elementary.through] at h₀
    exact Prod.ext rfl (by simpa [TangleEnd.flip] using h₀)
  all_goals
    have h₀ := key false 0 (by simp [Elementary.ends])
    have h₁ := key false 1 (by simp [Elementary.ends])
    simp only [along_endOf, Elementary.through] at h₀ h₁
    exact ⟨Prod.ext rfl (by simpa using h₀.symm), Prod.ext rfl (by simpa using h₁.symm)⟩

/-- The crossing pieces of a word are the crossings of its code. -/
theorem exists_crossingEquiv {cs : List Sliced.Piece}
    (hcs : ((wordPieces 0 W).filter fun P => P.kind.isCross) = cs) :
    ∃ e : Fin cs.length ≃ Fin ((dartEnds W).length / 4),
      ∀ c : Fin cs.length, dartEnd W (e c, 0) = cs[c.1].endOf false 0 ∧
        dartEnd W (e c, 1) = cs[c.1].endOf false 1 ∧
        dartEnd W (e c, 2) = cs[c.1].endOf true 1 ∧
        dartEnd W (e c, 3) = cs[c.1].endOf true 0 := by
  have hmem : ∀ P ∈ cs, P.Mem W ∧ P.kind.isCross = true := fun P hP => by
    rw [← hcs] at hP
    exact ⟨mem_of_mem_wordPieces (List.mem_filter.1 hP).1, (List.mem_filter.1 hP).2⟩
  have hφ : ∀ c : Fin cs.length, ∃ c' : Fin ((dartEnds W).length / 4),
      dartEnd _ (c', 0) = cs[c.1].endOf false 0 ∧ dartEnd _ (c', 1) = cs[c.1].endOf false 1 ∧
        dartEnd _ (c', 2) = cs[c.1].endOf true 1 ∧ dartEnd _ (c', 3) = cs[c.1].endOf true 0 :=
    fun c => exists_crossing_dartEnd (hmem _ (List.getElem_mem c.2)).1
      (hmem _ (List.getElem_mem c.2)).2
  choose φ hφ using hφ
  refine ⟨Equiv.ofBijective φ ⟨fun c c' h => ?_, fun c' => ?_⟩, hφ⟩
  · have h0 : cs[c.1].endOf false 0 = cs[c'.1].endOf false 0 := by
      rw [← (hφ c).1, h, (hφ c').1]
    have hl : ∀ {P : Sliced.Piece}, P.kind.isCross = true → 0 < P.kind.ends false := fun {P} h => by
      revert h; cases P.kind <;> simp [Elementary.isCross, Elementary.ends]
    obtain ⟨hc, hk⟩ := hmem _ (List.getElem_mem c.2)
    obtain ⟨hc', hk'⟩ := hmem _ (List.getElem_mem c'.2)
    have hat := hc.pieceAt_endOf (hl hk)
    rw [h0, hc'.pieceAt_endOf (hl hk')] at hat
    simp only [Option.some.injEq, Prod.mk.injEq] at hat
    have hkey : cs[c.1].key = cs[c'.1].key := Prod.ext (congrArg Prod.fst h0 :) hat.1.symm
    have hnd : (cs.map Sliced.Piece.key).Nodup :=
      hcs ▸ (nodup_key_wordPieces W 0).sublist (List.filter_sublist.map _)
    exact Fin.ext ((hnd.getElem_inj_iff (hi := by simp) (hj := by simp)).1 (by simpa using hkey))
  · obtain ⟨j, s₁, e, s₂, hrow, he, h0, -⟩ := exists_piece_dartEnd c'
    have hP : (⟨0 + j, s₁, e, s₂⟩ : Sliced.Piece) ∈ cs :=
      hcs ▸ List.mem_filter.2 ⟨mem_wordPieces_of_getElem? hrow, he⟩
    obtain ⟨i, hi, hiP⟩ := List.mem_iff_getElem.1 hP
    refine ⟨⟨i, hi⟩, ?_⟩
    have := ((hφ ⟨i, hi⟩).1).trans (show _ = dartEnd W (c', 0) by
      simp [h0, hiP, Sliced.Piece.endOf])
    exact congrArg Prod.fst (dartEnd_injective this)

/-- A code whose darts are the ends of the crossing pieces of a word, with the same strands from one
crossing to the next one and the same directions, is the code of the slices. -/
theorem isIso_toLinkDiagram (hw : IsSliced W 0 0) {d : SlicedTangle Unit (NoCoupon Unit) [] []}
    {cs : List Sliced.Piece} (hcs : ∀ P ∈ cs, P.Mem W ∧ P.kind.isCross = true)
    (hfol : Followed W (pointEnd o) ((PartialCode.initial []).addWord d.slices d.isPath) [] cs)
    {Q : PD} {O : Q.Orientation} {f : Q.Dart → ℕ × Bool × ℕ} (hf : Function.Injective f)
    (ec : Fin cs.length ≃ Q.Crossing)
    (hec : ∀ c : Fin cs.length, f (ec c, 0) = cs[c.1].endOf false 0 ∧
      f (ec c, 1) = cs[c.1].endOf false 1 ∧ f (ec c, 2) = cs[c.1].endOf true 1 ∧
      f (ec c, 3) = cs[c.1].endOf true 0)
    (hO : ∀ d, O.out d = !along o (f d)) (hodd : ∀ c, Q.oddOver c = isNegEnd W (f (c, 0)))
    (hedge : ∀ d, f (Q.edge d) = walk W (allEnds W) (Sliced.cross (f d)))
    (hfree : ((PartialCode.initial []).addWord d.slices d.isPath).numFree = Q.loops) :
    d.linkDiagram.IsIso (Q.toLinkDiagram O) := by
  have hpiece : ∀ c : Fin cs.length, Q.isPositiveAt O (ec c) = cs[c.1].isPositive (pointEnd o) ∧
      ∀ k, f (Q.slotDart O (ec c, k)) = cs[c.1].slotEnd (pointEnd o) k := fun c => by
    obtain ⟨h0, h1, h2, h3⟩ := hec c
    obtain ⟨hP, hk⟩ := hcs _ (List.getElem_mem c.2)
    refine BorderedKnot.slotDart_piece f (ec c) h0 h1 h2 h3 ?_ ?_ ?_
    · rw [hO, h0, along_endOf]; rfl
    · rw [hO, h1, along_endOf]; rfl
    · rw [hodd, h0, isNegEnd, hP.pieceAt_endOf (by
        revert hk; cases cs[c.1].kind <;> simp [Elementary.isCross, Elementary.ends])]
      revert hk
      cases cs[c.1].kind <;> simp [Elementary.isCross]
  let E := Q.toLinkDiagram O
  let σ : Fin cs.length × Fin 4 ≃ Fin E.numCrossings × Fin 4 := ec.prodCongr (Equiv.refl _)
  let D₁ : LinkDiagram :=
    { numCrossings := cs.length
      numFreeCircles := Q.loops
      edge := σ.trans (E.edge.trans σ.symm)
      edge_edge := fun x => by simp [E.edge_edge]
      edge_ne := fun x hx => E.edge_ne (σ x) ((Equiv.symm_apply_eq σ).1 hx)
      isPositive := fun c => E.isPositive (ec c)
      edge_outgoing := fun x => by
        have h := E.edge_outgoing (σ x)
        have h' : σ (σ.symm (E.edge (σ x))) = E.edge (σ x) := σ.apply_symm_apply _
        rw [← h'] at h
        exact h }
  have hD₁ : d.linkDiagram = D₁ := by
    refine linkDiagram_eq_of_joins _ D₁ ?_ hfree fun x => ?_
    · rw [hfol.signs]
      refine List.ext_getElem (by simp [D₁]) fun i h₁ h₂ => ?_
      simp only [List.getElem_map, List.getElem_ofFn]
      exact ((hpiece ⟨i, by simpa using h₁⟩).1).symm
    · obtain ⟨y, hy, hxy, hy'⟩ := hfol.walk_eq hw hcs (x := (x.1.1, x.2)) x.1.2
      have hx₁ : x.1.1 < cs.length := x.1.2
      suffices h : D₁.edge x = (⟨y.1, hy⟩, y.2) by rw [h]; exact hxy
      refine σ.injective ?_
      show σ (σ.symm (E.edge (σ x))) = _
      rw [Equiv.apply_symm_apply]
      refine (Q.slotDart O).injective (hf ?_)
      refine (congrArg f (Q.slotDart_toLinkDiagram_edge O (σ x))).trans ((hedge _).trans ?_)
      refine ((congrArg (fun z => walk W (allEnds W) (Sliced.cross z)) ?_).trans hy').trans ?_
      · refine ((hpiece x.1).2 x.2).trans ?_
        simp [placeIn, List.getElem?_eq_getElem hx₁]
      · refine Eq.trans ?_ ((hpiece ⟨y.1, hy⟩).2 y.2).symm
        simp [placeIn, hy]
  rw [hD₁]
  exact ⟨rfl, ec, fun _ => rfl, fun x => σ.apply_symm_apply _⟩

/-- **Slices that follow the strands of a directed sliced diagram draw its code**, if they have as
many free circles. -/
theorem exists_isIso (hw : IsSliced W 0 0) (ho : IsOrientation W o)
    {d : SlicedTangle Unit (NoCoupon Unit) [] []} {cs : List Sliced.Piece}
    (hcs : ((wordPieces 0 W).filter fun P => P.kind.isCross) = cs)
    (hfol : Followed W (pointEnd o) ((PartialCode.initial []).addWord d.slices d.isPath) [] cs)
    (hfree : ((PartialCode.initial []).addWord d.slices d.isPath).numFree = (toPD W).loops) :
    ∃ O : (toPD W).Orientation, d.linkDiagram.IsIso ((toPD W).toLinkDiagram O) := by
  obtain ⟨ec, hec⟩ := exists_crossingEquiv hcs
  have hmem : ∀ P ∈ cs, P.Mem W ∧ P.kind.isCross = true := fun P hP => by
    rw [← hcs] at hP
    exact ⟨mem_of_mem_wordPieces (List.mem_filter.1 hP).1, (List.mem_filter.1 hP).2⟩
  obtain ⟨hdir, hpair⟩ := Checks.SlicedSigns.edgeFun_pairing hw ho
  generalize hD : toPD W = D at hfree ⊢
  rw [toPD_eq] at hD
  simp only [dif_pos (And.intro hw hpair)] at hD
  subst hD
  refine ⟨⟨fun d => !along o (dartEnd W d), fun d => congrArg not (hdir d),
    fun d => congrArg not (Checks.SlicedSigns.along_dartEnd_opp ho d.1 d.2), fun _ => true⟩,
    isIso_toLinkDiagram hw hmem hfol dartEnd_injective ec hec (fun _ => rfl) (fun c => ?_)
      (dartEnd_edgeFun hw) hfree⟩
  simp [PD.oddOver, PD.overOfOdd, dartEnd]

end Published2.Links.SlicedSlices
