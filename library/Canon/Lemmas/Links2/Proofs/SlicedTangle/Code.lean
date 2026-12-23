import Canon.Lemmas.FoamCategories.Sl2.Slicing
import Canon.Lemmas.Links2.Proofs.SlicedTangle.FreeCircles

/-!
# The code of a closed sliced diagram

The proofs read the code of a diagram from its slices, from the bottom to the top:
`Canon.SlicedTangle.code`. The official code `Diagram.Sliced.toPD` is read from the rows of
elementary pieces of a link diagram, from the top to the bottom, by following the strands. A slice
is a row with one piece other than vertical strands, so every closed diagram of slices is an
official one, and the two codes are the same up to the numbering of the crossings. The official code
has no directions; those of the slices are an orientation of it.

A diagram of slices may have ends on its lowest and its highest line. The official code is only
defined for link diagrams, so the comparison is for diagrams without ends.

## Main definitions

* `Published2.Links.SlicedTangle.word`, `Published2.Links.SlicedTangle.lines`: the rows of a word of
  slices and the directions on the lines between them.

## Main results

* `Published2.Links.SlicedTangle.exists_isIso_toPD`: the code of a closed diagram of slices is the
  official code of its rows.
* `Published2.Links.SlicedTangle.exists_isIso_of_slices_eq`: the official code of any directed link
  diagram, also with several crossings in one row, is the code of its slices.
-/

namespace Published2.Links.SlicedTangle

open Canon (TangleEnd)
open Canon.SlicedTangle (Generator Slice NoCoupon IsPath recolour PartialCode)
open Diagram (Elementary simpleEnds IsSliced PD)
open Diagram.Sliced
open FoamCat (sliceRow crossPiece freeLeaders)
open SlicedSlices

universe u

variable {W : List (List Elementary)} {o : List (List Bool)}

/-- The components of an official diagram without crossings are the loops of its code. -/
theorem loops_toPD (hw : IsSliced W 0 0) (ho : IsOrientation W o) :
    (toPD W).loops = (freeLeaders W).length := by
  obtain ⟨-, hpair⟩ := Checks.SlicedSigns.edgeFun_pairing hw ho
  rw [toPD_eq]
  simp only [dif_pos (And.intro hw hpair)]
  rfl

/-- **The slices of a directed official diagram draw its code.** A strand leaves a crossing at an
end exactly if it does not enter the piece of the crossing there. -/
theorem exists_isIso_of_slices_eq (hw : IsSliced W 0 0) (ho : IsOrientation W o)
    {d : Canon.SlicedTangle Unit (NoCoupon Unit) [] []}
    (hd : d.slices = toSlices (pointEnd o) (wordPieces 0 W)) :
    ∃ O : (toPD W).Orientation,
      (∀ x, O.out x = !along o ((dartEnds W).getD (4 * x.1.1 + x.2.val) (0, false, 0))) ∧
      d.linkDiagram.IsIso ((toPD W).toLinkDiagram O) := by
  have hdir : ∀ P ∈ wordPieces 0 W, P.Oriented (pointEnd o) := fun P hP =>
    oriented_piece ho (mem_of_mem_wordPieces hP)
  obtain ⟨cs, hcs⟩ : ∃ cs, ((wordPieces 0 W).filter fun P => P.kind.isCross) = cs := ⟨_, rfl⟩
  have hfol := Followed.addWord (fun P hP => oriented_piece ho hP) (wordPieces 0 W)
    (isPieceChain_wordPieces W 0 0 0 hw) (fun P hP => mem_of_mem_wordPieces hP)
    (t := []) (by simp [linePoints]) hd d.isPath (PartialCode.initial [])
    (cs := []) ⟨rfl, rfl, rfl, by
      rintro (⟨c, q⟩ | j) hx
      · exact absurd (show c < 0 from hx) (Nat.not_lt_zero _)
      · exact absurd (show j < 0 from hx) (Nat.not_lt_zero _)⟩
  simp only [linePoints, List.range_zero, List.map_nil, List.nil_append, hcs] at hfol
  obtain ⟨ec, hec⟩ := exists_crossingEquiv hcs
  have hmem : ∀ P ∈ cs, P.Mem W ∧ P.kind.isCross = true := fun P hP => by
    rw [← hcs] at hP
    exact ⟨mem_of_mem_wordPieces (List.mem_filter.1 hP).1, (List.mem_filter.1 hP).2⟩
  have hfree := (numFreeCircles_eq hw hdir hd).trans (loops_toPD hw ho).symm
  obtain ⟨hout, hpair⟩ := Checks.SlicedSigns.edgeFun_pairing hw ho
  generalize hD : toPD W = D at hfree ⊢
  rw [toPD_eq] at hD
  simp only [dif_pos (And.intro hw hpair)] at hD
  subst hD
  refine ⟨⟨fun d => !along o (dartEnd W d), fun d => congrArg not (hout d),
    fun d => congrArg not (Checks.SlicedSigns.along_dartEnd_opp ho d.1 d.2), fun _ => true⟩,
    fun _ => rfl, isIso_toLinkDiagram hw hmem hfol dartEnd_injective ec hec (fun _ => rfl)
      (fun c => ?_) (dartEnd_edgeFun hw) hfree⟩
  simp [PD.oddOver, PD.overOfOdd, dartEnd]

section Word

variable {κ : Type u}

/-- The official piece of an elementary tangle. -/
def piece : Generator κ (NoCoupon κ) → Elementary
  | .crossing _ _ o => crossPiece o
  | .cup _ => .min
  | .cap _ => .max
  | .coupon box => nomatch box

/-- The official diagram of a word of slices: one row for each slice, from the top down. -/
def word (w : List (Slice κ (NoCoupon κ))) : List (List Elementary) :=
  (w.map fun x => sliceRow x.left.length (piece x.gen) x.right.length).reverse

/-- The directions on the lines of a word of slices above the line `s`, from the top down. -/
def lines (s : List (TangleEnd κ)) (w : List (Slice κ (NoCoupon κ))) : List (List Bool) :=
  (w.map fun x => x.tgt.map Prod.snd).reverse ++ [s.map Prod.snd]

/-- One more row below a directed diagram. -/
theorem isOrientation_append_singleton {r : List Elementary} {t b : List Bool}
    (hr : orientedRow r t b = true) : ∀ {W : List (List Elementary)} {o : List (List Bool)},
      IsOrientation W (o ++ [t]) → IsOrientation (W ++ [r]) (o ++ [t] ++ [b])
  | [], [], _ => ⟨hr, trivial⟩
  | [], _ :: o, h => by cases o <;> exact h.elim
  | _ :: W, [], h => h.elim
  | _ :: W, [_], h => ⟨h.1, isOrientation_append_singleton hr (o := []) h.2⟩
  | _ :: W, _ :: c :: o, h => ⟨h.1, isOrientation_append_singleton hr (o := c :: o) h.2⟩

/-- The directions of a slice fit its row. -/
theorem orientedRow_sliceRow (x : Slice κ (NoCoupon κ)) :
    orientedRow (sliceRow x.left.length (piece x.gen) x.right.length) (x.tgt.map Prod.snd)
      (x.src.map Prod.snd) = true := by
  obtain ⟨l, g, r⟩ := x
  have hr : orientedRow (.replicate r.length .id) (r.map Prod.snd) (r.map Prod.snd) = true := by
    induction r with
    | nil => rfl
    | cons a r ih => simpa [List.replicate_succ, orientedRow] using ih
  induction l with
  | nil =>
    cases g with
    | coupon box => exact nomatch box
    | crossing a b o =>
      cases o <;> simpa [sliceRow, piece, crossPiece, orientedRow, Slice.tgt, Slice.src,
        Generator.tgt, Generator.src] using hr
    | cup a | cap a =>
      simpa [sliceRow, piece, orientedRow, Slice.tgt, Slice.src, Generator.tgt, Generator.src,
        TangleEnd.flip] using hr
  | cons a l ih =>
    simpa [sliceRow, List.replicate_succ, orientedRow, Slice.tgt, Slice.src] using ih

/-- The piece of a slice shows the slice when its ends have the directions of the slice. -/
theorem slices_piece (x : Slice κ (NoCoupon κ)) {n : ℕ} {dir : ℕ × ℕ → TangleEnd Unit}
    (hs : ∀ i (h : i < x.src.length), dir (n + 1, i) = ((), x.src[i].2))
    (ht : ∀ i (h : i < x.tgt.length), dir (n, i) = ((), x.tgt[i].2)) :
    (⟨n, .replicate x.left.length .id, piece x.gen, .replicate x.right.length .id⟩ :
      Diagram.Sliced.Piece).slices dir = [x.colourStrands fun _ => ()] := by
  obtain ⟨l, g, r⟩ := x
  simp only [Slice.src, Slice.tgt] at hs ht
  have hends : ∀ (k : ℕ) (b : Bool), simpleEnds (List.replicate k .id) b = k := fun k b => by
    cases b <;> simp [simpleEnds, Elementary.ends]
  have hl : ∀ i (h : i < l.length), dir (n + 1, i) = ((), l[i].2) := fun i h => by
    rw [hs i (by simp; omega), List.getElem_append_left h]
  have hm : ∀ i (h : i < g.src.length), dir (n + 1, l.length + i) = ((), g.src[i].2) :=
    fun i h => by
      rw [hs _ (by simp; omega)]
      simp [h]
  have hm' : ∀ i (h : i < g.tgt.length), dir (n, l.length + i) = ((), g.tgt[i].2) :=
    fun i h => by
      rw [ht _ (by simp; omega)]
      simp [h]
  have hr : ∀ i (h : i < r.length), dir (n, l.length + g.tgt.length + i) = ((), r[i].2) :=
    fun i h => by
      rw [ht _ (by simp; omega)]
      simp [Nat.add_assoc]
  have hL : (⟨n, .replicate l.length .id, piece g, .replicate r.length .id⟩ :
      Diagram.Sliced.Piece).leftPoints.map dir = l.map (Prod.map (fun _ => ()) id) :=
    List.ext_getElem (by simp [Piece.leftPoints, hends]) fun i _ h => by
      simpa [Piece.leftPoints, Prod.map] using hl i (by simpa using h)
  have hR : (⟨n, .replicate l.length .id, piece g, .replicate r.length .id⟩ :
      Diagram.Sliced.Piece).rightPoints.map dir = r.map (Prod.map (fun _ => ()) id) :=
    List.ext_getElem (by simp [Piece.rightPoints, hends]) fun i _ h => by
      have hk : simpleEnds (.replicate l.length .id ++ [piece g]) true =
          l.length + g.tgt.length := by
        have := hends l.length true
        simp only [simpleEnds, List.map_append, List.sum_append] at this ⊢
        rw [this]
        cases g with
        | coupon box => exact nomatch box
        | crossing a b o => cases o <;> rfl
        | cup a | cap a => rfl
      simpa [Piece.rightPoints, hk, Prod.map] using hr i (by simpa using h)
  simp only [Piece.slices, hL, hR, Piece.gen, Slice.colourStrands]
  cases g with
  | coupon box => exact nomatch box
  | crossing a b o =>
    have h₀ := hm 0 (by simp [Generator.src])
    have h₁ := hm 1 (by simp [Generator.src])
    cases o <;>
      simpa [piece, crossPiece, Generator.colourStrands, Piece.lowerPoint, hends, Prod.map]
        using ⟨h₀, h₁⟩
  | cup a =>
    have h : dir (n, l.length + 0) = ((), a.2) := hm' 0 (by simp [Generator.tgt])
    simpa [piece, Generator.colourStrands, Piece.upperPoint, hends, Prod.map] using h
  | cap a =>
    have h : dir (n + 1, l.length + 0) = ((), a.2) := hm 0 (by simp [Generator.src])
    simpa [piece, Generator.colourStrands, Piece.lowerPoint, hends, Prod.map] using h

/-- The rows of a word of slices that ends at the empty line are an official diagram, directed as
the slices, and it is cut into the slices. -/
theorem toSlices_word : ∀ {s : List (TangleEnd κ)} {w : List (Slice κ (NoCoupon κ))},
    IsPath s w [] → IsSliced (word w) s.length 0 ∧ IsOrientation (word w) (lines s w) ∧
      toSlices (pointEnd (lines s w)) (wordPieces 0 (word w)) = recolour (fun _ => ()) w
  | _, [], h => by
    subst h
    exact ⟨rfl, trivial, rfl⟩
  | s, x :: w, h => by
    obtain ⟨rfl, h⟩ := h
    obtain ⟨h₁, h₂, h₃⟩ := toSlices_word h
    have hw : word (x :: w) =
        word w ++ [sliceRow x.left.length (piece x.gen) x.right.length] := by simp [word]
    have hl : lines x.src (x :: w) = lines x.tgt w ++ [x.src.map Prod.snd] := by simp [lines]
    have hn : (word w).length = w.length := by simp [word]
    have ho := orientedRow_sliceRow x
    obtain ⟨ht, hs⟩ := BorderedKnot.length_of_orientedRow ho
    rw [List.length_map] at ht hs
    rw [hw, hl]
    refine ⟨isSliced_append_singleton h₁ ht.symm _ hs.symm,
      isOrientation_append_singleton ho h₂, ?_⟩
    rw [wordPieces_append_singleton, toSlices, List.flatMap_append, ← toSlices, ← toSlices,
      sliceRow, BorderedKnot.toSlices_rowPieces, List.nil_append,
      slices_piece x (fun i h => ?_) fun i h => ?_, recolour, List.map_cons,
      List.singleton_append, ← recolour, ← h₃]
    · refine congrArg _ (List.flatMap_congr fun P hP => (slices_congr fun y hy => ?_).1)
      have h₄ := (mem_of_mem_wordPieces hP).row_lt
      have h₅ := P.fst_le_of_mem hy
      simp only [pointEnd]
      rw [List.getD_append _ _ _ _ (by simp [lines]; omega)]
    · simp [pointEnd, lines, hn, h]
    · simp [pointEnd, lines, hn, h]

end Word

/-- **The code of a closed sliced diagram is the official code of its rows.** -/
theorem exists_isIso_toPD {κ : Type} (d : Canon.SlicedTangle κ (NoCoupon κ) [] []) :
    ∃ O : (toPD (word d.slices)).Orientation,
      (∀ x, O.out x = !along (lines [] d.slices)
        ((dartEnds (word d.slices)).getD (4 * x.1.1 + x.2.val) (0, false, 0))) ∧
      d.code.toLinkDiagram.IsIso ((toPD (word d.slices)).toLinkDiagram O) := by
  obtain ⟨h₁, h₂, h₃⟩ := toSlices_word d.isPath
  obtain ⟨O, hO, h⟩ := exists_isIso_of_slices_eq h₁ h₂
    (d := d.colourStrands (Coupon := NoCoupon Unit) fun _ => ()) h₃.symm
  exact ⟨O, hO, (Canon.SlicedTangle.linkDiagram_colourStrands_isIso _ d).trans h⟩

end Published2.Links.SlicedTangle
