import Canon.Lemmas.KLR.StendhalPicture.Events
import Canon.Lemmas.KLR.StendhalPicture.Finite
import Canon.Lemmas.KLR.StendhalPicture.Horizontal
import Canon.Lemmas.KLR.StendhalPicture.Invariance
import Canon.Lemmas.KLR.StendhalPicture.Stack
import Canon.Lemmas.KLR.StendhalPicture.Vertical

/-!
# The isotopy classes of drawn Stendhal diagrams

A drawn diagram is read from the bottom to the top as a stack of pieces. Two drawn diagrams are
isotopic exactly when they are read as the same Stendhal diagram, that is, as stacks that differ by
exchanging the heights of pieces on different strands, and every Stendhal diagram is drawn.

## Main results

* `KLR.StendhalPicture.Shows P D`: the picture `P` is read as the Stendhal diagram `D`.
* `KLR.StendhalPicture.exists_shows`, `KLR.StendhalPicture.exists_picture`: every picture shows a
  diagram and every diagram is shown by a picture.
* `KLR.StendhalPicture.Shows.isotopic_iff`: pictures are isotopic exactly when they show the same
  diagram.
-/

universe u

namespace KLR

open KLRAlgebra (Seq lo hi)
open StendhalDiagram (Piece IsStack)
open StrandRow

variable {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

namespace StrandRow

variable {i : Seq ν} {r r' r'' : StrandRow l ν} {M M' : List (Sym2 (Strand l ν))}
  {w w' : List (Piece lam ν)}

/-- Events that are the same on every strand have the same diagram. -/
theorem Run.mk_eq (h : Run i r M w r') (h' : Run i r M' w' r'')
    (hM : Relation.ReflTransGen (Swap (l := l) (ν := ν)) M M') :
    ∃ e : r'' = r', StendhalDiagram.mk w h.isStack = StendhalDiagram.mk w' (e ▸ h'.isStack) := by
  induction hM generalizing w' r'' with
  | refl =>
    obtain ⟨rfl, rfl⟩ := h.unique h'
    exact ⟨rfl, rfl⟩
  | tail hM hs ih =>
    obtain ⟨w₁, h₁, e₁⟩ := h'.swap hs.symm
    obtain ⟨rfl, e₂⟩ := ih h₁
    exact ⟨rfl, e₂.trans e₁.symm⟩

end StrandRow

namespace StendhalPicture

variable {P P' : StendhalPicture lam ν} {L L' : List (unitInterval × Sym2 (Strand l ν))}

/-- An isotopy keeps the rows at the bottom and at the top. -/
theorem Isotopic.row_eq (h : P.Isotopic P') {y : unitInterval} (hy : y = 0 ∨ y = 1) :
    P'.row y = P.row y :=
  (fits_row fun _ _ hst => P'.curve_ne hst hy).eq
    ((fits_row fun _ _ hst => P.curve_ne hst hy).congr fun s t => h.lt_iff s t hy)

/-- An isotopy keeps the Stendhal triples at the bottom and at the top. -/
theorem Isotopic.triple_eq (h : P.Isotopic P') {y : unitInterval} (hy : y = 0 ∨ y = 1) :
    P'.triple y = P.triple y := by
  rw [← triple_row, ← triple_row, h.row_eq hy, h.label_eq]

/-- The crossings and dots of a picture lead from its bottom to its top. -/
theorem WeaklyReads.exists_run (h : P.WeaklyReads L) :
    ∃ w : List (Piece lam ν), Run P.label (P.row 0) (L.map Prod.snd) w (P.row 1) := by
  obtain ⟨P', L', hP, hL', e, -, -⟩ := h.exists_isotopic
  obtain ⟨w, hw⟩ := hL'.exists_run
  rw [e, hP.row_eq (Or.inl rfl), hP.row_eq (Or.inr rfl), hP.label_eq] at hw
  exact ⟨w, hw⟩

theorem Reads.weaklyReads (h : P.Reads L) : P.WeaklyReads L :=
  ⟨h.1.imp fun hpq e => hpq.ne (congrArg Prod.fst e), h.1.imp fun hpq => hpq.le, h.2⟩

/-- Isotopic pictures have the same events on every strand. -/
theorem Isotopic.filter_eq' (h : P.Isotopic P') (hL : P.WeaklyReads L) (hL' : P'.WeaklyReads L')
    (s : Strand l ν) : (L.map Prod.snd).filter (fun e => decide (s ∈ e)) =
      (L'.map Prod.snd).filter (fun e => decide (s ∈ e)) := by
  obtain ⟨P₁, L₁, h₁, hL₁, e₁, -, -⟩ := hL.exists_isotopic
  obtain ⟨P₂, L₂, h₂, hL₂, e₂, -, -⟩ := hL'.exists_isotopic
  rw [← e₁, ← e₂]
  exact ((h₁.symm.trans h).trans h₂).filter_eq hL₁ hL₂ s

/-- Pictures with the same crossings and dots in the same order are isotopic. -/
theorem WeaklyReads.isotopic (h : P.WeaklyReads L) (h' : P'.WeaklyReads L')
    (e : L'.map Prod.snd = L.map Prod.snd) (hl : P'.label = P.label) (hr : P'.row 0 = P.row 0) :
    P.Isotopic P' := by
  obtain ⟨P₁, L₁, h₁, hL₁, e₁, hl₁, -⟩ := h.exists_isotopic
  obtain ⟨P₂, L₂, h₂, hL₂, e₂, hl₂, -⟩ := h'.exists_isotopic
  obtain ⟨P₃, h₃, hL₃, hl₃, -⟩ := hL₁.exists_isotopic (L' := L₂) hL₂.1
    (fun p hp => ((hL₂.2 p.1 p.2).2 hp).pos_and_lt) (by rw [e₁, e₂, e])
  refine ((h₁.trans h₃).trans (hL₃.isotopic hL₂ (by rw [hl₂, hl₃, hl₁, hl]) ?_)).trans h₂.symm
  have hr' : P₂.row 0 = P₃.row 0 := by
    rw [h₂.row_eq (Or.inl rfl), h₃.row_eq (Or.inl rfl), h₁.row_eq (Or.inl rfl), hr]
  exact fun s t => P₃.fits_row_zero.lt_iff_lt (hr' ▸ P₂.fits_row_zero) P₃.curve_zero_injective
    P₂.curve_zero_injective (fun m m' hm => P₃.red_lt hm 0) (fun m m' hm => P₂.red_lt hm 0) s t

variable {s t : StendhalTriple lam ν} {D D' : StendhalDiagram lam s t}

/-- The picture `P` shows the Stendhal diagram `D`: its crossings and dots, from the bottom to the
top, are the pieces of a stack that is the diagram `D`. -/
def Shows (P : StendhalPicture lam ν) (D : StendhalDiagram lam s t) : Prop :=
  P.triple 0 = s ∧ P.triple 1 = t ∧ ∃ (L : List (unitInterval × Sym2 (Strand l ν)))
    (w : List (Piece lam ν)) (hw : IsStack w s t), P.WeaklyReads L ∧
      Run P.label (P.row 0) (L.map Prod.snd) w (P.row 1) ∧ StendhalDiagram.mk w hw = D

/-- Every picture shows a Stendhal diagram. -/
theorem exists_shows (P : StendhalPicture lam ν) (hs : P.triple 0 = s) (ht : P.triple 1 = t) :
    ∃ D : StendhalDiagram lam s t, P.Shows D := by
  subst hs ht
  obtain ⟨L, hL⟩ := P.exists_weaklyReads
  obtain ⟨w, hw⟩ := hL.exists_run
  exact ⟨_, rfl, rfl, L, w, hw.isStack, hL, hw, rfl⟩

/-- **Every Stendhal diagram is drawn**, for each of its stacks as a picture with these pieces. -/
theorem exists_reads_stack {w : List (Piece lam ν)} (hw : IsStack w s t) :
    ∃ (P : StendhalPicture lam ν) (L : List (unitInterval × Sym2 (Strand l ν))),
      P.Shows (StendhalDiagram.mk w hw) ∧ P.Reads L ∧
        Run P.label (P.row 0) (L.map Prod.snd) w (P.row 1) := by
  let r : StrandRow l ν := ⟨1, s.kappa⟩
  have hr : r.triple s.seq = s := rfl
  obtain ⟨M, r', h, ht⟩ := exists_run (r := r) (i := s.seq) (w := w) (t := t) hw
  obtain ⟨P, L, h1, h2, h3, hL, rfl⟩ := exists_reads h rfl
  have h' : Run P.label (P.row 0) (L.map Prod.snd) w (P.row 1) := by rw [h1, h2, h3]; exact h
  refine ⟨P, L, ⟨?_, ?_, L, w, hw, hL.weaklyReads, h', rfl⟩, hL, h'⟩
  · rw [← triple_row, h1, h2, hr]
  · rw [← triple_row, h1, h3, ht]

theorem exists_picture (D : StendhalDiagram lam s t) : ∃ P : StendhalPicture lam ν, P.Shows D := by
  induction D using Quot.ind with
  | mk w =>
    obtain ⟨P, L, h, -⟩ := exists_reads_stack w.2
    exact ⟨P, h⟩

/-- The labels and the row at the bottom are determined by the triple at the bottom. -/
theorem label_row_eq (h : P.triple 0 = P'.triple 0) : P'.label = P.label ∧ P'.row 0 = P.row 0 := by
  have hl : ∀ P : StendhalPicture lam ν, (P.triple 0).seq = P.label := fun P =>
    Subtype.ext (funext fun a => congrArg P.label.1 (congrFun (congrArg _ P.order_row_zero) a))
  exact ⟨by rw [← hl, ← hl, h], StrandRow.ext (by rw [order_row_zero, order_row_zero])
    (congrArg StendhalTriple.kappa h.symm)⟩

/-- Events that are related by exchanges of heights on different strands are read from isotopic
pictures. -/
theorem isotopic_of_swaps {M M' : List (Sym2 (Strand l ν))}
    (hM : Relation.ReflTransGen (Swap (l := l) (ν := ν)) M M') (hL : P.WeaklyReads L)
    (hL' : P'.WeaklyReads L') (e : L.map Prod.snd = M) (e' : L'.map Prod.snd = M')
    (hl : P'.label = P.label) (hr : P'.row 0 = P.row 0) : P.Isotopic P' := by
  induction hM generalizing P' L' with
  | refl => exact hL.isotopic hL' (e'.trans e.symm) hl hr
  | tail hM hs ih =>
    obtain ⟨u, v, f, f', hf, rfl, rfl⟩ := hs
    obtain ⟨w, hw⟩ := hL'.exists_run
    rw [e'] at hw
    obtain ⟨Q, L₁, L₂, h1, h2, -, h3, h4, h5, h6⟩ := exists_weaklyReads_swap hw
      (fun s hs => hf s hs.symm) P'.order_row_zero
    exact (ih h4 h6 (h1.trans hl) (h2.trans hr)).trans
      (h3.isotopic hL' (e'.trans h5.symm) h1.symm h2.symm)

/-- **Isotopy of drawn diagrams.** Two pictures are isotopic exactly when they show the same
Stendhal diagram. -/
theorem Shows.isotopic_iff (h : P.Shows D) (h' : P'.Shows D') : P.Isotopic P' ↔ D = D' := by
  obtain ⟨rfl, rfl, L, w, hw, hL, hr, rfl⟩ := h
  obtain ⟨h0, h1, L', w', hw', hL', hr', rfl⟩ := h'
  obtain ⟨hl, hr0⟩ := label_row_eq h0.symm
  rw [hl, hr0] at hr'
  constructor
  · intro h
    obtain ⟨_, e⟩ := hr.mk_eq hr' (swaps_of_filter_eq fun s => h.filter_eq' hL hL' s)
    exact e
  · intro e
    have ht : (P.row 1).triple P.label = ((P'.row 1).triple P.label : StendhalTriple lam ν) := by
      rw [triple_row, ← hl, triple_row, h1]
    obtain ⟨-, hf⟩ := hr.filter_eq hr' ht e
    exact isotopic_of_swaps (swaps_of_filter_eq hf) hL hL' rfl rfl hl hr0

end StendhalPicture

end KLR
