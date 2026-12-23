import Canon.KLR.WStendhalDiagram
import Canon.Lemmas.KLR.StendhalPicture.Glue

/-!
# `w`-Stendhal diagrams drawn in the strip

A `w`-Stendhal diagram as a picture: curves in the strip `ℝ × [0, 1]` as in a Stendhal diagram,
except that the red strands cross each other and from the top to the bottom draw a reduced string
diagram of the permutation `w`. The pictures are taken up to isotopy of the strip.

## Main definitions

* `KLR.WStendhalPicture lam w ν`: the pictures with red weights `lam` along the top and black labels
  `ν`.
* `KLR.WStendhalPicture.Isotopic`: isotopy of pictures.
* `KLR.WStrandRow`: the order of the named strands on a horizontal line, with
  `WStrandRow.Draws i r e p r'`, the piece `p` of the event `e` between two rows, and
  `WStrandRow.Run i r M D r'`, the stack `D` of the events `M`.
* `KLR.WStendhalPicture.Shows P D`: the picture `P` is read as the `w`-Stendhal diagram `D`.
-/

universe u

namespace KLR

open KLRAlgebra (Seq lo hi)
open StendhalPicture (Strip Crosses)
open WStendhalDiagram (Piece IsStack IsReducedFor redCross)

variable {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ} {w : Equiv.Perm (Fin l)} {ν : Multiset I}

/-- A **`w`-Stendhal diagram drawn in the strip** `ℝ × [0, 1]`, for a permutation `w` of its `l` red
strands, which are labelled by `lam` along the top, and with black strands labelled by the elements
of `ν`. As in `StendhalPicture`, the strands are curves from the bottom to the top that never turn
back, the strand `s` meets the line at height `y` in the point with the horizontal coordinate
`curve s y`, and where two strands meet, they cross, no third strand passes through the point and
there is no dot. The red strands cross each other as well: from the top to the bottom they draw a
reduced string diagram of `w`, in which no two strands cross twice. -/
structure WStendhalPicture (lam : Fin l → I → ℕ) (w : Equiv.Perm (Fin l)) (ν : Multiset I) where
  /-- The labels of the black strands. -/
  label : Seq ν
  /-- The horizontal coordinate of a strand at each height. -/
  curve : Strand l ν → C(unitInterval, ℝ)
  /-- The heights of the dots on a black strand. -/
  dots : Fin (Multiset.card ν) → Finset unitInterval
  /-- Red strands are numbered from the left along the top. -/
  red_lt_top : ∀ {m m' : Fin l}, m < m' → curve (Sum.inl m) 1 < curve (Sum.inl m') 1
  /-- The red strand `m` ends in the place `w m` at the bottom. -/
  red_lt_bottom : ∀ {m m' : Fin l}, w m < w m' → curve (Sum.inl m) 0 < curve (Sum.inl m') 0
  /-- No two red strands cross twice. -/
  red_once : ∀ {m m' : Fin l}, m ≠ m' →
    {y | curve (Sum.inl m) y = curve (Sum.inl m') y}.Subsingleton
  /-- Black strands are numbered from the left along the bottom. -/
  black_lt : ∀ {a b : Fin (Multiset.card ν)}, a < b → curve (Sum.inr a) 0 < curve (Sum.inr b) 0
  /-- Strands that meet cross. -/
  crosses : ∀ {s t}, s ≠ t → ∀ {y}, curve s y = curve t y → Crosses (curve s) (curve t) y
  /-- At most two strands pass through a point. -/
  eq_or_eq : ∀ {s t r y}, s ≠ t → curve s y = curve t y → curve r y = curve s y → r = s ∨ r = t
  /-- A dot lies between the bottom and the top, on no other strand. -/
  dot_free : ∀ {a y}, y ∈ dots a → 0 < y ∧ y < 1 ∧
    ∀ s, s ≠ Sum.inr a → curve s y ≠ curve (Sum.inr a) y

/-- The order of the strands on a horizontal line when the red strands may cross: in addition to a
`StrandRow`, in which the red strands are numbered by their places, their names from the left. -/
structure WStrandRow (l : ℕ) (ν : Multiset I) extends StrandRow l ν where
  /-- The names of the red strands at each place. -/
  red : Equiv.Perm (Fin l)

namespace WStrandRow

/-- The row in which strands at the horizontal positions `x` stand. -/
noncomputable def ofPositions (x : Strand l ν → ℝ) : WStrandRow l ν :=
  let σ := Tuple.sort fun m => x (Sum.inl m)
  { order := Tuple.sort fun a => x (Sum.inr a)
    red := σ
    kappa :=
      { toFun := fun m => ⟨(Finset.univ.filter fun a => x (Sum.inr a) < x (Sum.inl (σ m))).card,
          Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))⟩
        monotone' := fun _ _ h => Fin.mk_le_mk.2 (Finset.card_le_card
          (Finset.monotone_filter_right _ fun _ _ ha => ha.trans_le
            (Tuple.monotone_sort (fun m => x (Sum.inl m)) h))) } }

/-- The event `e` leads from the row `r` up to the row `r'`, and it is drawn as the piece `p`: it is
an event of a Stendhal diagram, the red strands keeping their places, or two neighbouring red
strands cross. -/
inductive Draws (i : Seq ν) :
    WStrandRow l ν → Sym2 (Strand l ν) → Piece lam ν → WStrandRow l ν → Prop
  | inl {r r' : StrandRow l ν} {e : Sym2 (Strand l ν)} {p : StendhalDiagram.Piece lam ν}
      (σ : Equiv.Perm (Fin l)) (h : StrandRow.Draws i r e p r') :
    Draws i ⟨r, σ⟩ (e.map (Sum.map σ id)) (Sum.inl p) ⟨r', σ⟩
  | redCross (r : StrandRow l ν) (σ : Equiv.Perm (Fin l)) (m : Fin (l - 1))
      (h : r.kappa (lo m) = r.kappa (hi m)) :
    Draws i ⟨r, σ⟩ s(Sum.inl (σ (lo m)), Sum.inl (σ (hi m))) (redCross m (r.triple i))
      ⟨r, (Equiv.swap (lo m) (hi m)).trans σ⟩

/-- The events `M`, from the bottom to the top, lead from the row `r` up to the row `r'`, and `D` is
the stack of their pieces, the top one first. -/
inductive Run (i : Seq ν) :
    WStrandRow l ν → List (Sym2 (Strand l ν)) → List (Piece lam ν) → WStrandRow l ν → Prop
  | nil (r : WStrandRow l ν) : Run i r [] [] r
  | cons {r r' r'' : WStrandRow l ν} {e : Sym2 (Strand l ν)} {p : Piece lam ν}
      {M : List (Sym2 (Strand l ν))} {D : List (Piece lam ν)} (h : Draws i r e p r')
      (hM : Run i r' M D r'') : Run i r (e :: M) (D ++ [p]) r''

end WStrandRow

namespace WStendhalPicture

/-- The homeomorphism `φ` of the strip takes the picture `P` to the picture `P'`: strands to
strands and dots to dots. -/
structure IsImage (φ : Strip ≃ₜ Strip) (P P' : WStendhalPicture lam w ν) : Prop where
  /-- The labels are the same. -/
  label_eq : P'.label = P.label
  /-- Strands go to strands. -/
  image_points : ∀ s, φ '' {p | p.1 = P.curve s p.2} = {p | p.1 = P'.curve s p.2}
  /-- Dots go to dots. -/
  image_dotPoints : ∀ a, φ '' {p | p.2 ∈ P.dots a ∧ p.1 = P.curve (Sum.inr a) p.2} =
    {p | p.2 ∈ P'.dots a ∧ p.1 = P'.curve (Sum.inr a) p.2}

/-- Two pictures are **isotopic** when an isotopy of the strip, a continuous family of
homeomorphisms that starts with the identity, takes one to the other and shows a `w`-Stendhal
diagram at every moment. -/
def Isotopic (P P' : WStendhalPicture lam w ν) : Prop :=
  ∃ φ : unitInterval → Strip ≃ₜ Strip,
    Continuous (fun p : unitInterval × Strip => φ p.1 p.2) ∧ φ 0 = Homeomorph.refl Strip ∧
      (∀ t, ∃ E : WStendhalPicture lam w ν, IsImage (φ t) P E) ∧ IsImage (φ 1) P P'

/-- The list `L` has the crossings and dots of `P` from the bottom to the top, with their heights,
those at the same height in any order. -/
def WeaklyReads (P : WStendhalPicture lam w ν) (L : List (unitInterval × Sym2 (Strand l ν))) :
    Prop :=
  StendhalPicture.Lists P.curve P.dots L

/-- The order of the strands on the horizontal line at height `y`. -/
noncomputable def row (P : WStendhalPicture lam w ν) (y : unitInterval) : WStrandRow l ν :=
  .ofPositions fun s => P.curve s y

variable {s : StendhalTriple (lam ∘ ⇑w⁻¹) ν} {t : StendhalTriple lam ν}

/-- The picture `P` shows the `w`-Stendhal diagram `D`: its crossings and dots, from the bottom to
the top, are the pieces of a stack that is the diagram `D`. -/
def Shows (P : WStendhalPicture lam w ν) (D : WStendhalDiagram lam w s t) : Prop :=
  (P.row 0).triple P.label = s.relabel lam ∧ (P.row 1).triple P.label = t ∧
    ∃ (L : List (unitInterval × Sym2 (Strand l ν))) (E : List (Piece lam ν))
      (hE : IsStack E (s.relabel lam) t) (hw : IsReducedFor w E), P.WeaklyReads L ∧
        WStrandRow.Run P.label (P.row 0) (L.map Prod.snd) E (P.row 1) ∧
          WStendhalDiagram.mk E hE hw = D

end WStendhalPicture

end KLR
