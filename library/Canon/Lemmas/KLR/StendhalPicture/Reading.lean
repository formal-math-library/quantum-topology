import Canon.Lemmas.KLR.StendhalPicture.Basic
import Mathlib.Data.Sym.Sym2

/-!
# Reading a drawn Stendhal diagram

* `KLR.StendhalPicture.HasEvent P y e`: at the height `y` the two strands in `e` cross, or the only
  strand in `e` carries a dot.
* `KLR.StendhalPicture.Reads P L`: the list `L` has the crossings and dots of `P` from the bottom to
  the top, no two of them at the same height.
* `KLR.StrandRow`: the order of the named strands on a horizontal line, with
  `StrandRow.Draws i r e p r'`, the piece `p` of the event `e` between two rows, and
  `StrandRow.Run i r M w r'`, the stack `w` of the events `M`.
-/

universe u

namespace KLR

open KLRAlgebra (Seq lo hi)
open StendhalDiagram (Piece Neighbours)

variable {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

/-- The names of the strands: `Sum.inl m` is the `m`-th red strand, `Sum.inr a` the black strand
that is the `a`-th one at the bottom. -/
abbrev Strand (l : ℕ) (ν : Multiset I) : Type := Fin l ⊕ Fin (Multiset.card ν)

namespace StendhalPicture

/-- At the height `y` the two strands in `e` cross, or the only strand in `e` carries a dot. -/
def HasEvent (P : StendhalPicture lam ν) (y : unitInterval) (e : Sym2 (Strand l ν)) : Prop :=
  (∃ s t, s ≠ t ∧ P.curve s y = P.curve t y ∧ e = s(s, t)) ∨
    ∃ a, y ∈ P.dots a ∧ e = s(Sum.inr a, Sum.inr a)

/-- The list `L` has the crossings and dots of `P` from the bottom to the top, with their heights;
no two of them are at the same height. -/
def Reads (P : StendhalPicture lam ν) (L : List (unitInterval × Sym2 (Strand l ν))) : Prop :=
  L.Pairwise (fun p q => p.1 < q.1) ∧ ∀ y e, P.HasEvent y e ↔ (y, e) ∈ L

/-- The list `L` has the crossings and dots of `P` from the bottom to the top, those at the same
height in any order. -/
def WeaklyReads (P : StendhalPicture lam ν) (L : List (unitInterval × Sym2 (Strand l ν))) : Prop :=
  L.Nodup ∧ L.Pairwise (fun p q => p.1 ≤ q.1) ∧ ∀ y e, P.HasEvent y e ↔ (y, e) ∈ L

end StendhalPicture

/-- The order of the strands on a horizontal line: the names of the black strands from the left,
and for each red strand the number of black strands on its left. -/
@[ext]
structure StrandRow (l : ℕ) (ν : Multiset I) where
  /-- The names of the black strands at each position. -/
  order : Equiv.Perm (Fin (Multiset.card ν))
  /-- The number of black strands on the left of each red strand. -/
  kappa : OrderHom (Fin l) (Fin (Multiset.card ν + 1))

namespace StrandRow

/-- The Stendhal triple of a row, for the labels `i` of the named black strands. -/
def triple (r : StrandRow l ν) (i : Seq ν) : StendhalTriple lam ν where
  seq := ⟨i.1 ∘ r.order, by
    rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
    exact i.2⟩
  kappa := r.kappa

/-- The event `e` leads from the row `r` up to the row `r'`, and it is drawn as the piece `p`. -/
inductive Draws (i : Seq ν) :
    StrandRow l ν → Sym2 (Strand l ν) → Piece lam ν → StrandRow l ν → Prop
  | dot (r : StrandRow l ν) (j : Fin (Multiset.card ν)) :
    Draws i r s(Sum.inr (r.order j), Sum.inr (r.order j)) (StendhalDiagram.dot j (r.triple i)) r
  | cross (r : StrandRow l ν) (j : Fin (Multiset.card ν - 1))
      (h : Neighbours (lam := lam) (r.triple i) j) :
    Draws i r s(Sum.inr (r.order (lo j)), Sum.inr (r.order (hi j)))
      (StendhalDiagram.cross j (r.triple i)) ⟨(Equiv.swap (lo j) (hi j)).trans r.order, r.kappa⟩
  | left (r r' : StrandRow l ν) (m : Fin l) (ho : r'.order = r.order)
      (h : (r.triple i : StendhalTriple lam ν).Step m (r'.triple i)) :
    Draws i r s(Sum.inl m, Sum.inr (r.order h.strand))
      (StendhalDiagram.left m (r.triple i) (r'.triple i)) r'
  | right (r r' : StrandRow l ν) (m : Fin l) (ho : r'.order = r.order)
      (h : (r.triple i : StendhalTriple lam ν).Step m (r'.triple i)) :
    Draws i r' s(Sum.inl m, Sum.inr (r.order h.strand))
      (StendhalDiagram.right m (r.triple i) (r'.triple i)) r

/-- The events `M`, from the bottom to the top, lead from the row `r` up to the row `r'`, and `w`
is the stack of their pieces, the top one first. -/
inductive Run (i : Seq ν) :
    StrandRow l ν → List (Sym2 (Strand l ν)) → List (Piece lam ν) → StrandRow l ν → Prop
  | nil (r : StrandRow l ν) : Run i r [] [] r
  | cons {r r' r'' : StrandRow l ν} {e : Sym2 (Strand l ν)} {p : Piece lam ν}
      {M : List (Sym2 (Strand l ν))} {w : List (Piece lam ν)} (h : Draws i r e p r')
      (hM : Run i r' M w r'') : Run i r (e :: M) (w ++ [p]) r''

end StrandRow

namespace StendhalPicture

/-- The order of the strands on the horizontal line at height `y`. -/
noncomputable def row (P : StendhalPicture lam ν) (y : unitInterval) : StrandRow l ν where
  order := Tuple.sort fun a => P.curve (Sum.inr a) y
  kappa := (P.triple y).kappa

theorem triple_row (P : StendhalPicture lam ν) (y : unitInterval) :
    (P.row y).triple P.label = P.triple y := rfl

end StendhalPicture

end KLR
