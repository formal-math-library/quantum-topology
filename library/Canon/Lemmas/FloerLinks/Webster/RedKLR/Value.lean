import Canon.Lemmas.KLR.TensorProductAlgebra
import Canon.Lemmas.KLR.StendhalNeighbours
import Canon.Lemmas.KLR.WStendhalDiagram
import Canon.KLR.BraidingBimodule

/-!
# Values of lists of pieces in `T̃^μ`

A list of pieces of diagrams is evaluated in the algebra `T̃^μ` of Stendhal diagrams for any red
labels `μ`: a piece is the generating diagram of the same picture, a crossing of two red strands
counts as zero, and a list is the product of its pieces.

## Main results

* `FloerLinks.Webster.RedKLR.listVal_exchange`: exchanging heights keeps the value.
* `FloerLinks.Webster.RedKLR.isStack_of_ne_zero`: a list of non-zero value is a stack without
  crossings of red strands.
-/

universe u v

namespace FloerLinks.Webster.RedKLR

open KLR KLR.StendhalAlgebra
open KLR.WStendhalDiagram (IsStack genPieces isStack_genPieces Raw rawWord rawGen)
open KLRAlgebra (lo hi)

variable {I : Type u} {k : Type v} [CommRing k] {l : ℕ} (Q : I → I → MvPolynomial (Fin 2) k)
  {lam : Fin l → I → ℕ} (μ : Fin l → I → ℕ) {ν : Multiset I}

open Classical in
/-- The value in `T̃^μ` of a piece: zero for crossings of red strands and for pieces that are no
local pictures. -/
noncomputable def pieceVal : WStendhalDiagram.Piece lam ν → StendhalAlgebra Q μ ν :=
  Sum.elim
    (Sum.elim (fun x => dot Q μ x.1 (x.2.relabel μ))
      (Sum.elim
        (fun x => if h : (x.2.relabel μ).Adjacent x.1 then cross Q μ x.1 (x.2.relabel μ) h else 0)
        (Sum.elim
          (fun x => if h : (x.2.1.relabel μ).Step x.1 (x.2.2.relabel μ) then up Q μ h else 0)
          fun x => if h : (x.2.1.relabel μ).Step x.1 (x.2.2.relabel μ) then down Q μ h else 0)))
    fun _ => 0

/-- The product of the values of the pieces of a list. -/
noncomputable def listVal (D : List (WStendhalDiagram.Piece lam ν)) : StendhalAlgebra Q μ ν :=
  (D.map (pieceVal Q μ)).prod

/-- The empty list has the value `1`. -/
@[simp]
theorem listVal_nil : listVal Q μ ([] : List (WStendhalDiagram.Piece lam ν)) = 1 := rfl

/-- The value of a list is that of its first piece times that of the rest. -/
@[simp]
theorem listVal_cons (p : WStendhalDiagram.Piece lam ν) (D : List (WStendhalDiagram.Piece lam ν)) :
    listVal Q μ (p :: D) = pieceVal Q μ p * listVal Q μ D := by
  simp [listVal]

/-- A crossing of red strands has the value `0`. -/
@[simp]
theorem pieceVal_inr (x : Fin (l - 1) × StendhalTriple lam ν) :
    pieceVal Q μ (Sum.inr x : WStendhalDiagram.Piece lam ν) = 0 := rfl

/-- The value of a list over a list is the product. -/
theorem listVal_append (D D' : List (WStendhalDiagram.Piece lam ν)) :
    listVal Q μ (D ++ D') = listVal Q μ D * listVal Q μ D' := by
  simp [listVal]

variable {μ}

/-- A piece of non-zero value is a local picture between its two triples, and its value runs
between them. -/
theorem pieceVal_eq (p : WStendhalDiagram.Piece lam ν) :
    idem Q μ (p.top.relabel μ) * pieceVal Q μ p = pieceVal Q μ p ∧
      pieceVal Q μ p * idem Q μ (p.bottom.relabel μ) = pieceVal Q μ p ∧
      (¬ p.IsValid → pieceVal Q μ p = 0) ∧ (p.redCount ≠ 0 → pieceVal Q μ p = 0) := by
  rcases p with (⟨a, s⟩ | ⟨a, s⟩ | ⟨m, s, t⟩ | ⟨m, s, t⟩) | x
  · exact ⟨idem_mul_dot Q μ a _, dot_mul_idem Q μ a _, fun h => (h trivial).elim,
      fun h => (h rfl).elim⟩
  all_goals refine ⟨?_, ?_, fun h => ?_, fun h => ?_⟩
  all_goals simp only [pieceVal, Sum.elim_inl, Sum.elim_inr]
  · split_ifs with hs
    · exact idem_mul_cross Q μ a _ hs
    · simp
  · split_ifs with hs
    · exact cross_mul_idem Q μ a _ hs
    · simp
  · exact dif_neg fun hs => h (StendhalTriple.neighbours_of_adjacent (s := s) hs)
  · exact (h rfl).elim
  · split_ifs with hs
    · exact idem_mul_up Q μ hs
    · simp
  · split_ifs with hs
    · exact up_mul_idem Q μ hs
    · simp
  · exact dif_neg h
  · exact (h rfl).elim
  · split_ifs with hs
    · exact idem_mul_down Q μ hs
    · simp
  · split_ifs with hs
    · exact down_mul_idem Q μ hs
    · simp
  · exact dif_neg h
  · exact (h rfl).elim
  · simp
  · simp

/-- A list of non-zero value is a stack without crossings of red strands. -/
theorem isStack_of_ne_zero {D : List (WStendhalDiagram.Piece lam ν)} {a b : StendhalTriple lam ν}
    (h : idem Q μ (b.relabel μ) * listVal Q μ D * idem Q μ (a.relabel μ) ≠ 0) :
    IsStack D a b ∧ ∀ p ∈ D, p.redCount = 0 := by
  induction D generalizing b with
  | nil =>
    refine ⟨?_, by simp⟩
    by_contra hab
    refine h ?_
    rw [listVal_nil, mul_one, idem_mul_idem_of_ne]
    exact fun e => hab (congrArg (StendhalTriple.relabel lam) e).symm
  | cons p D ih =>
    obtain ⟨ht, hb, hv, hr⟩ := pieceVal_eq (μ := μ) Q p
    have e1 : idem Q μ (b.relabel μ) * listVal Q μ (p :: D) * idem Q μ (a.relabel μ) =
        (idem Q μ (b.relabel μ) * idem Q μ (p.top.relabel μ)) * pieceVal Q μ p *
          (idem Q μ (p.bottom.relabel μ) * listVal Q μ D * idem Q μ (a.relabel μ)) := by
      rw [listVal_cons]
      conv_lhs => rw [← hb, ← ht]
      simp only [mul_assoc]
    have hbt : p.top = b := by
      by_contra hc
      have hne : b.relabel μ ≠ p.top.relabel μ :=
        fun e => hc (congrArg (StendhalTriple.relabel lam) e).symm
      exact h (by rw [e1, idem_mul_idem_of_ne Q μ hne, zero_mul, zero_mul])
    have hpv : p.IsValid := by
      by_contra hc
      exact h (by rw [e1, hv hc, mul_zero, zero_mul])
    have hpr : p.redCount = 0 := by
      by_contra hc
      exact h (by rw [e1, hr hc, mul_zero, zero_mul])
    obtain ⟨h1, h2⟩ := ih (b := p.bottom) fun hc => h (by rw [e1, hc, mul_zero])
    exact ⟨⟨hpv, hbt, h1⟩, List.forall_mem_cons.2 ⟨hpr, h2⟩⟩

/-- The value of a stack runs to its bottom triple. -/
theorem idem_mul_listVal_mul_idem {D : List (WStendhalDiagram.Piece lam ν)}
    {a b : StendhalTriple lam ν} (h : IsStack D a b) :
    idem Q μ (b.relabel μ) * listVal Q μ D * idem Q μ (a.relabel μ) =
      idem Q μ (b.relabel μ) * listVal Q μ D := by
  induction D generalizing b with
  | nil =>
    obtain rfl : a = b := h
    simp [idem_mul_idem]
  | cons p D ih =>
    obtain ⟨-, rfl, h⟩ := h
    obtain ⟨-, hb, -⟩ := pieceVal_eq (μ := μ) Q p
    rw [listVal_cons, ← hb]
    have h' := ih h
    simp only [mul_assoc] at h' ⊢
    rw [h']

/-- The value of a stack runs from its top triple. -/
theorem listVal_mul_idem {D : List (WStendhalDiagram.Piece lam ν)} {a b : StendhalTriple lam ν}
    (h : IsStack D a b) :
    listVal Q μ D * idem Q μ (a.relabel μ) =
      idem Q μ (b.relabel μ) * listVal Q μ D * idem Q μ (a.relabel μ) := by
  induction D generalizing b with
  | nil =>
    obtain rfl : a = b := h
    simp [idem_mul_idem]
  | cons p D ih =>
    obtain ⟨-, rfl, h⟩ := h
    obtain ⟨ht, hb, -⟩ := pieceVal_eq (μ := μ) Q p
    rw [listVal_cons, mul_assoc, ih h]
    conv_lhs => rw [← ht]
    simp only [← mul_assoc]
    rw [mul_assoc (idem Q μ (p.top.relabel μ)) _ (idem Q μ (p.bottom.relabel μ)), hb]

/-- A stack of two pieces that differ by an exchange of heights have the same value. -/
theorem listVal_exchange {p q : List (StendhalDiagram.Piece lam ν)}
    (he : StendhalDiagram.Exchange p q) {a b a' b' : StendhalTriple lam ν}
    (hp : IsStack (p.map Sum.inl) a b) (hq : IsStack (q.map Sum.inl) a' b') :
    listVal Q μ (p.map Sum.inl) = listVal Q μ (q.map Sum.inl) := by
  rcases he with ⟨x, y, s, -, rfl, rfl⟩ | ⟨x, y, s, h1, h2, rfl, rfl⟩ |
    ⟨x, y, s, h1, h2, h3, rfl, rfl⟩ | ⟨x, m, s, t, -, rfl, rfl⟩ | ⟨x, m, s, t, -, rfl, rfl⟩ |
    ⟨x, m, s, t, rfl, rfl⟩ | ⟨x, m, s, t, rfl, rfl⟩ | ⟨m, m', s, t, t', u, hm, rfl, rfl⟩ |
    ⟨m, m', s, t, t', u, hm, rfl, rfl⟩ | ⟨m, m', s, t, t', u, hm, rfl, rfl⟩
  all_goals
    simp only [List.map_cons, List.map_nil, listVal_cons, listVal_nil, mul_one] at hp hq ⊢
    obtain ⟨hp1, -, hp2, -, -⟩ := hp
    obtain ⟨hq1, -, hq2, -, -⟩ := hq
    simp only [pieceVal, StendhalDiagram.cross, StendhalDiagram.dot, StendhalDiagram.left,
      StendhalDiagram.right, Sum.elim_inl, Sum.elim_inr]
  · exact dot_mul_dot_comm Q μ x y _
  · have hs : (s.relabel μ).Adjacent x := StendhalTriple.adjacent_of_neighbours hp1
    rw [dif_pos hs]
    exact cross_mul_dot_far Q μ _ hs h1 h2
  · have ha : (s.relabel μ).Adjacent x :=
      (StendhalTriple.adjacent_of_neighbours hp1 : (s.swap y).Adjacent x)
    have hb : (s.relabel μ).Adjacent y := StendhalTriple.adjacent_of_neighbours hp2
    rw [dif_pos (show ((s.swap y).relabel μ).Adjacent x from ha), dif_pos hb,
      dif_pos (show ((s.swap x).relabel μ).Adjacent y from hb), dif_pos ha]
    exact cross_mul_cross_far Q μ (s.relabel μ) ha hb h1 h2 h3
  · rw [dif_pos (show (s.relabel μ).Step m (t.relabel μ) from hp1)]
    exact up_mul_dot Q μ x _
  · rw [dif_pos (show (s.relabel μ).Step m (t.relabel μ) from hp1)]
    exact down_mul_dot Q μ x _
  · have ht : (t.relabel μ).Adjacent x := StendhalTriple.adjacent_of_neighbours hp1
    have hs : (s.relabel μ).Adjacent x := StendhalTriple.adjacent_of_neighbours hq2
    have h : (s.relabel μ).Step m (t.relabel μ) := hp2
    have h' : ((s.swap x).relabel μ).Step m ((t.swap x).relabel μ) := hq1
    rw [dif_pos ht, dif_pos h, dif_pos h', dif_pos hs]
    exact cross_mul_up Q μ x h hs ht
  · have hs : (s.relabel μ).Adjacent x := StendhalTriple.adjacent_of_neighbours hp1
    have ht : (t.relabel μ).Adjacent x := StendhalTriple.adjacent_of_neighbours hq2
    have h : (s.relabel μ).Step m (t.relabel μ) := hp2
    have h' : ((s.swap x).relabel μ).Step m ((t.swap x).relabel μ) := hq1
    rw [dif_pos hs, dif_pos h, dif_pos h', dif_pos ht]
    exact cross_mul_down Q μ x h hs ht
  · have g1 : (t.relabel μ).Step m' (u.relabel μ) := hp1
    have g2 : (s.relabel μ).Step m (t.relabel μ) := hp2
    have g3 : (t'.relabel μ).Step m (u.relabel μ) := hq1
    have g4 : (s.relabel μ).Step m' (t'.relabel μ) := hq2
    rw [dif_pos g1, dif_pos g2, dif_pos g3, dif_pos g4]
    exact up_mul_up_comm Q μ g2 g1 g4 g3 hm
  · have g1 : (s.relabel μ).Step m (t.relabel μ) := hp1
    have g2 : (t.relabel μ).Step m' (u.relabel μ) := hp2
    have g3 : (s.relabel μ).Step m' (t'.relabel μ) := hq1
    have g4 : (t'.relabel μ).Step m (u.relabel μ) := hq2
    rw [dif_pos g1, dif_pos g2, dif_pos g3, dif_pos g4]
    exact down_mul_down_comm Q μ g1 g2 g3 g4 hm
  · have g1 : (u.relabel μ).Step m' (t.relabel μ) := hp1
    have g2 : (s.relabel μ).Step m (t.relabel μ) := hp2
    have g3 : (t'.relabel μ).Step m (u.relabel μ) := hq1
    have g4 : (t'.relabel μ).Step m' (s.relabel μ) := hq2
    rw [dif_pos g1, dif_pos g2, dif_pos g3, dif_pos g4]
    exact down_mul_up_comm Q μ g2 g1 g4 g3 hm

/-- The value of a generating diagram, read between its two triples. -/
theorem idem_mul_listVal_genPieces (g : Gen μ ν) :
    idem Q μ (genTop g) *
        listVal Q μ (lam := lam) ((genPieces lam g).map Sum.inl) * idem Q μ (genBottom g) =
      mk Q μ (FreeAlgebra.ι k g) := by
  rcases g with s | ⟨x, s⟩ | ⟨⟨x, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
  · show idem Q μ s * 1 * idem Q μ s = idem Q μ s
    rw [mul_one, idem_mul_idem]
  · show idem Q μ s * (dot Q μ x s * 1) * idem Q μ s = dot Q μ x s
    rw [mul_one, idem_mul_dot, dot_mul_idem]
  all_goals simp only [genPieces, List.map_cons, List.map_nil, listVal_cons, listVal_nil, mul_one,
    pieceVal, StendhalDiagram.cross, StendhalDiagram.left, StendhalDiagram.right, Sum.elim_inl,
    Sum.elim_inr]
  · rw [dif_pos (show ((s.relabel lam).relabel μ).Adjacent x from h)]
    show idem Q μ (s.swap x) * cross Q μ x s h * idem Q μ s = cross Q μ x s h
    rw [idem_mul_cross, cross_mul_idem]
  · rw [dif_pos (show ((s.relabel lam).relabel μ).Step m ((t.relabel lam).relabel μ) from h)]
    show idem Q μ t * up Q μ h * idem Q μ s = up Q μ h
    rw [idem_mul_up, up_mul_idem]
  · rw [dif_pos (show ((s.relabel lam).relabel μ).Step m ((t.relabel lam).relabel μ) from h)]
    show idem Q μ s * down Q μ h * idem Q μ t = down Q μ h
    rw [idem_mul_down, down_mul_idem]

end FloerLinks.Webster.RedKLR
