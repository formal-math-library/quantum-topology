/-
Stacks of pieces of diagrams with crossing red strands, after Webster, Knot invariants and
higher representation theory, §6.1.
-/
import Canon.Lemmas.KLR.StackValue
import Canon.KLR.StendhalDiagramAlgebra
import Canon.KLR.ViolatedDiagram
import Canon.Lemmas.KLR.StendhalNeighbours
import Canon.Lemmas.KLR.TensorProductFlip

/-!
# Stacks of `w`-Stendhal pieces

* Stacks are put on top of each other (`WStendhalDiagram.IsStack.append`), and pieces of
  Stendhal diagrams do not change the permutation traced by the red strands.
* A value of the stacks of black pieces that turns stacking into products and does not see
  exchanges of heights gives a representation of the relations of `T̃̃`
  (`WStendhalDiagram.StackValue.lift_eq`).
-/

universe u v w

namespace KLR.WStendhalDiagram

open KLRAlgebra (lo hi)
open StendhalAlgebra (Gen genTop genBottom DiagramRel)

variable {I : Type u} {l : ℕ} {lam lam' : Fin l → I → ℕ} {ν : Multiset I}

/-- The bottom of a stack is determined by the stack and its top. -/
theorem IsStack.bottom_unique {D : List (Piece lam ν)} {a a' c : StendhalTriple lam ν}
    (h : IsStack D a c) (h' : IsStack D a' c) : a = a' := by
  induction D generalizing c with
  | nil => exact (show a = c from h).trans (show a' = c from h').symm
  | cons p D ih => exact ih h.2.2 h'.2.2

/-- The top of a stack is determined by the stack and its bottom. -/
theorem IsStack.top_unique {D : List (Piece lam ν)} {a c c' : StendhalTriple lam ν}
    (h : IsStack D a c) (h' : IsStack D a c') : c = c' := by
  cases D with
  | nil => exact (show a = c from h).symm.trans h'
  | cons p D => exact h.2.1.symm.trans h'.2.1

/-- A stack of two lists is a stack of each of them. -/
theorem IsStack.split {D D' : List (Piece lam ν)} {a c : StendhalTriple lam ν}
    (h : IsStack (D ++ D') a c) : ∃ b, IsStack D b c ∧ IsStack D' a b := by
  induction D generalizing c with
  | nil => exact ⟨c, rfl, h⟩
  | cons p D ih =>
    obtain ⟨b, h1, h2⟩ := ih h.2.2
    exact ⟨b, ⟨h.1, h.2.1, h1⟩, h2⟩

/-- The permutation traced by two stacks, one over the other. -/
theorem redPerm_append (D D' : List (Piece lam ν)) :
    redPerm (D ++ D') = redPerm D * redPerm D' := by
  simp [redPerm]

/-- Pieces of Stendhal diagrams do not permute the red strands. -/
theorem redPerm_map_inl (u : List (StendhalDiagram.Piece lam ν)) :
    redPerm (u.map Sum.inl) = 1 := by
  induction u with
  | nil => rfl
  | cons p u ih =>
    rw [List.map_cons, redPerm, List.map_cons, List.prod_cons]
    exact (one_mul _).trans ih

/-- Pieces of Stendhal diagrams have no crossing of red strands. -/
theorem sum_redCount_map_inl (u : List (StendhalDiagram.Piece lam ν)) :
    ((u.map Sum.inl).map (Piece.redCount : Piece lam ν → ℕ)).sum = 0 := by
  induction u with
  | nil => rfl
  | cons p u ih => simp [Piece.redCount]

/-- Black pieces above a stack keep it reduced. -/
theorem IsReducedFor.black_append {w : Equiv.Perm (Fin l)} {D : List (Piece lam ν)}
    (h : IsReducedFor w D) (u : List (StendhalDiagram.Piece lam ν)) :
    IsReducedFor w (u.map Sum.inl ++ D) := by
  constructor
  · rw [redPerm_append, redPerm_map_inl, one_mul, h.1]
  · rw [List.map_append, List.sum_append, sum_redCount_map_inl, zero_add, h.2]

/-- Black pieces below a stack keep it reduced. -/
theorem IsReducedFor.append_black {w : Equiv.Perm (Fin l)} {D : List (Piece lam ν)}
    (h : IsReducedFor w D) (u : List (StendhalDiagram.Piece lam ν)) :
    IsReducedFor w (D ++ u.map Sum.inl) := by
  constructor
  · rw [redPerm_append, redPerm_map_inl, mul_one, h.1]
  · rw [List.map_append, List.sum_append, sum_redCount_map_inl, add_zero, h.2]

/-- Reducedness does not see black pieces above a stack. -/
theorem IsReducedFor.of_black_append {w : Equiv.Perm (Fin l)} {D : List (Piece lam ν)}
    {u : List (StendhalDiagram.Piece lam ν)} (h : IsReducedFor w (u.map Sum.inl ++ D)) :
    IsReducedFor w D := by
  constructor
  · rw [← h.1, redPerm_append, redPerm_map_inl, one_mul]
  · rw [← h.2, List.map_append, List.sum_append, sum_redCount_map_inl, zero_add]

/-- Reducedness does not see black pieces below a stack. -/
theorem IsReducedFor.of_append_black {w : Equiv.Perm (Fin l)} {D : List (Piece lam ν)}
    {u : List (StendhalDiagram.Piece lam ν)} (h : IsReducedFor w (D ++ u.map Sum.inl)) :
    IsReducedFor w D := by
  constructor
  · rw [← h.1, redPerm_append, redPerm_map_inl, mul_one]
  · rw [← h.2, List.map_append, List.sum_append, sum_redCount_map_inl, add_zero]

/-- Pieces above and below an exchange of heights are kept. -/
theorem Slide.append {D D' : List (Piece lam ν)} (h : Slide D D') (x y : List (Piece lam ν)) :
    Slide (x ++ D ++ y) (x ++ D' ++ y) := by
  obtain ⟨u, v, p, q, he, rfl, rfl⟩ := h
  exact ⟨x ++ u, v ++ y, p, q, he, by simp, by simp⟩

/-- Pieces above an exchange of heights are kept. -/
theorem Slide.append_left {D D' : List (Piece lam ν)} (h : Slide D D') (x : List (Piece lam ν)) :
    Slide (x ++ D) (x ++ D') := by
  simpa using h.append x []

/-- Pieces below an exchange of heights are kept. -/
theorem Slide.append_right {D D' : List (Piece lam ν)} (h : Slide D D') (y : List (Piece lam ν)) :
    Slide (D ++ y) (D' ++ y) := by
  simpa using h.append [] y

variable (lam) in
/-- The pieces of a generating diagram, for the red labels `lam`: none for straight strands. -/
def genPieces : Gen lam' ν → List (StendhalDiagram.Piece lam ν) :=
  Sum.elim (fun _ => []) (Sum.elim (fun x => [StendhalDiagram.dot x.1 (x.2.relabel lam)])
    (Sum.elim (fun x => [StendhalDiagram.cross x.1.1 (x.1.2.relabel lam)])
      (Sum.elim (fun x => [StendhalDiagram.left x.1.1 (x.1.2.1.relabel lam) (x.1.2.2.relabel lam)])
        (fun x => [StendhalDiagram.right x.1.1 (x.1.2.1.relabel lam)
          (x.1.2.2.relabel lam)]))))

variable (lam) in
/-- The pieces of a generating diagram make a stack between its two triples. -/
theorem isStack_genPieces (g : Gen lam' ν) :
    IsStack ((genPieces lam g).map Sum.inl) ((genBottom g).relabel lam)
      ((genTop g).relabel lam) := by
  rcases g with s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
  · rfl
  · exact ⟨trivial, rfl, rfl⟩
  · exact ⟨StendhalTriple.neighbours_of_adjacent (s := s.relabel lam) h, rfl, rfl⟩
  · exact ⟨h, rfl, rfl⟩
  · exact ⟨h, rfl, rfl⟩

variable {k : Type v} [CommRing k] {A : Type w} [Semiring A] [Algebra k A]
  (V : StackValue (ν := ν) lam k A)

/-- The value of a generating diagram. -/
def StackValue.gen (g : Gen lam' ν) : A :=
  V.val (genPieces lam g) _ _ (isStack_genPieces lam g)

/-- The value of a stack of equal pieces is the same. -/
theorem StackValue.val_congr {u u' : List (StendhalDiagram.Piece lam ν)}
    {a b : StendhalTriple lam ν} (e : u = u') (h : IsStack (u.map Sum.inl) a b) :
    V.val u a b h = V.val u' a b (e ▸ h) := by
  subst e; rfl

/-- Two pairs of generating diagrams on top of each other that differ by an exchange of heights
have the same value. -/
theorem StackValue.gen_mul_gen (g g' j j' : Gen lam' ν) (hg : genBottom g = genTop g')
    (hj : genBottom j = genTop j') (hb : genBottom g' = genBottom j') (ht : genTop g = genTop j)
    (he : StendhalDiagram.Exchange (genPieces lam g ++ genPieces lam g')
      (genPieces lam j ++ genPieces lam j')) :
    V.gen g * V.gen g' = V.gen j * V.gen j' := by
  have main : ∀ (u u' v v' : List (StendhalDiagram.Piece lam ν))
      (a b b' c e e' a' c' : StendhalTriple lam ν) (hu : IsStack (u.map Sum.inl) b c)
      (hu' : IsStack (u'.map Sum.inl) a b') (hv : IsStack (v.map Sum.inl) e c')
      (hv' : IsStack (v'.map Sum.inl) a' e'), b = b' → e = e' → a = a' → c = c' →
      StendhalDiagram.Exchange (u ++ u') (v ++ v') →
      V.val u b c hu * V.val u' a b' hu' = V.val v e c' hv * V.val v' a' e' hv' := by
    intro u u' v v' a b b' c e e' a' c' hu hu' hv hv' h1 h2 h3 h4 hx
    subst h1 h2 h3 h4
    rw [V.val_mul, V.val_mul]
    exact V.val_exchange _ _ hx
  exact main _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (congrArg _ hg) (congrArg _ hj) (congrArg _ hb)
    (congrArg _ ht) he

/-- Straight diagrams above and below a generating diagram do not change its value. -/
theorem StackValue.idem_mul_gen_mul_idem (g : Gen lam' ν) :
    V.gen (Sum3.in₀ (genTop g) : Gen lam' ν) * V.gen g *
      V.gen (Sum3.in₀ (genBottom g) : Gen lam' ν) = V.gen g := by
  have main : ∀ (u : List (StendhalDiagram.Piece lam ν)) (a b : StendhalTriple lam ν)
      (h : IsStack (u.map Sum.inl) a b) (ha : IsStack (([] : List _).map Sum.inl) a a)
      (hb : IsStack (([] : List _).map Sum.inl) b b),
      V.val [] b b hb * V.val u a b h * V.val [] a a ha = V.val u a b h := by
    intro u a b h ha hb
    rw [V.val_mul, V.val_mul, V.val_congr (List.append_nil _)]
    rfl
  exact main _ _ _ _ rfl rfl

/-- A value of stacks satisfies the relations of `T̃̃`, whatever the red labels. -/
theorem StackValue.lift_eq ⦃p q : FreeAlgebra k (Gen lam' ν)⦄ (h : DiagramRel p q) :
    FreeAlgebra.lift k V.gen p = FreeAlgebra.lift k V.gen q := by
  rcases h with h | ⟨h, hn⟩
  · rcases h with ⟨s, rfl, rfl⟩ | ⟨s, t, hst, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a, s, rfl, rfl⟩ |
      ⟨a, s, h, rfl, rfl⟩ | ⟨m, s, t, h, rfl, rfl⟩ | ⟨m, s, t, h, rfl, rfl⟩
    · simp only [map_mul, StendhalAlgebra.idemF, FreeAlgebra.lift_ι_apply]
      exact V.val_mul _ _
    · simp only [map_mul, map_zero, StendhalAlgebra.idemF, FreeAlgebra.lift_ι_apply]
      exact V.val_mul_of_ne _ _ fun e =>
        hst (congrArg (StendhalTriple.relabel (lam := lam) lam') e :)
    · rw [map_one, ← V.sum_nil]
      have e1 := AddMonoidHom.map_finsum
        (AddMonoidHomClass.toAddMonoidHom (FreeAlgebra.lift k (V.gen : Gen lam' ν → A)))
        (f := fun s : StendhalTriple lam' ν => StendhalAlgebra.idemF (k := k) s)
        (Set.toFinite _)
      refine e1.trans ?_
      rw [finsum_eq_sum_of_fintype]
      refine Fintype.sum_equiv
        ⟨StendhalTriple.relabel lam, StendhalTriple.relabel lam', fun _ => rfl, fun _ => rfl⟩ _ _
        fun s => ?_
      exact FreeAlgebra.lift_ι_apply _ _
    all_goals
      simp only [map_mul, StendhalAlgebra.idemF, StendhalAlgebra.dotF, StendhalAlgebra.crossF,
        StendhalAlgebra.upF, StendhalAlgebra.downF, FreeAlgebra.lift_ι_apply]
    · exact V.idem_mul_gen_mul_idem (Sum3.in₁ (a, s))
    · exact V.idem_mul_gen_mul_idem (Sum3.in₂ (Sum3.in₀ ⟨(a, s), h⟩))
    · exact V.idem_mul_gen_mul_idem (Sum3.in₂ (Sum3.in₁ ⟨(m, s, t), h⟩))
    · exact V.idem_mul_gen_mul_idem (Sum3.in₂ (Sum3.in₂ ⟨(m, s, t), h⟩))
  · rcases h with ⟨a, b, s, rfl, rfl⟩ | ⟨a, b, s, h, hb1, hb2, rfl, rfl⟩ |
      ⟨a, b, s, ha, hb, h1, h2, h3, rfl, rfl⟩ | ⟨b, m, s, t, h, rfl, rfl⟩ |
      ⟨b, m, s, t, h, rfl, rfl⟩ | ⟨a, m, s, t, h, h', hs, ht, rfl, rfl⟩ |
      ⟨a, m, s, t, h, h', hs, ht, rfl, rfl⟩ |
      ⟨m, m', s, t, t', u, h1, h2, h1', h2', hm, rfl, rfl⟩ |
      ⟨m, m', s, t, t', u, h1, h2, h1', h2', hm, rfl, rfl⟩ |
      ⟨m, m', s, t, t', u, h1, h2, h1', h2', hm, rfl, rfl⟩
    all_goals
      simp only [map_mul, StendhalAlgebra.dotF, StendhalAlgebra.crossF, StendhalAlgebra.upF,
        StendhalAlgebra.downF, FreeAlgebra.lift_ι_apply]
    · rcases eq_or_ne a b with rfl | hab
      · rfl
      exact V.gen_mul_gen _ _ _ _ rfl rfl rfl rfl (Or.inl ⟨a, b, _, hab, rfl, rfl⟩)
    · exact V.gen_mul_gen _ _ _ _ rfl rfl rfl rfl
        (Or.inr (Or.inl ⟨a, b, _, hb1, hb2, rfl, rfl⟩))
    · exact V.gen_mul_gen _ _ _ _ rfl rfl rfl
        (StendhalTriple.swap_swap_far h1 h2 h3 s)
        (Or.inr (Or.inr (Or.inl ⟨a, b, s.relabel lam, h1, h2, h3, rfl, rfl⟩)))
    · exact V.gen_mul_gen _ _ _ _ rfl rfl rfl rfl
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, m, _, _, fun e => hn
          (Or.inl ⟨m, s, t, h, by rw [show b = h.strand from Fin.ext e],
            by rw [show b = h.strand from Fin.ext e]⟩), rfl, rfl⟩))))
    · exact V.gen_mul_gen _ _ _ _ rfl rfl rfl rfl
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, m, s.relabel lam, t.relabel lam, fun e => hn
          (Or.inr ⟨m, s, t, h, by rw [show b = h.strand from Fin.ext e],
            by rw [show b = h.strand from Fin.ext e]⟩), rfl, rfl⟩)))))
    · exact V.gen_mul_gen _ _ _ _ rfl rfl rfl rfl
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨a, m, s.relabel lam, t.relabel lam, rfl, rfl⟩))))))
    · exact V.gen_mul_gen _ _ _ _ rfl rfl rfl rfl
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨a, m, s.relabel lam, t.relabel lam, rfl, rfl⟩)))))))
    · exact V.gen_mul_gen _ _ _ _ rfl rfl rfl rfl
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨m, m', s.relabel lam, t.relabel lam, t'.relabel lam, u.relabel lam, hm, rfl, rfl⟩))))))))
    · exact V.gen_mul_gen _ _ _ _ rfl rfl rfl rfl
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨m, m', s.relabel lam, t.relabel lam, t'.relabel lam, u.relabel lam, hm, rfl,
            rfl⟩)))))))))
    · exact V.gen_mul_gen _ _ _ _ rfl rfl rfl rfl
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨m, m', s.relabel lam, t.relabel lam, t'.relabel lam, u.relabel lam, hm, rfl,
            rfl⟩)))))))))

end KLR.WStendhalDiagram
