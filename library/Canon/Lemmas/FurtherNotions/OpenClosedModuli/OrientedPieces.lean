/-
Orientations of a glued pair of spaces and of one piece determine that of the other.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.GluedOrientations
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.DetTheory

/-!
# Orientations of pieces

## Main results

* `StatementNotions.OpenModuli.IsPairGluing.exists_isGlued_left`, `eq_left_of_isGlued`
* `StatementNotions.OpenModuli.IsPairGluing.exists_isGlued_right`, `eq_right_of_isGlued`
-/

open DetCohomology

noncomputable section

namespace StatementNotions.OpenModuli

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {A : Set X}
  {B : Set Y} {C : Set Z}

namespace PairOrientation

theorem eq_or_eq_neg [Nonempty (Res (relCoboundary A))] (o p : PairOrientation A) :
    o = p ∨ o = -p := by
  obtain ⟨o, rfl⟩ := o.exists_toPair_eq
  obtain ⟨p, rfl⟩ := p.exists_toPair_eq
  rw [← Orientation.toPair_neg]
  exact (o.eq_or_eq_neg p).imp (congrArg _) (congrArg _)

theorem neg_ne [Nonempty (Res (relCoboundary A))] (o : PairOrientation A) : -o ≠ o := by
  obtain ⟨o, rfl⟩ := o.exists_toPair_eq
  exact fun h => o.neg_ne (Orientation.toPair_injective (o.toPair_neg.trans h))

end PairOrientation

open PairOrientation

namespace IsPairGluing

variable [Nonempty (Res (relCoboundary A))] [Nonempty (Res (relCoboundary B))] {i : C(X, Z)}
  {j : C(Y, Z)} {a a' : PairOrientation A} {b b' : PairOrientation B} {c : PairOrientation C}

theorem exists_isGlued_left (h : IsPairGluing A B C i j) (b : PairOrientation B)
    (c : PairOrientation C) : ∃ a : PairOrientation A, IsGlued i j a b c := by
  have := h.nonempty_res
  obtain ⟨r⟩ := ‹Nonempty (Res (relCoboundary A))›
  obtain ⟨c', hc⟩ := h.exists_isGlued (Orientation.nonempty_of_res r).some.toPair b
  rcases c.eq_or_eq_neg c' with rfl | rfl
  · exact ⟨_, hc⟩
  · exact ⟨_, hc.neg_left⟩

theorem eq_left_of_isGlued (h : IsPairGluing A B C i j) (H : IsGlued i j a b c)
    (H' : IsGlued i j a' b c) : a = a' := by
  have := h.nonempty_res
  refine (a.eq_or_eq_neg a').resolve_right ?_
  rintro rfl
  exact c.neg_ne (h.eq_of_isGlued H'.neg_left H)

theorem exists_isGlued_right (h : IsPairGluing A B C i j) (a : PairOrientation A)
    (c : PairOrientation C) : ∃ b : PairOrientation B, IsGlued i j a b c := by
  have := h.nonempty_res
  obtain ⟨r⟩ := ‹Nonempty (Res (relCoboundary B))›
  obtain ⟨c', hc⟩ := h.exists_isGlued a (Orientation.nonempty_of_res r).some.toPair
  rcases c.eq_or_eq_neg c' with rfl | rfl
  · exact ⟨_, hc⟩
  · exact ⟨_, hc.neg_right⟩

theorem eq_right_of_isGlued (h : IsPairGluing A B C i j) (H : IsGlued i j a b c)
    (H' : IsGlued i j a b' c) : b = b' := by
  have := h.nonempty_res
  refine (b.eq_or_eq_neg b').resolve_right ?_
  rintro rfl
  exact c.neg_ne (h.eq_of_isGlued H'.neg_right H)

end IsPairGluing

end StatementNotions.OpenModuli
