/-
Markings of a string picture and the induction that moves the marks to the top of the strings.
-/
import Canon.Lemmas.Kontsevich.Milnor.StringPictureEdges

/-!
# Markings of a string picture

A *marking* of a string picture is a list of marks, a mark being a point of an edge, given by the
edge and a height in the closed interval of heights of the edge.  In the comparison of the
Kontsevich integral of a string link with the Wirtinger–KZ system, a marking stands for the chords
from its marks to an extra strand, met along that strand in the order of the list.

This file contains the one combinatorial step of that comparison.  A quantity that depends on a
number `d` and on a marking vanishes on all markings as soon as

* it vanishes when all marks are at the top ends of the strings,
* it does not change when a mark passes a critical point, from an edge to the next one, and
* if it vanishes on all markings for the numbers below `d`, then for the number `d` it does not
  change when one mark moves along its edge.

Indeed every mark can then be moved along its string up to the top end.

## Main definitions

* `Kontsevich.Milnor.StringPicture.IsMarking`: the heights of the marks lie in the closed
  intervals of their edges.
* `Kontsevich.Milnor.StringPicture.IsTopMark`: a mark at the top end of a string.

## Main results

* `Kontsevich.Milnor.StringPicture.eq_zero_of_forall_move`: the induction.
-/

open Set

namespace Kontsevich

namespace Milnor

namespace StringPicture

variable {m : ℕ} (N : StringPicture m)

/-- A list of marks `(e, t)`, an edge and a height, is a marking of the string picture: the height
of each mark lies in the closed interval of heights of its edge. -/
def IsMarking (μ : List (Fin N.c × ℝ)) : Prop :=
  ∀ x ∈ μ, x.2 ∈ Icc (N.lo x.1) (N.hi x.1)

/-- The mark `(e, t)` is the top end of a string: `e` is the first edge of its string and `t` is
the upper end of its interval of heights. -/
def IsTopMark (x : Fin N.c × ℝ) : Prop :=
  N.IsFirst x.1 ∧ x.2 = N.hi x.1

variable {N}

/-- The empty list is a marking. -/
theorem isMarking_nil : N.IsMarking [] := fun _ hx => absurd hx List.not_mem_nil

/-- A list with a first mark is a marking exactly if the first mark lies on its edge and the
rest is a marking. -/
theorem isMarking_cons {x : Fin N.c × ℝ} {μ : List (Fin N.c × ℝ)} :
    N.IsMarking (x :: μ) ↔ x.2 ∈ Icc (N.lo x.1) (N.hi x.1) ∧ N.IsMarking μ :=
  List.forall_mem_cons

/-- A list put together from two lists is a marking exactly if both are. -/
theorem isMarking_append {μ₁ μ₂ : List (Fin N.c × ℝ)} :
    N.IsMarking (μ₁ ++ μ₂) ↔ N.IsMarking μ₁ ∧ N.IsMarking μ₂ :=
  List.forall_mem_append

/-- A marking with one more mark in the middle. -/
theorem IsMarking.insert {μ₁ μ₂ : List (Fin N.c × ℝ)} (h₁ : N.IsMarking μ₁)
    (h₂ : N.IsMarking μ₂) {e : Fin N.c} {t : ℝ} (ht : t ∈ Icc (N.lo e) (N.hi e)) :
    N.IsMarking (μ₁ ++ (e, t) :: μ₂) :=
  isMarking_append.2 ⟨h₁, isMarking_cons.2 ⟨ht, h₂⟩⟩

/-- **Moving the marks to the top.**  Let `E d μ` depend on a number `d` and a list `μ` of marks of
a string picture in which every edge has heights and the level of each critical point lies in
the closed intervals of its two edges.  Suppose that `E` vanishes when all marks are top ends of
strings, that it does not change when a mark at a critical point passes from one of the two edges
to the other, and that, for each `d`, if `E d'` vanishes on all markings for all `d' < d`, then
`E d` does not change when one mark moves along its edge.  Then `E` vanishes on all markings. -/
theorem eq_zero_of_forall_move {A : Type*} [Zero A] (E : ℕ → List (Fin N.c × ℝ) → A)
    (hle : ∀ e, N.lo e ≤ N.hi e)
    (hlev : ∀ q, N.IsTip q → N.tipLevel q ∈ Icc (N.lo q) (N.hi q) ∧
      N.tipLevel q ∈ Icc (N.lo (N.next q)) (N.hi (N.next q)))
    (htop : ∀ d μ, (∀ x ∈ μ, N.IsTopMark x) → E d μ = 0)
    (htip : ∀ d μ₁ μ₂ q, N.IsTip q → N.IsMarking μ₁ → N.IsMarking μ₂ →
      E d (μ₁ ++ (N.next q, N.tipLevel q) :: μ₂) = E d (μ₁ ++ (q, N.tipLevel q) :: μ₂))
    (hmove : ∀ d, (∀ d' < d, ∀ μ, N.IsMarking μ → E d' μ = 0) →
      ∀ μ₁ μ₂ e, N.IsMarking μ₁ → N.IsMarking μ₂ →
        ∀ t ∈ Icc (N.lo e) (N.hi e), ∀ t' ∈ Icc (N.lo e) (N.hi e),
          E d (μ₁ ++ (e, t) :: μ₂) = E d (μ₁ ++ (e, t') :: μ₂))
    (d : ℕ) (μ : List (Fin N.c × ℝ)) (hμ : N.IsMarking μ) : E d μ = 0 := by
  induction d using Nat.strong_induction_on generalizing μ with
  | _ d ih =>
    have mv := hmove d fun d' hd' μ hμ => ih d' hd' μ hμ
    -- one mark can be replaced by a top end
    have key : ∀ (k : ℕ) (e : Fin N.c), (e : ℕ) = k → ∀ μ₁ μ₂, N.IsMarking μ₁ → N.IsMarking μ₂ →
        ∀ t ∈ Icc (N.lo e) (N.hi e),
          ∃ x, N.IsTopMark x ∧ E d (μ₁ ++ (e, t) :: μ₂) = E d (μ₁ ++ x :: μ₂) := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ihk =>
        intro e hek μ₁ μ₂ h₁ h₂ t ht
        by_cases hf : N.IsFirst e
        · exact ⟨(e, N.hi e), ⟨hf, rfl⟩,
            mv μ₁ μ₂ e h₁ h₂ t ht (N.hi e) ⟨hle e, le_rfl⟩⟩
        · obtain ⟨q, hq, rfl⟩ := exists_isTip_of_not_isFirst hf
          obtain ⟨x, hx, hxE⟩ := ihk (q : ℕ) (by rw [← hek, hq.val_next]; exact Nat.lt_succ_self _)
            q rfl μ₁ μ₂ h₁ h₂ (N.tipLevel q) (hlev q hq).1
          exact ⟨x, hx, by
            rw [mv μ₁ μ₂ (N.next q) h₁ h₂ t ht (N.tipLevel q) (hlev q hq).2,
              htip d μ₁ μ₂ q hq h₁ h₂, hxE]⟩
    -- all marks, one after the other
    have main : ∀ μ₂ μ₁ : List (Fin N.c × ℝ), (∀ x ∈ μ₁, N.IsTopMark x) → N.IsMarking μ₂ →
        E d (μ₁ ++ μ₂) = 0 := by
      intro μ₂
      induction μ₂ with
      | nil => intro μ₁ h₁ _; rw [List.append_nil]; exact htop d μ₁ h₁
      | cons y μ₂ ih₂ =>
        intro μ₁ h₁ h₂
        obtain ⟨hy, h₂'⟩ := isMarking_cons.1 h₂
        have hμ₁ : N.IsMarking μ₁ := fun x hx => by
          rw [(h₁ x hx).2]; exact ⟨hle _, le_rfl⟩
        obtain ⟨x, hx, hxE⟩ := key (y.1 : ℕ) y.1 rfl μ₁ μ₂ hμ₁ h₂' y.2 hy
        rw [hxE, List.append_cons]
        exact ih₂ (μ₁ ++ [x]) (by
          intro z hz
          rcases List.mem_append.1 hz with hz | hz
          · exact h₁ z hz
          · rw [List.mem_singleton.1 hz]; exact hx) h₂'
    simpa using main μ [] (fun _ hx => absurd hx List.not_mem_nil) hμ

end StringPicture

end Milnor

end Kontsevich
