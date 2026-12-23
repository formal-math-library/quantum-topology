import Canon.Jacobi.TangleLift
import Canon.Lemmas.Jacobi.TangleSpace
import Canon.Lemmas.Jacobi.TangleIso
import Canon.Lemmas.Jacobi.VertexFree

/-!
# Functionals that count the legs of chord diagrams

A function of the numbers of legs at the sites, read on the diagrams without trivalent vertices
and set to zero on the diagrams with a trivalent vertex, respects all relations of the space of
Jacobi diagrams on a skeleton: the relations AS, IHX and the link relations only involve diagrams
with a trivalent vertex, and in an STU relation the two diagrams without the new vertex have the
same numbers of legs. These functionals show that classes of chord diagrams do not vanish and
tell apart chord diagrams with different numbers of feet on the components.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open TangleDiagram

variable (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind)

/-- The value of the leg-counting functional on a diagram. -/
def legCountFun (g : (S → ℕ) → k) (D : TangleDiagram S) : k :=
  if Fintype.card D.V = 0 then g D.numLegs else 0

/-- The linear functional on the space of diagrams on a skeleton whose value on a diagram without
trivalent vertices is `g` of the numbers of its legs at the sites, and whose value on a diagram
with a trivalent vertex is zero. -/
def legCount (g : (S → ℕ) → k) : TangleSpace k κ →ₗ[k] k :=
  lift (legCountFun k g)
    (fun D E h => by
      obtain ⟨f, e, -, hl⟩ := h
      have h1 : Fintype.card E.V = Fintype.card D.V := (Fintype.card_congr f).symm
      have h2 : E.numLegs = D.numLegs := by
        funext s
        have := (hl s).perm.length_eq
        rwa [List.length_map] at this
      unfold legCountFun
      rw [h1, h2])
    (fun D v i j _ => by
      have h1 : Fintype.card D.V ≠ 0 := (Fintype.card_pos_iff.mpr ⟨v⟩).ne'
      have h2 : Fintype.card (D.swapSlots v i j).V ≠ 0 := h1
      unfold legCountFun
      rw [if_neg h1, if_neg h2, neg_zero])
    (fun D v w hD _ => by
      have h1 : Fintype.card D.V ≠ 0 := (Fintype.card_pos_iff.mpr ⟨v⟩).ne'
      have h2 : Fintype.card (D.ihxSwap v w 1 hD (by decide)).V ≠ 0 := h1
      have h3 : Fintype.card (D.ihxSwap v w 2 hD (by decide)).V ≠ 0 := h1
      unfold legCountFun
      rw [if_neg h1, if_neg h2, if_neg h3, add_zero])
    (fun D s l₁ l₂ p q hpq _ _ => by
      have h1 : Fintype.card (D.fuse p q hpq).V ≠ 0 :=
        (Fintype.card_pos_iff.mpr ⟨(none : Option D.V)⟩).ne'
      have h2 : (D.permLegs (Equiv.swap p q)).numLegs = D.numLegs := by
        funext t
        exact List.length_map _
      have h3 : Fintype.card (D.permLegs (Equiv.swap p q)).V = Fintype.card D.V := rfl
      unfold legCountFun
      rw [if_neg h1, h2, h3, sub_self])
    (fun D s ℓ _ _ => by
      refine Finset.sum_eq_zero fun v _ => ?_
      have h1 : Fintype.card (D.fuse v.1 ℓ v.2).V ≠ 0 :=
        (Fintype.card_pos_iff.mpr ⟨(none : Option D.V)⟩).ne'
      unfold legCountFun
      rw [if_neg h1, ite_self])

/-- The value of the leg-counting functional on the class of a diagram. -/
theorem legCount_of (g : (S → ℕ) → k) (D : TangleDiagram S) :
    legCount k κ g (of k κ D) = if Fintype.card D.V = 0 then g D.numLegs else 0 := by
  rw [legCount, lift_of]
  rfl

/-- Over a nontrivial ring two diagrams without trivalent vertices that have different numbers
of legs at some site have different classes. -/
theorem of_ne_of_numLegs_ne [Nontrivial k] (D E : TangleDiagram S)
    (hD : Fintype.card D.V = 0) (hE : Fintype.card E.V = 0) (h : D.numLegs ≠ E.numLegs) :
    of k κ D ≠ of k κ E := by
  classical
  intro h0
  have h1 := legCount_of k κ (fun c => if c = D.numLegs then (1 : k) else 0) D
  have h2 := legCount_of k κ (fun c => if c = D.numLegs then (1 : k) else 0) E
  rw [if_pos hD, if_pos rfl] at h1
  rw [if_pos hE, if_neg (Ne.symm h), ← h0, h1] at h2
  exact one_ne_zero h2

end TangleSpace

end Jacobi

end
