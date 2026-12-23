/-
The parts of the graded 2-vector spaces of a given degree.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.Objects

/-!
# The degree parts of graded 2-vector spaces

With two degrees every graded 2-vector space is the direct sum of its parts of the two degrees,
and there are only zero 1-morphisms between objects of different degrees.
-/

universe u v

open CategoryTheory CategoryTheory.Limits Bicategory
open scoped Classical

namespace HigherFusion.GradedTwoVect

variable {k : Type u} [Field k] {G : Type v}

/-- The summands of degree `g`. -/
@[implicit_reducible]
noncomputable def part (X : GradedTwoVect k G) (g : G) : GradedTwoVect k G :=
  ⟨{x : X.ι // X.deg x = g}, fun x => X.deg x.1⟩

/-- The objects all of whose summands have degree `g`. -/
def IsPure (g : G) (X : GradedTwoVect k G) : Prop := ∀ x, X.deg x = g

/-- Between objects pure of different degrees there are only zero 1-morphisms. -/
theorem isZero_of_isPure {g g' : G} (hne : g ≠ g') {X Y : GradedTwoVect k G} (f : X ⟶ Y)
    (hX : IsPure g X) (hY : IsPure g' Y) : IsZero f :=
  isZero_of_isEmpty
    ⟨fun b => hne ((hX (f.src b)).symm.trans ((deg_eq f b).symm.trans (hY (f.tgt b))))⟩

/-- With two degrees every object is the sum of its parts of the two degrees. -/
theorem exists_directSum_parts {g g' : G} (hne : g ≠ g') (hor : ∀ x, x = g ∨ x = g')
    (m : GradedTwoVect k G) :
    ∃ (p q : GradedTwoVect k G) (S : BinaryDirectSum p q),
      IsPure g p ∧ IsPure g' q ∧ Nonempty (Bicategory.Equivalence S.pt m) := by
  obtain ⟨S, hS⟩ := exists_binaryDirectSum_pt (part m g) (part m g')
  refine ⟨part m g, part m g', S, fun x => x.2, fun x => x.2, hS ▸ ?_⟩
  refine nonempty_equivalence ⟨Sum.elim Subtype.val Subtype.val,
    fun x => if h : m.deg x = g then Sum.inl ⟨x, h⟩
      else Sum.inr ⟨x, (hor _).resolve_left h⟩, ?_, ?_⟩ (by rintro (_ | _) <;> rfl)
  · rintro (⟨x, hx⟩ | ⟨x, hx⟩)
    · exact dif_pos hx
    · exact dif_neg fun e : m.deg x = g => hne (e.symm.trans hx)
  · intro x
    by_cases h : m.deg x = g
    · exact (congrArg (Sum.elim Subtype.val Subtype.val) (dif_pos h)).trans rfl
    · exact (congrArg (Sum.elim Subtype.val Subtype.val) (dif_neg h)).trans rfl

end HigherFusion.GradedTwoVect
