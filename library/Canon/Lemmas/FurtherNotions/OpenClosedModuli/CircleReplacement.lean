/-
Replacing the closed boundary of open-closed surfaces by a twisted complex.
-/
import Canon.Lemmas.CategoryTheory.Twisted.Cylinders
import Canon.Lemmas.CategoryTheory.Twisted.MarkedFamilies
import Canon.Lemmas.CategoryTheory.Twisted.Objects
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.CirclePowers

/-!
# Replacing circles by twisted complexes

Let the objects of a differential graded category be the boundaries of open–closed surfaces. If a
twisted complex resolves the circle, then the category is quasi-isomorphic to that on the unions of
open boundaries and copies of the complex.

## Main definitions

* `FurtherNotions.OpenClosedModuli.circleArrow`: unions of copies of a morphism to the circle with the
  open part of a boundary.

## Main results

* `FurtherNotions.OpenClosedModuli.joined_of_circle`
-/

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

open CategoryTheory ChainDGCategory ChainFactorization DGSymmetricMonoidalCategory MarkedCategory
  OpenCategory TwistedComplexes

variable {K : Type u} [Field K] {L : Type u} {E : Type u} [Category.{u} E] [Preadditive E]
  [Linear K E] [ChainDGCategory K E] [DGSymmetricMonoidalCategory K E]
  {F : OpenClosedBoundary L → E} {U : TwistedComplexes.{u} K E}
  {A : U ⟶ (inclusion K E).obj (F (circleBoundary L))}

/-- The union of copies of a morphism to the circle, one for each circle of `s`, with the open part
of `s`. -/
abbrev circleArrow (hA : closedDegZero _ A) (s : OpenClosedBoundary L) :
    ClosedArrow K (TwistedComplexes.{u} K E) :=
  power ⟨U, _, A, hA⟩ s.numClosed (.ofObj K ((inclusion K E).obj (F (withCircles s 0))))

variable {I : Type u} {o : OpenClosedBoundary L} {T : I → Set (OpenClosedBoundary L)}
  {V : I → MorphismProperty E}

/-- **Replacing circles by twisted complexes.** -/
theorem joined_of_circle (hF : ∀ α β, tensorObj (F α) (F β) = F (α.union β))
    (hF' : Function.Bijective F) (hV : ∀ i, IsHomological K (V i)) (hA : closedDegZero _ A)
    {x : ObjectFamily K (TwistedComplexes.{u} K E) (OpenClosedBoundary.union (Λ := L))}
    (ho : IsSelfUnit (R := K) (F o)) (hx' : IsSelfUnit (R := K) (x.obj o))
    (hx : ∀ s, ClosedIso (power U s.numClosed ((inclusion K E).obj (F (withCircles s 0))))
      (x.obj s))
    (h₁ : ∀ s Z, IsHomologyIso (d (circleArrow hA s).target ((inclusion K E).obj Z))
      (d (circleArrow hA s).source _) (Linear.leftComp K _ (circleArrow hA s).hom))
    (h₂ : ∀ s t, IsHomologyIso (d (x.obj s) (circleArrow hA t).source)
      (d _ (circleArrow hA t).target) (Linear.rightComp K _ (circleArrow hA t).hom))
    (h₀ : o.numClosed = 0) (hT : ∀ i, ∀ s ∈ T i, s.numClosed = 0) :
    Joined (ofClasses F ho T hV) (ofFamily x hx' T fun i => isHomological_classOf (hV i)) := by
  have e (s : OpenClosedBoundary L) := power_circle (R := K) hF s s.numClosed
  refine .trans _ _ _ (Joined.of_eq (hy := (e o).symm ▸ ho) (funext fun s => (e s).symm)) ?_
  exact joined_of_cylinder (inclusion.{u} K E) isHomologyIso_inclusion (cylinder ⟨U, _, A, hA⟩) rfl
    (fun s => s.numClosed) (fun s => F (withCircles s 0)) (fun _ _ => rfl)
    (fun s t => hF _ _ ▸ .refl _) (bijective_power_circle hF hF') hx h₁ h₂ h₀ hT
    fun i X Y => classOf_inclusion_iff (hV i)

end FurtherNotions.OpenClosedModuli
