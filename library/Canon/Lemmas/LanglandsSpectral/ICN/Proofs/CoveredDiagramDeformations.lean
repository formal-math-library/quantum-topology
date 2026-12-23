import Canon.Lemmas.InfinityCat.PathFibreProduct.MapTerms
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.DiagramLocality
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.DiagramSquares
import Canon.Lemmas.LanglandsSpectral.LS.CurveGluing

/-!
# Connected deformations of maps out of a covered diagram

When a finite diagram of classical points is covered by two parts, maps out of it form the fibre
product of those out of the parts over those out of the intersection.  So their deformations over
`T ⊕ N[n + 1]` are connected when those of the parts are and those of the intersection are in
degrees `n` and `n + 1`.

## Main results

* `LanglandsSpectral.isEquivalenceOver_diagramParts`
* `LanglandsSpectral.injectiveOnShift_diagramStack_of_cover`
-/

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicGeometry DerivedGeometry InfinityCat
open SSet (overFibreMap leftFibrations)

noncomputable section

namespace LanglandsSpectral

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {J : Type (u + 1)} [Category.{u} J] (F : J ⥤ ReductionPoint X) (P Q : ObjectProperty J)
  (Z : Prestack k)

omit [CharZero k] in
/-- The restrictions to two parts agree on the intersection. -/
theorem diagramRestrict_parts :
    diagramRestrict (F := F) Z P.ι rfl ≫ diagramRestrict (F := P.ι ⋙ F) Z
        (ObjectProperty.ιOfLE (inf_le_left : P ⊓ Q ≤ P)) (rfl : _ = (P ⊓ Q).ι ⋙ F) =
      diagramRestrict (F := F) Z Q.ι rfl ≫ diagramRestrict (F := Q.ι ⋙ F) Z
        (ObjectProperty.ιOfLE (inf_le_right : P ⊓ Q ≤ Q)) (rfl : _ = (P ⊓ Q).ι ⋙ F) := by
  rw [diagramRestrict_comp, diagramRestrict_comp]
  exact diagramRestrict_congr Z (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => by simp) _

/-- Maps out of a diagram to the fibre product of those out of two parts. -/
abbrev diagramParts :
    (diagramStack F Z).obj ⟶ pathFibreProduct
      (diagramRestrict (F := P.ι ⋙ F) Z
        (ObjectProperty.ιOfLE (inf_le_left : P ⊓ Q ≤ P)) (rfl : _ = (P ⊓ Q).ι ⋙ F))
      (diagramRestrict (F := Q.ι ⋙ F) Z
        (ObjectProperty.ιOfLE (inf_le_right : P ⊓ Q ≤ Q)) (rfl : _ = (P ⊓ Q).ι ⋙ F)) :=
  pathFibreProduct.lift _ _ (diagramRestrict_parts F P Q Z)

variable {F P Q Z}

omit [CharZero k] in
/-- **Maps out of a covered diagram are those out of the parts.** -/
theorem isEquivalenceOver_diagramParts (hPQ : ∀ ⦃x y : J⦄, (x ⟶ y) → ¬ P x → Q y)
    (hQP : ∀ ⦃x y : J⦄, (x ⟶ y) → ¬ Q x → P y) :
    IsEquivalenceOver (diagramStack F Z).obj.hom (pathFibreProduct _ _).hom
      (diagramParts F P Q Z).left :=
  have := animatedAlgebras.quasicategory k
  isEquivalenceOver_of_isWeakEquivalence_fibres (diagramStack F Z).property
    (pathFibreProduct.leftFibrations_hom _ _ (diagramStack _ Z).property
      (diagramStack _ Z).property (diagramStack _ Z).property) _ fun s =>
    (pathFibreProduct.isWeakEquivalence_fibre_lift_iff _ _ (diagramStack _ Z).property
      (diagramStack _ Z).property (diagramStack _ Z).property _ _ _ s).2
      (isHomotopyPullback_fibre_diagramRestrict F P Q Z hPQ hQP s)

/-- **Connected deformations from those of the parts and of the intersection.** -/
theorem injectiveOnShift_diagramStack_of_cover (hPQ : ∀ ⦃x y : J⦄, (x ⟶ y) → ¬ P x → Q y)
    (hQP : ∀ ⦃x y : J⦄, (x ⟶ y) → ¬ Q x → P y) (hZ : IsPostnikovLocal Z.obj) {n : ℕ}
    (hP : InjectiveOnShift (diagramStack (P.ι ⋙ F) Z).obj ((n : ℤ) + 1))
    (hQ : InjectiveOnShift (diagramStack (Q.ι ⋙ F) Z).obj ((n : ℤ) + 1))
    (h₁ : InjectiveOnShift (diagramStack ((P ⊓ Q).ι ⋙ F) Z).obj ((n : ℤ) + 1))
    (h₀ : InjectiveOnShift (diagramStack ((P ⊓ Q).ι ⋙ F) Z).obj n) :
    InjectiveOnShift (diagramStack F Z).obj ((n : ℤ) + 1) :=
  (InjectiveOnShift.pathFibreProduct _ _ (diagramStack _ Z).property (diagramStack _ Z).property
    (diagramStack _ Z).property n hP hQ h₁ h₀ (isPostnikovLocal_diagramStack _ hZ)
    ).of_isEquivalenceOver (diagramStack F Z).property
      (pathFibreProduct.leftFibrations_hom _ _ (diagramStack _ Z).property
        (diagramStack _ Z).property (diagramStack _ Z).property) _
      (isEquivalenceOver_diagramParts hPQ hQP)

end LanglandsSpectral

end
