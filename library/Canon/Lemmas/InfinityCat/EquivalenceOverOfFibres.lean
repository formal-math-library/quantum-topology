import Canon.InfinityCat.EquivalenceOver
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.LeftStraighten.FibrewiseEquivalence
import Canon.Lemmas.InfinityCat.LocalFibrewiseInvertible
import Canon.Lemmas.InfinityCat.UniversalMapFactor

/-!
# Maps of left fibrations that are equivalences on fibres

A map of left fibrations over a quasicategory that is a weak homotopy equivalence on every fibre is
an equivalence over the base: it has an inverse up to homotopies over the base, and edges in the
fibres of a left fibration are invertible.

## Main result

* `InfinityCat.isEquivalenceOver_of_isWeakEquivalence_fibres`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial
open SSet (ι₀ ι₁ leftFibrations overFibreMap)

noncomputable section

namespace InfinityCat

/-- A map of left fibrations that is a weak equivalence on each fibre is an equivalence over the
base. -/
theorem isEquivalenceOver_of_isWeakEquivalence_fibres {B : SSet.{u}} [SSet.Quasicategory B]
    {X Y : Over B} (hX : leftFibrations X.hom) (hY : leftFibrations Y.hom) (f : X ⟶ Y)
    (h : ∀ b : B _⦋0⦌, HigherCat.IsWeakEquivalence (overFibreMap f b)) :
    IsEquivalenceOver X.hom Y.hom f.left := by
  obtain ⟨g, hg, ⟨Φ, hΦ₀, hΦ₁, hΦ⟩, Ψ, hΨ₀, hΨ₁, hΨ⟩ :=
    SSet.leftFibrations.exists_inverse_over hX hY f.left (Over.w f) h
  exact ⟨Over.w f, g, hg,
    CatTransfer.areNaturallyEquivalentOver_symm (leftFibrations.isCoCartesianFibration hX)
      (SSet.areNaturallyEquivalentOver_of_overHomotopy hX Φ hΦ₀ hΦ₁ hΦ),
    CatTransfer.areNaturallyEquivalentOver_symm (leftFibrations.isCoCartesianFibration hY)
      (SSet.areNaturallyEquivalentOver_of_overHomotopy hY Ψ hΨ₀ hΨ₁ hΨ)⟩

end InfinityCat
