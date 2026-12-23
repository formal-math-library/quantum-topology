import Canon.Lemmas.ComplementaryLemmas.ExcisiveFunctors.Components
import Canon.Lemmas.ComplementaryLemmas.ExcisiveFunctors.FinitePushouts
import Canon.Lemmas.InfinityCat.PointedObjectsZero
import Canon.Lemmas.InfinityCat.Stable.ExcisiveSpectra.RightExact

/-!
# Reduced excisive functors from pointed finite spaces

Pointed finite spaces are a full subcategory of pointed spaces.  They have a zero object and
pushouts, so the reduced excisive functors from them to a stable `∞`-category are those that
preserve finite colimits.

See more: Lurie, *Higher algebra*, Notation 1.4.2.5 and Proposition 1.4.2.13.

## Main definitions

* `InfinityCat.pointedFiniteInclusion`: pointed finite spaces as pointed spaces.

## Main results

* `InfinityCat.isZeroVertex_pointedPoint`: the point is a zero object.
* `InfinityCat.excSpectrumObjects_eq_rightExactFunctors`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

/-- Pointed finite spaces are pointed spaces. -/
theorem pointedFiniteSpaces_le_pointedSpaces : pointedFiniteSpaces.{u} ≤ pointedSpaces.{u} :=
  fun _ _ hσ f => (hσ f).1

/-- The inclusion of pointed finite spaces in pointed spaces. -/
abbrev pointedFiniteInclusion :
    (pointedFiniteSpaces.{u} : SSet.{u + 1}) ⟶ (pointedSpaces.{u} : SSet.{u + 1}) :=
  Subcomplex.homOfLE pointedFiniteSpaces_le_pointedSpaces

theorem isFullInclusion_pointedFiniteInclusion :
    SSet.IsFullInclusion pointedFiniteInclusion.{u} :=
  ⟨inferInstance, fun f hf => by
    obtain ⟨g, hg⟩ := (SSet.isFullInclusion_fullSubcomplex _).exists_lift
      (S := (pointedFiniteSpaces.{u} : SSet.{u + 1})) (f ≫ Subcomplex.ι _) fun t => by
        obtain ⟨s, hs⟩ := hf t
        exact ⟨s, congrArg Subtype.val hs⟩
    exact ⟨g, by rw [← cancel_mono (Subcomplex.ι _), ← hg]; rfl⟩⟩

/-- Pointed finite spaces form a quasicategory. -/
theorem quasicategory_pointedFiniteSpaces :
    Quasicategory (pointedFiniteSpaces.{u} : SSet.{u + 1}) :=
  have : Quasicategory (spaces.{u} : SSet.{u + 1}) := quasicategory_of_iso SpacesNerve.iso
  fullSubcomplex_isQuasicategory _

/-- The point is a zero object of pointed spaces. -/
theorem isZeroVertex_pointedFiniteInclusion_pointedPoint :
    IsZeroVertex (pointedSpaces.{u} : SSet.{u + 1})
      (pointedFiniteInclusion.app _ ComplementaryLemmas.pointedPoint) :=
  have : Quasicategory (spaces.{u} : SSet.{u + 1}) := quasicategory_of_iso SpacesNerve.iso
  isZeroVertex_constPointedObject (C := (spaces.{u} : SSet.{u + 1}))
    SpacesNerve.isHomTerminal_point

/-- The point is a **zero object** of pointed finite spaces. -/
theorem isZeroVertex_pointedPoint :
    IsZeroVertex (pointedFiniteSpaces.{u} : SSet.{u + 1}) ComplementaryLemmas.pointedPoint :=
  isFullInclusion_pointedFiniteInclusion.isZeroVertex_of_app
    isZeroVertex_pointedFiniteInclusion_pointedPoint

/-- **Reduced excisive functors from pointed finite spaces** to a stable `∞`-category are the right
exact ones. -/
theorem excSpectrumObjects_eq_rightExactFunctors {D : SSet.{u + 1}} (hD : IsStableCategory D) :
    excSpectrumObjects D = rightExactFunctors (pointedFiniteSpaces.{u} : SSet.{u + 1}) D := by
  have := quasicategory_pointedFiniteSpaces.{u}
  exact excZero_eq_rightExactFunctors ⟨_, isZeroVertex_pointedPoint.1⟩
    (hasColimitsOfShape_of_iso_shape squareSpanIsoHorn
      ComplementaryLemmas.hasColimitsOfShape_pointedFiniteSpaces) hD

end InfinityCat
