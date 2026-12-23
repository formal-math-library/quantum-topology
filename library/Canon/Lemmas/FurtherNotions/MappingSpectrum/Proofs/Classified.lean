import Canon.Bridge.Proofs.InfinityCat.Presheaves.ClassifiedFamilies
import Canon.Lemmas.FurtherNotions.MappingSpectrum.RelativeInnerHom

/-!
# Relative inner Homs in terms of mapping spaces

Let `h` be a mapping space functor of `U`.  A functor `m : Cᵒᵖ × D ⟶ U` is the relative inner Hom
of `a : U × C ⟶ D` exactly when the maps from `a (u, c)` to `d` are classified by the functor
sending `((u, c), d)` to `h (u, m (c, d))`.

See more: Gaitsgory–Rozenblyum, Chapter 1, Section 3.6.1.

## Main results

* `FurtherNotions.isRelativeInnerHom_iff_isClassifiedBySpaces`
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits SSet

noncomputable section

namespace FurtherNotions

open InfinityFoundations InfinityCat

variable {U C D : SSet.{w + 1}} {h : U.op ⊗ U ⟶ kanComplexNerve.{w}} {a : U ⊗ C ⟶ D}
  {m : C.op ⊗ D ⟶ U}

/-- The maps out of the values of a functor to a quasicategory form a left fibration. -/
theorem leftFibrations_mapsFromRepresentables_proj [Quasicategory D] (a : C ⟶ D) :
    leftFibrations (mapsFromRepresentables.proj a) :=
  MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) (IsPullback.of_hasPullback _ _)
    (TwistedArrow.leftFibrations_twistedDiagonal D)

/-- **`m` is the relative inner Hom of `a` exactly when the spaces of maps from `u` to `m (c, d)`
classify the maps from `a (u, c)` to `d`.** -/
theorem isRelativeInnerHom_iff_isClassifiedBySpaces [Quasicategory D]
    (hh : IsClassifiedBySpaces (twistedDiagonal U) h) :
    IsRelativeInnerHom a m ↔
      IsClassifiedBySpaces (mapsFromRepresentables.proj a) (relativeHomEnds m ≫ h) := by
  have ha := leftFibrations_mapsFromRepresentables_proj a
  have hF := leftFibrations_classifiedFibration_proj (relativeHomEnds m ≫ h)
  obtain ⟨hp, χ, hχ⟩ := hh.comp (IsPullback.of_hasPullback (twistedDiagonal U) (relativeHomEnds m))
  refine ⟨fun ⟨e, he⟩ => ⟨ha, e ≫ χ, he.trans_of_leftFibrations ha hF hχ⟩, fun ⟨_, e, he⟩ => ?_⟩
  obtain ⟨χ', hχ'⟩ := hχ.exists_symm hp hF
  exact ⟨e ≫ χ', he.trans_of_leftFibrations ha hp hχ'⟩

end FurtherNotions
