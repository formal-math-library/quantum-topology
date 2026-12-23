import Canon.AlgebraicTopology.StableHomotopy.ReflectionComparison.TheorySpaces
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.Supplements.TheorySpaces.EquivariantInvariance

/-!
# Invariance of the spaces of positive theories and of the pullback of positivity

The spectrum `A_pos` is isomorphic to `A`, so the positive theories are the maps of spectra. Their
spaces and the homotopy pullback of a span are Kan complexes. The projection of the pullback to the
positive theories is a weak equivalence when the leg of the span to the bulk is one.

## Main definitions

* `Supplements.positiveLines.iso A`: the isomorphism of `A_pos` with `A`.
* `FurtherNotions.TheorySpaces.hermitianFamily P A`: the identification (6.43) of the Hermitian theories
  with families over `Bℤ/2`.

## Main statements

* `FurtherNotions.TheorySpaces.isWeakEquivalence_hermitianFamily`
* `FurtherNotions.TheorySpaces.isWeakEquivalence_toMap`: positive theories are maps of spectra.
* `FurtherNotions.TheorySpaces.isWeakEquivalence_positivityPullback_snd`
-/

open CategoryTheory MonoidalCategory Opposite HigherCat CobordismProgram Supplements

noncomputable section

namespace Supplements

/-- The spectrum `A_pos` is isomorphic to `A`: a constant map is determined by its value. -/
def positiveLines.iso (A : SequentialSpectrum.{0}) : positiveLines A ≅ A where
  hom := positiveLines.value A
  inv :=
    { app := fun n => ⟨Set.rangeFactorization _,
        (SequentialSpectrum.Hom.app (pullbackToHermitian A) n).continuous.rangeFactorization⟩
      app_base := fun _ => rfl
      app_structMap := fun _ _ _ => rfl }
  hom_inv_id := SequentialSpectrum.hom_ext fun _ ⟨_, _, h⟩ => by
    subst h
    rfl
  inv_hom_id := rfl

end Supplements

namespace FurtherNotions.TheorySpaces

/-- **Restriction along a weak equivalence of sources is a weak equivalence.** -/
theorem isWeakEquivalence_restriction {P P' : SequentialSpectrum.{0}} (f : P' ⟶ P)
    (hf : SequentialSpectrum.weakEquivalences f) (A : SequentialSpectrum.{0}) :
    IsWeakEquivalence (restriction f A) :=
  isWeakEquivalence_map_op f hf A

/-- The weak equivalences of spans over `F`. -/
abbrev spanWeakEquivalences (F : SequentialSpectrum.{0} ⥤ GSpectrum.{0} ℤˣ) :
    MorphismProperty (PositivitySpan F) :=
  PositivitySpan.weakEquivalences F (GSpectrum.borelWeakEquivalences ℤˣ)
    SequentialSpectrum.weakEquivalences

/-- The evaluation `A^γ ∧ S^{σ-1} → Ω (A ∧ S¹)` is a weak equivalence. -/
theorem borelWeakEquivalences_familyEval (A : SequentialSpectrum.{0}) :
    GSpectrum.borelWeakEquivalences ℤˣ (familyEval A) :=
  (SequentialSpectrum.weakEquivalences_loopMap_iff _).2
    (SequentialSpectrum.weakEquivalences_loopCounit _)

/-- The Hermitian theories as families over `Bℤ/2`, by the identification (6.43). -/
def hermitianFamily (P A : SequentialSpectrum.{0}) :
    equivariantMaps ((GSpectrum.trivial ℤˣ).obj P) (barStarTwist A) ⟶
      equivariantMaps ((GSpectrum.trivial ℤˣ).obj P) (familyTarget A) :=
  equivariantMaps.map (𝟙 _) (familyEval A)

/-- **Hermitian theories are families over `Bℤ/2`**, up to homotopy. -/
theorem isWeakEquivalence_hermitianFamily (P A : SequentialSpectrum.{0}) :
    IsWeakEquivalence (hermitianFamily P A) :=
  isWeakEquivalence_equivariantMaps_map _ _ (MorphismProperty.id_mem _ _)
    (borelWeakEquivalences_familyEval A)

/-- The spaces of positive theories are Kan complexes. -/
instance kanComplex_positiveMaps (P A : SequentialSpectrum.{0}) :
    SSet.KanComplex (positiveMaps P A) :=
  inferInstanceAs (SSet.KanComplex (spectrumMaps P (positiveLines A)))

/-- Positive theories are maps of spectra. -/
instance isIso_toMap (P A : SequentialSpectrum.{0}) : IsIso (positiveMaps.toMap P A) :=
  ((spectrumMapsFunctor.obj (op P)).mapIso (positiveLines.iso A)).isIso_hom

/-- **Positive theories are maps of spectra**, up to homotopy. -/
theorem isWeakEquivalence_toMap (P A : SequentialSpectrum.{0}) :
    IsWeakEquivalence (positiveMaps.toMap P A) :=
  isWeakEquivalence_of_isIso _

/-- The homotopy pullback of a span is a Kan complex. -/
instance kanComplex_positivityPullback (D : PositivitySpan (GSpectrum.trivial ℤˣ))
    (A : SequentialSpectrum.{0}) : SSet.KanComplex (positivityPullback D A) :=
  kanComplex_hoPullback _ _

/-- **The projection to the positive part is a weak equivalence** when the leg of the span to the
bulk is one. -/
theorem isWeakEquivalence_positivityPullback_snd (D : PositivitySpan (GSpectrum.trivial ℤˣ))
    (hD : GSpectrum.borelWeakEquivalences ℤˣ D.incl) (A : SequentialSpectrum.{0}) :
    IsWeakEquivalence (hoPullback.snd (equivariantMaps.map D.incl (familyEval A))
      (positiveMaps.toFamily D.positive A ≫ equivariantMaps.map D.proj (𝟙 _))) :=
  isWeakEquivalence_hoPullback_snd_of_isWeakEquivalence
    (isWeakEquivalence_equivariantMaps_map _ _ hD (borelWeakEquivalences_familyEval A)) _

end FurtherNotions.TheorySpaces
