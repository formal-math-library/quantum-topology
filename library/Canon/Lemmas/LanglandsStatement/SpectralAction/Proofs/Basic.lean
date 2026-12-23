import Canon.InfinityCat.UnitTransformation
import Canon.LanglandsStatement.LanglandsFunctor
import Canon.Lemmas.InfinityCat.MarkedDescent.InvertibleSections
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.SheafClass
import Canon.Lemmas.LanglandsStatement.SpectralAction.Proofs.Labels
import Canon.Lemmas.FurtherNotions.RanRepresentations.Proofs.RanSections
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Transport

/-!
# The spectral action on an object

Representations `V` of the dual group over the Ran space have values `V_J` at all tuples of points
labelled by a non-empty finite set `J`.  On an object `y` of a family with Hecke functors they give
the values `V_J · y`, and `V ⋆ y` is the push-forward of these values from the Ran space: the
universal object with compatible maps from all `V_J · y` to its pullbacks.  For the structure sheaf
of the local systems this is the localisation functor `Loc`.  As it is a localisation, sheaves on
the local systems act on half-twisted crystals by `Loc V ⋆ A = V ⋆ A`.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.2 and 1.4.

## Main definitions

* `LanglandsStatement.IsHeckeOrbit`: the values `V_J · y`.
* `LanglandsStatement.IsRanAction`: the functor `V ↦ V ⋆ y`.
* `LanglandsStatement.IsSpectralAction`: the functor `E ↦ E ⋆ A` from sheaves on local systems.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat ClassicalLanglands LanglandsSpectral FurtherNotions SSet

noncomputable section

namespace LanglandsStatement

section

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {BG : Prestack k}
  {A C : SSet.{u + 1}} (q : A ⟶ nerve HeckeActionOperad.{u + 1})
  (colours : A ⟶ representationFamily X BG) (i : C ⟶ fibre q moduleVertex)

/-- **The objects of a family over the Ran space**: those of the modules with labels `J`, for all
non-empty finite sets `J`, compatible with restriction to diagonals. -/
abbrev overRan : SSet.{u + 1} :=
  MarkedPair.sectionsOver q (nerveMap LabelSet.toModule.{u})

/-- The map `h` sends `V` to the values `V_J · y` of Hecke functors: the colours `V_J` are put
beside `y` and act on it. -/
def IsHeckeOrbit (y : C _⦋0⦌) (h : (Prestack.QCoh (ranSpread X BG) : SSet.{u + 1}) ⟶ overRan q) :
    Prop :=
  ∃ b m : nerve LabelSet.{u} ⊗ (Prestack.QCoh (ranSpread X BG) : SSet.{u + 1}) ⟶ A,
    AreNaturallyEquivalentOver (representationFamily.proj X BG) (b ≫ colours)
        ((β_ _ _).hom ≫ ranReading X BG) ∧
      SatakeTheory.IsTransportOf q LabelSet.forget (fst _ _) b m ∧
      AreNaturallyEquivalentOver q m (SSet.const ((fibre q moduleVertex).ι.app _ (i.app _ y))) ∧
      SatakeTheory.IsTransportOf q LabelSet.act (fst _ _) b (_ ◁ h ≫ MarkedPair.familyOver q _)

/-- The map `r` sends an object without labels to its pullbacks to all sets of labels. -/
def IsPullbackToRan (r : C ⟶ overRan q) : Prop :=
  SatakeTheory.IsTransportOf q LabelSet.pullback (fst (nerve LabelSet.{u}) C)
    (snd _ _ ≫ i ≫ (fibre q moduleVertex).ι) (_ ◁ r ≫ MarkedPair.familyOver q _)

/-- **The action of representations over the Ran space on an object** `y`: the functor `T` sends `V`
to `V ⋆ y`, the universal object with compatible maps from all `V_J · y` to its pullbacks. -/
def IsRanAction (y : C _⦋0⦌) (T : (Prestack.QCoh (ranSpread X BG) : SSet.{u + 1}) ⟶ C) : Prop :=
  ∃ (h : (Prestack.QCoh (ranSpread X BG) : SSet.{u + 1}) ⟶ overRan q) (r : C ⟶ overRan q)
    (θ : (Prestack.QCoh (ranSpread X BG) : SSet.{u + 1}) ⊗ Δ[1] ⟶ overRan q),
    IsHeckeOrbit q colours i y h ∧ IsPullbackToRan q i r ∧ ι₀ ≫ θ = h ∧ ι₁ ≫ θ = T ≫ r ∧
      ∀ V, ∃ e : Edge (h.app _ V) (r.app _ (T.app _ V)),
        e.edge = SSet.yonedaEquiv (lift (SSet.const V) (𝟙 Δ[1]) ≫ θ) ∧ IsUniversalArrow r e

end

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {BG : Prestack k} {L : StackLine (bunStack X (hopfGroup k H))}
  (S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1}))

/-- **The spectral action on a half-twisted crystal** `A`: the functor `F` from sheaves on the local
systems preserves colimits and sends `V ⋆ 𝒪 = Loc V` to `V ⋆ A`.  As `Loc` is a localisation, this
is the functor linear over sheaves on the local systems that sends the structure sheaf to `A`.  It
is unique (`LanglandsStatement.IsSpectralAction.areNaturallyEquivalent`); for its value at the
structure sheaf, with the vacuum Poincaré object as `A`, see
`LanglandsStatement.IsSpectralAction.exists_isInvertibleEdge`. -/
def IsSpectralAction (A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌)
    (F : (Prestack.QCoh (localSystems X BG) : SSet.{u + 1}) ⟶ halfTwisted L) : Prop :=
  SSet.PreservesSmallColimits.{u} F ∧
    ∃ (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
      (i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (satakeFamily.proj hχ S) moduleVertex)
      (O : (Prestack.QCoh (localSystems X BG) : SSet.{u + 1}) _⦋0⦌)
      (Loc : (Prestack.QCoh (ranSpread X BG) : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG)),
      i ≫ (fibre _ _).ι ≫ pullback.fst _ S =
          globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι ∧
        Prestack.sheafClass O = 1 ∧
        IsRanAction (spectralFamily.proj X BG) (spectralFamily.keepColours X BG)
          (spectralFamily.fromSheaves X BG) O Loc ∧
        IsRanAction (satakeFamily.proj hχ S) (pullback.snd _ S) i A (Loc ≫ F)

end LanglandsStatement

end
