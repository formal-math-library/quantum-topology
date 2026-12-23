import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpectraAdjoint
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SphereUnique
import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.MappingObjects
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows
import Canon.Lemmas.InfinityCat.Stable.ExactAdjoint
import Canon.Lemmas.InfinityCat.Stable.RightExactFunctors
import Canon.Lemmas.InfinityCat.Stable.SquareEquivalence
import Canon.Lemmas.InfinityCat.Stable.StablePushouts
import Canon.Lemmas.InfinityCat.UnderObjectsSlice
import Canon.Lemmas.FurtherNotions.MappingSpectrum.ClassifyingUnique
import Canon.Lemmas.FurtherNotions.MappingSpectrum.CorepresentedExact
import Canon.Lemmas.FurtherNotions.MappingSpectrum.DeterminedByLoops

/-!
# Mapping spectra are right adjoint to tensoring with spectra

Functors to spaces that are corepresented by isomorphic objects are naturally equivalent.  So an
exact functor to spectra is the functor of mapping spectra out of `x` as soon as `x` corepresents
its composite with `Ω^∞`.  This applies to the right adjoint of tensoring with `x`, when spectra act
with the sphere as unit.

See more: Gaitsgory–Rozenblyum, Chapter 1, Section 6.2.10.

## Main results

* `FurtherNotions.MappingSpectrum.isRightExact_of_isLeftAdjoint`: right adjoints are exact.
* `FurtherNotions.MappingSpectrum.areNaturallyEquivalent_of_isStronglyInitial`
* `FurtherNotions.MappingSpectrum.areNaturallyEquivalent_mapsFrom`
* `FurtherNotions.MappingSpectrum.areNaturallyEquivalent_of_isLeftAdjoint`
-/

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet Limits
open InfinityCat InfinityFoundations SatakeTheory.ClassifiedFibration

noncomputable section

namespace FurtherNotions.MappingSpectrum

section Exact

variable {X Y : SSet.{u}}

/-- Right exactness is invariant under natural equivalence. -/
theorem isRightExact_iff_of_areNaturallyEquivalent [Quasicategory X] [Quasicategory Y]
    {F G : X ⟶ Y} (h : AreNaturallyEquivalent F G) : SSet.IsRightExact F ↔ SSet.IsRightExact G := by
  rw [isRightExact_iff_isColimitCocone, isRightExact_iff_isColimitCocone]
  exact forall₅_congr fun _ _ _ _ hc =>
    IsColimitCocone.comp_iff_of_areNaturallyEquivalent h hc.1

/-- **A right adjoint between stable infinity-categories is exact.** -/
theorem isRightExact_of_isLeftAdjoint (hX : IsStableCategory X) (hY : IsStableCategory Y)
    {L : X ⟶ Y} {R : Y ⟶ X} (h : IsLeftAdjoint L R) : SSet.IsRightExact R := by
  have := hX.quasicategory
  have := hY.quasicategory
  let X' : SSet.QCat.{u} := ⟨X, inferInstance⟩
  let Y' : SSet.QCat.{u} := ⟨Y, inferInstance⟩
  obtain ⟨α⟩ := IsLeftAdjoint.nonempty_adjunction (F := (ObjectProperty.homMk L : X' ⟶ Y'))
    (G := ObjectProperty.homMk R) h
  exact α.isRightExact_of_pullback_iff_pushout hY.exists_zero.choose_spec hX.exists_zero.choose_spec
    (fun _ => isPullbackSquare_iff_isPushoutSquare_of_stable hX _)
    (fun _ => isPullbackSquare_iff_isPushoutSquare_of_stable hY _)
    (hasColimitsOfShape_of_hasFiniteColimits (hasFiniteColimits_of_stable hY) _)

end Exact

section Spaces

variable {B : SSet.{w + 1}} [Quasicategory B] {F G : B ⟶ kanComplexNerve.{w}}

/-- **Functors to spaces that are corepresented by isomorphic objects are naturally equivalent.** -/
theorem areNaturallyEquivalent_of_isStronglyInitial {v : (classifiedFibration F) _⦋0⦌}
    (hv : IsStronglyInitial v) {v' : (classifiedFibration G) _⦋0⦌} (hv' : IsStronglyInitial v')
    (h : VertexIso B ((classifiedFibration.proj F).app _ v)
      ((classifiedFibration.proj G).app _ v')) : AreNaturallyEquivalent F G := by
  have hF := leftFibrations_proj F
  have := hF.innerFibration
  have : Quasicategory (classifiedFibration F) :=
    quasicategory_of_innerFibration (classifiedFibration.proj F)
  obtain ⟨i⟩ := h
  obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso i
  obtain ⟨g, hg, hge⟩ := hF.exists_lift_edge v e.edge e.src_eq
  obtain ⟨I⟩ := hF.isInvertibleEdge_of_map (e := g) (by
    rw [hge]
    exact (isInvertibleEdge_iff_edge _).1 he)
  refine areNaturallyEquivalent_of_isClassifiedBySpaces
    ((isClassifiedBySpaces_slice_iff F _).2 ⟨_, ?_, (hg ▸ hv).of_invStruct I⟩)
    ((isClassifiedBySpaces_slice_iff G _).2 ⟨v', rfl, hv'⟩)
  exact (δ_naturality_apply _ 0 g).trans ((congrArg (B.δ 0) hge).trans e.tgt_eq)

/-- A universal arrow from the point to `F b` is an initial element of `F` over `b`. -/
theorem exists_isStronglyInitial_of_isUniversalArrow {b : B _⦋0⦌}
    {e : Edge kanComplexNerve.point.{w} (F.app _ b)} (he : IsUniversalArrow F e) :
    ∃ v, (classifiedFibration.proj F).app _ v = b ∧ IsStronglyInitial v := by
  have : Quasicategory kanComplexNerve.{w} := kanComplexNerve_isQuasicategory
  obtain ⟨Φ, hΦ, h⟩ := underObjects.exists_isIso_pullback_altSlice F kanComplexNerve.point.{w}
  let s := pullbackSymmetry (altSlice.forget (SSet.const kanComplexNerve.point.{w} :
    (Δ[0] : SSet.{w + 1}) ⟶ kanComplexNerve.{w})) F
  have hs : (Φ ≫ s.hom) ≫ classifiedFibration.proj F = underObjects.base F _ :=
    (Category.assoc _ _ _).trans
      ((congrArg (Φ ≫ ·) (pullbackSymmetry_hom_comp_fst _ _)).trans h)
  exact ⟨(Φ ≫ s.hom).app _ (underObjects.ofEdge e),
    (congrArg (fun φ => φ.app _ (underObjects.ofEdge e)) hs).trans (underObjects.base_ofEdge e),
    (isStronglyInitial_app_iff_of_isIso (Φ ≫ s.hom) _).2
      (underObjects.isStronglyInitial_of_isUniversalArrow he)⟩

end Spaces

section Spectra

variable {C : SSet.{w + 1}} {m : C.op ⊗ C ⟶ spectra.{w}} (hC : IsStableCategory C)
  (hm : ∀ x : C.op _⦋0⦌, SSet.IsRightExact (lift (SSet.const x) (𝟙 C) ≫ m))
  (hk : IsClassifiedBySpaces (SSet.twistedDiagonal C) (m ≫ omegaInfinity.{w}))

include hC hm hk

/-- **An exact functor to spectra whose composite with `Ω^∞` is corepresented by `x` is the functor
of mapping spectra out of `x`.** -/
theorem areNaturallyEquivalent_mapsFrom {R : C ⟶ spectra.{w}} (hR : SSet.IsRightExact R)
    {x z : C _⦋0⦌} {e : Edge kanComplexNerve.point.{w} ((R ≫ omegaInfinity.{w}).app _ z)}
    (he : IsUniversalArrow (R ≫ omegaInfinity.{w}) e) (hz : VertexIso C z x) :
    AreNaturallyEquivalent R (lift (SSet.const (opObjEquiv.symm x)) (𝟙 C) ≫ m) := by
  have := hC.quasicategory
  obtain ⟨v, hv, hv'⟩ := exists_isStronglyInitial_of_isUniversalArrow he
  obtain ⟨v₁, hv₁, hv₁'⟩ := exists_isStronglyInitial_mapsFrom hk (opObjEquiv.symm x)
  have h := areNaturallyEquivalent_of_isStronglyInitial hv' hv₁' (by
    rwa [hv, hv₁, Equiv.apply_symm_apply])
  have h' := areNaturallyEquivalent_of_comp (T := Δ[0]) hC (m := snd _ _ ≫ R)
    (m' := snd _ _ ≫ lift (SSet.const (opObjEquiv.symm x)) (𝟙 C) ≫ m)
    (fun t => by rwa [lift_snd_assoc, Category.id_comp])
    (fun t => by
      rw [lift_snd_assoc, Category.id_comp]
      exact hm _)
    (by simpa only [Category.assoc] using h.comp_left (snd Δ[0] C))
  simpa only [lift_snd_assoc, Category.id_comp] using
    h'.comp_left (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 C))

/-- **The right adjoint of tensoring with `x` is the functor of mapping spectra out of `x`.** -/
theorem areNaturallyEquivalent_of_isLeftAdjoint {S : spectra.{w} _⦋0⦌}
    {e : Edge kanComplexNerve.point.{w} (omegaInfinity.{w}.app _ S)}
    (he : IsUniversalArrow omegaInfinity.{w} e) {a : spectra.{w} ⊗ C ⟶ C} {η : C ⊗ Δ[1] ⟶ C}
    (ha : IsUnitConstraint S a η) {x : C _⦋0⦌} {R : C ⟶ spectra.{w}}
    (hR : IsLeftAdjoint (tensorWith a x) R) :
    AreNaturallyEquivalent R (lift (SSet.const (opObjEquiv.symm x)) (𝟙 C) ≫ m) := by
  have hSp := FoundationalLemmas.StableSpectra.isStableCategory.{w}
  have := hC.quasicategory
  have := hSp.quasicategory
  have : Quasicategory kanComplexNerve.{w} := kanComplexNerve_isQuasicategory
  obtain ⟨L, hL, -⟩ :=
    FoundationalLemmas.SigmaInfinity.exists_isLeftAdjoint_preservesSmallColimits.{w}
  let K : SSet.QCat.{w + 1} := ⟨kanComplexNerve.{w}, inferInstance⟩
  let P : SSet.QCat.{w + 1} := ⟨spectra.{w}, inferInstance⟩
  let D : SSet.QCat.{w + 1} := ⟨C, inferInstance⟩
  obtain ⟨α⟩ := IsLeftAdjoint.nonempty_adjunction (F := (ObjectProperty.homMk L : K ⟶ P))
    (G := ObjectProperty.homMk omegaInfinity.{w}) hL
  obtain ⟨β⟩ := IsLeftAdjoint.nonempty_adjunction
    (F := (ObjectProperty.homMk (tensorWith a x) : P ⟶ D)) (G := ObjectProperty.homMk R) hR
  obtain ⟨γ⟩ := InfinityCat.Adjunction.nonempty_comp α β
  obtain ⟨e₁, -, he₁⟩ := α.isUnitTransformation.2.2 kanComplexNerve.point.{w}
  obtain ⟨e₂, -, he₂⟩ := γ.isUnitTransformation.2.2 kanComplexNerve.point.{w}
  obtain ⟨i⟩ := FoundationalLemmas.SigmaInfinity.vertexIso_spectra_of_isUniversalArrow he₁ he
  obtain ⟨f, hf⟩ := ha.exists_edge_tensorWith x
  exact areNaturallyEquivalent_mapsFrom hC hm hk (isRightExact_of_isLeftAdjoint hSp hC hR)
    he₂ ⟨(hoFunctor.map (tensorWith a x)).toFunctor.mapIso i ≪≫
      @asIso _ _ _ _ _ ((isInvertibleEdge_iff_isIso_class f).1 hf)⟩

end Spectra

end FurtherNotions.MappingSpectrum
