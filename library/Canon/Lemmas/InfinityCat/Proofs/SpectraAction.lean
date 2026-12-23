import Canon.AlgebraicTopology.Quasicategory.Stable.Spectrum.SuspensionOfSpaces
import Canon.Bridge.Proofs.InfinityCat.SpectraUniversal.SpectraPresentable
import Canon.Bridge.Proofs.InfinityCat.SpectraUniversal.UniversalProperty
import Canon.Lemmas.InfinityCat.PresentableMappingObjects
import Canon.Lemmas.InfinityCat.UnitorLaws
import Canon.Lemmas.InfinityCat.UnitorTensorProduct

/-!
# The action of spectra on presentable stable infinity-categories

Functors from spectra to a presentable stable infinity-category `C` that preserve small colimits are
determined by their value at a sphere spectrum, which may be any object of `C`.  So spectra act on
`C`, in exactly one way, the action is associative, and mapping spectra exist.  The sphere spectrum
is the unit of spectra on both sides.

See more: Gaitsgory–Rozenblyum, Chapter 1, Section 6.2.

## Main results

* `InfinityCat.isEquivalence_evalAt_sphere`: the universal property, at any sphere spectrum.
* `InfinityCat.exists_isUnitor`: spectra act on `C`.
* `InfinityCat.IsUnitor.areNaturallyEquivalent`: they act in one way.
* `InfinityCat.IsUnitor.areNaturallyEquivalent_assoc`: the action is associative.
* `InfinityCat.IsUnitor.areNaturallyEquivalent_linear`: functors that preserve small colimits
  commute with the actions.
* `InfinityCat.IsUnitor.isStableTensorProduct`: the action exhibits `C` as the tensor product of
  spectra and `C`.
* `InfinityCat.IsUnitor.exists_isMappingObject`: the mapping spectra of `C` exist.
* `InfinityCat.IsUnitor.areNaturallyEquivalent_right`: the smash product with the sphere on the
  right is the identity.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityFoundations (spectra omegaInfinity quasicategory_spectra)

namespace InfinityCat

variable {S S' : spectra.{w} _⦋0⦌} {C D : SSet.{w + 1}}

/-- **The universal property of spectra** at any sphere spectrum `S`: evaluation at `S` identifies
the functors from spectra to a presentable stable `C` that preserve small colimits with `C`. -/
theorem isEquivalence_evalAt_sphere (hS : IsSphereSpectrum S) [C.Quasicategory]
    (hC : IsPresentable.{w} C) (hCs : IsStableCategory C) :
    IsEquivalence ((cocontinuousFunctors.{w} spectra.{w} C).ι ≫ evalAt C S) := by
  have := quasicategory_spectra.{w}
  have := quasicategory_infinityCategoryOfSpaces.{w}
  obtain ⟨L, hL⟩ := InfinityFoundations.exists_isLeftAdjoint_omegaInfinity.{w}
  obtain ⟨e, he⟩ := isSphereSpectrum_app_point hL
  obtain ⟨e', he'⟩ := hS
  obtain ⟨g, hg⟩ := he.exists_isInvertibleEdge he'
  exact (InfinityFoundations.isEquivalence_evalAt_spectra hL C hC hCs).of_areNaturallyEquivalent
    ((InfinityFoundations.areNaturallyEquivalent_evalAt_of_edge g
      ((isInvertibleEdge_iff_edge g).1 hg)).comp_left _)

/-- **Spectra act on every presentable stable infinity-category.** -/
theorem exists_isUnitor (hS : IsSphereSpectrum S) [C.Quasicategory] (hC : IsPresentable.{w} C)
    (hCs : IsStableCategory C) : ∃ a η, IsUnitor.{w} (C := C) S a η :=
  have := quasicategory_spectra.{w}
  let ⟨a, η, ha, hη⟩ := exists_isUnitConstraint hC (isEquivalence_evalAt_sphere hS hC hCs)
  ⟨a, η, ha, hη, hS, ⟨inferInstance, hC⟩, hCs⟩

namespace IsUnitor

variable {a b : spectra.{w} ⊗ C ⟶ C} {η θ : C ⊗ Δ[1] ⟶ C}
  {m : spectra.{w} ⊗ spectra.{w} ⟶ spectra.{w}} {μ : spectra.{w} ⊗ Δ[1] ⟶ spectra.{w}}

/-- Evaluation at the sphere spectrum of an action is an equivalence. -/
theorem isEquivalence_evalAt (ha : IsUnitor.{w} S a η) :
    IsEquivalence ((cocontinuousFunctors.{w} spectra.{w} C).ι ≫ evalAt C S) :=
  let ⟨_, hC⟩ := ha.2.2.2.1
  isEquivalence_evalAt_sphere ha.2.2.1 hC ha.2.2.2.2

/-- **The action is canonical**: any two are naturally equivalent, also for different sphere
spectra. -/
theorem areNaturallyEquivalent (ha : IsUnitor.{w} S a η) (hb : IsUnitor.{w} S' b θ) :
    AreNaturallyEquivalent a b :=
  ha.areNaturallyEquivalent_of_evalAt ha.isEquivalence_evalAt hb

/-- **Associativity.**  Acting by the smash product `m (s, t)` is acting by `t` and then by `s`. -/
theorem areNaturallyEquivalent_assoc (ha : IsUnitor.{w} S a η) (hm : IsUnitor.{w} S m μ) :
    AreNaturallyEquivalent ((m ▷ C) ≫ a) ((α_ _ _ _).hom ≫ (spectra.{w} ◁ a) ≫ a) :=
  areNaturallyEquivalent_assoc_of_evalAt ha.isEquivalence_evalAt hm ha

/-- **Linearity.**  Functors that preserve small colimits commute with the actions. -/
theorem areNaturallyEquivalent_linear {F : C ⟶ D} (hF : SSet.PreservesSmallColimits.{w} F)
    {d : spectra.{w} ⊗ D ⟶ D} {δ : D ⊗ Δ[1] ⟶ D} (ha : IsUnitor.{w} S a η)
    (hd : IsUnitor.{w} S d δ) : AreNaturallyEquivalent (a ≫ F) ((spectra.{w} ◁ F) ≫ d) :=
  areNaturallyEquivalent_linear_of_evalAt hF hd.isEquivalence_evalAt ha hd

/-- **The unitor** `Sp ⊗ C ≃ C`: the action exhibits `C` as the tensor product of spectra and
`C`. -/
theorem isStableTensorProduct (ha : IsUnitor.{w} S a η) : IsStableTensorProduct.{w} a := by
  obtain ⟨_, hC⟩ := ha.2.2.2.1
  exact isStableTensorProduct_of_unit ha.1 ha.areNaturallyEquivalent_sphere hC ha.2.2.2.2
    fun E _ hE hEs => isEquivalence_evalAt_sphere ha.2.2.1 hE hEs

/-- **The mapping spectra exist**: for all objects `x` and `y` of `C` some spectrum `M` with an
evaluation `a (M, x) ⟶ y` is the mapping object. -/
theorem exists_isMappingObject (ha : IsUnitor.{w} S a η) (x y : C _⦋0⦌) :
    ∃ (M : spectra.{w} _⦋0⦌) (ev : Edge (a.app (op ⦋0⦌) (M, x)) y), IsMappingObject a x ev := by
  obtain ⟨_, hC⟩ := ha.2.2.2.1
  obtain ⟨_, hSp⟩ := InfinityFoundations.exists_isPresentable_spectra.{w}
  exact hSp.exists_isMappingObject hC ha.1 x y

/-- **The sphere spectrum is the unit of spectra on the right as well**: the functor sending `x` to
the smash product `m (x, S)` is the identity. -/
theorem areNaturallyEquivalent_right (hm : IsUnitor.{w} S m μ) :
    AreNaturallyEquivalent (lift (𝟙 spectra.{w}) (SSet.const S) ≫ m) (𝟙 spectra.{w}) :=
  areNaturallyEquivalent_right_of_evalAt hm.isEquivalence_evalAt hm

end IsUnitor

end InfinityCat
