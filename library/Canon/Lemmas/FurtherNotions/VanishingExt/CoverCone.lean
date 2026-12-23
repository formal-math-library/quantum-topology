/-
The cone of the constants in the nearby cycles, on the whole space, and the vanishing cycles.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.VanishingRegular
import Canon.Lemmas.FurtherNotions.VanishingExt.LocalVanishing

/-!
# The cone before the restriction to the zeros

The vanishing cycles of a function `f` with constant coefficients are the restriction, to a closed
set `C` of zeros of `f`, of the cone of the constants in the direct image from the cover by
logarithms.  If the cone has no stalks at the other zeros, then vanishing of morphisms for its
closed cut to the zeros gives vanishing of morphisms for the vanishing cycles.

## Main definitions

* `FurtherNotions.VanishingExt.coverImage k f`, `FurtherNotions.VanishingExt.coverCone k f`: the direct
  image and the cone, on the whole space.
* `FurtherNotions.VanishingExt.zeroSet hf`: the zeros of a continuous function, as a closed set.
* `FurtherNotions.VanishingExt.zeroCone k hf`: the closed cut of the cone to the zeros.

## Main results

* `FurtherNotions.VanishingExt.hasNoHomBelow_vanishingCycleFunctor`: the vanishing on a closed set.
* `FurtherNotions.VanishingExt.isZero_stalk_coverCone`: the stalks at regular zeros.
-/

universe w w' u

open CategoryTheory Limits TopologicalSpace Topology TopCat.Sheaf.Microlocal
open FurtherTheory.LagrangianFloer FarTopology.CochainSheaf FurtherNotions.PerverseDescent

noncomputable section

namespace FurtherNotions.VanishingExt

section Cone

variable (k : Type) [CommRing k] {U : TopCat.{0}} (f : U → ℂ)

variable (U) in
/-- The constant sheaf as a complex. -/
abbrev unitComplex : SheafComplex k U :=
  (CochainComplex.singleFunctor _ 0).obj (unitSheaf k U)

/-- The derived direct image of the constants from the cover by logarithms. -/
abbrev coverImage : SheafComplex k U :=
  (coverDirectImage k f).obj (unitComplex k U)

/-- The cone of the constants in it. -/
abbrev coverCone : SheafComplex k U :=
  CochainComplex.mappingCone ((toCoverDirectImage k f).app (unitComplex k U))

variable {f} in
/-- The zeros of a continuous function. -/
def zeroSet (hf : Continuous f) : Closeds U :=
  ⟨f ⁻¹' {0}, isClosed_singleton.preimage hf⟩

end Cone

section Cut

variable {R : Type u} [Ring R] {X : TopCat.{u}}
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} R)]

/-- Vanishing of morphisms passes from a closed cut to the restriction to a smaller closed subset,
if the stalks outside the smaller one vanish. -/
theorem hasNoHomBelow_derivedPullback {C D : Closeds X} (hCD : C ≤ D) {K : SheafDerived R X}
    (hK : ∀ x ∈ D, x ∉ C → IsZero ((derivedStalk R x).obj K)) {W : Opens X} {a : ℤ}
    (h : HasNoHomBelow a ((derivedCut R W).obj ((derivedClosedCut R D).obj K))
      ((derivedClosedCut R D).obj K)) :
    HasNoHomBelow a ((derivedCut R ((Opens.map (closedIncl C)).obj W)).obj
      ((derivedPullback R (closedIncl C)).obj K)) ((derivedPullback R (closedIncl C)).obj K) := by
  have hC : HasStalksIn (C : Set X) ((derivedClosedCut R D).obj K) := fun x hx => by
    by_cases hD : x ∈ D
    · have := isIso_stalk_derivedClosedCutMap D hD K
      exact (hK x hD hx).of_iso
        (asIso ((derivedStalk R x).map ((derivedClosedCutMap R D).app K))).symm
    · exact hasStalksIn_derivedClosedCut D K x hD
  have := isIso_derivedClosedCutMap C hC
  have : IsIso ((derivedPullback R (closedIncl C)).map ((derivedClosedCutMap R D).app K)) :=
    (isIso_derivedPullback_map_iff _).2 fun x => isIso_stalk_derivedClosedCutMap D (hCD x.2) K
  let e := asIso ((derivedClosedCutMap R C).app ((derivedClosedCut R D).obj K))
  let e' := (asIso ((derivedPullback R (closedIncl C)).map ((derivedClosedCutMap R D).app K))).symm
  have h' : HasNoHomBelow a _ ((derivedPullback R (closedIncl C)).obj _) := fun m hm =>
    eq_zero_of_derivedClosedCut C
      (((h.of_iso_target e).of_iso_source ((derivedCut R W).mapIso e)) m hm)
  exact (h'.of_iso_target e').of_iso_source ((derivedCut R _).mapIso e')

end Cut

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

variable (k : Type) [CommRing k] {U P : TopCat.{0}} (f : U → ℂ) (i : P ⟶ U)

/-- The vanishing cycles with constant coefficients are the inverse image of the cone. -/
def pullbackConeIso : (derivedPullback k i).obj (DerivedCategory.Q.obj (coverCone k f)) ≅
    DerivedCategory.Q.obj ((vanishingCycleFunctor k f i).obj (unitComplex k U)) :=
  (TopCat.Sheaf.pullback (ModuleCat.{0} k) i).mapDerivedCategoryFactors.app _ ≪≫
    DerivedCategory.Q.mapIso (CochainComplex.mappingCone.mapHomologicalComplexIso _ _)

variable {f} in
/-- The closed cut of the cone to the zeros of `f`. -/
abbrev zeroCone (hf : Continuous f) : SheafDerived k U :=
  (derivedClosedCut k (zeroSet hf)).obj (DerivedCategory.Q.obj (coverCone k f))

variable {k f} in
/-- **Vanishing on a closed set of zeros**: if the cone has no stalks at the other zeros, then
vanishing of morphisms passes from its closed cut to the vanishing cycles. -/
theorem hasNoHomBelow_vanishingCycleFunctor {hf : Continuous f} {C : Closeds U}
    (hC : C ≤ zeroSet hf) (hs : ∀ x, f x = 0 → x ∉ C →
      IsZero ((derivedStalk k x).obj (DerivedCategory.Q.obj (coverCone k f)))) {W : Opens U} {a : ℤ}
    (h : HasNoHomBelow a ((derivedCut k W).obj (zeroCone k hf)) (zeroCone k hf)) :
    HasNoHomBelow a ((derivedCut k ((Opens.map (closedIncl C)).obj W)).obj
        (DerivedCategory.Q.obj ((vanishingCycleFunctor k f (closedIncl C)).obj (unitComplex k U))))
      (DerivedCategory.Q.obj
        ((vanishingCycleFunctor k f (closedIncl C)).obj (unitComplex k U))) :=
  ((hasNoHomBelow_derivedPullback hC hs h).of_iso_target (pullbackConeIso k f _)).of_iso_source
    ((derivedCut k _).mapIso (pullbackConeIso k f _))

variable {f} in
/-- The cone has no stalks where the logarithms form contractible spaces. -/
theorem isZero_stalk_coverCone [MetrizableSpace U] (hf : Continuous f) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hU : ∀ x : U, ∃ e : OpenPartialHomeomorph U E, x ∈ e.source) {x : U}
    (H : ∀ W : Opens U, x ∈ W → ∃ W' ≤ W, x ∈ W' ∧
      ContractibleSpace ((Opens.map (expProjection f)).obj W')) :
    IsZero ((derivedStalk k x).obj (DerivedCategory.Q.obj (coverCone k f))) := by
  have : MetrizableSpace (expCover f) := IsEmbedding.subtypeVal.metrizableSpace (Y := U × ℂ)
  have h : IsZero (DerivedCategory.Q.obj (constantsCone k (expProjection f) x)) :=
    (DerivedCategory.isZero_Q_obj_iff_exactAt _).2 fun n =>
      (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
        (isZero_homology_constantsCone_of_contractible paracompactSpace_opens H n)
  exact h.of_iso (((derivedPullbackStalkIso (𝟙 U) x).app _).symm ≪≫
    (derivedStalk k x).mapIso (pullbackConeIso k f (𝟙 U)) ≪≫
    (moduleStalk k x).mapDerivedCategoryFactors.app _ ≪≫
    stalkCyclesIso k (𝟙 U) x f paracompactSpace_opens
      (exists_contractible_opens_le (exists_chart_expCover hf hU)))

end FurtherNotions.VanishingExt

end
