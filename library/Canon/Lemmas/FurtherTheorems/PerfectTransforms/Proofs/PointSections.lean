import Canon.Lemmas.InfinityCat.Proofs.UniversalAlongTransports
import Canon.Lemmas.InfinityCat.StableSections.SectionsOverValues
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.EquivalentSheaves
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.PointSheaves
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.UnitSections

/-!
# Linear functors are given by their values at an initial point

If the points of `T` have an initial one, sheaves on `T` are the modules there.  So linear functors
to sheaves on `T`, as sections over the points of `T`, are given by their values at any simplicial
algebra that presents the initial point.

## Main results

* `FurtherTheorems.PerfectTransforms.isFullyFaithful_sheafSections_value`
* `FurtherTheorems.PerfectTransforms.isEquivalence_unitSections_value`
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat InfinityCat.MarkedPair DerivedGeometry DerivedGeometry.Prestack IntegralKernel

noncomputable section

namespace FurtherTheorems.PerfectTransforms

/-- The value of sections at a vertex is their restriction to it. -/
theorem exists_restriction_comp_eq_value {X K T : SSet.{u}} [Quasicategory K] {p : X ⟶ K}
    (hp : InnerFibration p) (τ : T ⟶ K) (y : T _⦋0⦌) :
    ∃ i : sectionsOver p ((SSet.const y : Δ[0] ⟶ T) ≫ τ) ⟶
        (InfinityCat.fibre p (τ.app _ y) : SSet.{u}),
      InfinityCat.IsEquivalence i ∧
        restriction p (SSet.const y) rfl ≫ i = sectionsOverValue p τ y := by
  have h (r : (Δ[0] : SSet.{u}) ⟶ T) (z : T _⦋0⦌) (hr : r.app _ (stdSimplex.obj₀Equiv.symm 0) = z) :
      ∃ i : sectionsOver p (r ≫ τ) ⟶ (InfinityCat.fibre p (τ.app _ z) : SSet.{u}),
        InfinityCat.IsEquivalence i ∧ restriction p r rfl ≫ i = sectionsOverValue p τ z := by
    subst hr
    have := isIso_sectionsOverValue hp (r ≫ τ)
    have := quasicategory_sectionsOver hp (r ≫ τ)
    have := quasicategory_fibre p ((r ≫ τ).app _ (stdSimplex.obj₀Equiv.symm 0))
    have hi := isEquivalence_of_isIso (sectionsOverValue p (r ≫ τ) (stdSimplex.obj₀Equiv.symm 0))
    exact ⟨sectionsOverValue p (r ≫ τ) _, hi,
      (cancel_mono (InfinityCat.fibre p _).ι).1 ((Category.assoc _ _ _).trans
        (restriction_comp_sectionsOverValue_ι r _))⟩
  exact h _ _ (const_app_zero _ _)

variable {k : Type u} [CommRing k] {T X V : Prestack k} (t : T ⟶ X)
  {y : (simplicialPointsOf T : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y.1.1)

include hy

/-- **Linear functors to sheaves on `T` are faithfully given by their values at an initial
point.** -/
theorem isFullyFaithful_sheafSections_value (f : X ⟶ V) {g : T ⟶ V} (hg : t ≫ f = g) :
    InfinityCat.IsFullyFaithful (sheafSections f t hg ≫
      sectionsOverValue (sheafFunctorsProj f) (simplicialPointsMap t) y) := by
  have := quasicategory_familyBase k
  have := DerivedGeometry.FurtherTheory.quasicategory_simplicialPointsOf X
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have hX := FurtherTheory.SimplicialModules.isDeltaMonoidal_qc X
  have hV := FurtherTheory.SimplicialModules.isDeltaMonoidal_qc V
  have hp := isCoCartesianFibration_sheafFunctorsProj f
  obtain ⟨i, hi, hiσ⟩ := exists_restriction_comp_eq_value hp.1 (simplicialPointsMap t) y
  rw [← hiσ]
  exact isFullyFaithful_linearSections_comp.{u} (isRestrictedAction_qc hg) hq hV
    (isMonoidalFunctor_qcMonoidalPullback hq g)
    ((isMonoidalFunctor_qcMonoidalPullback hq f).isCoCartesianFibration_module
      hV.isCoCartesianFibration hX.isCoCartesianFibration)
    (isEquivalence_restriction_of_isStronglyInitial_point hy rfl
      (whiskerLeft_restrictSheaves_sheafValues _ _ _) (restrictSheaves_proj _ _ _)) rfl hi

/-- **Functors to sheaves on `T` that are linear over sheaves on `X` are given by their values
at an initial point.** -/
theorem isEquivalence_unitSections_value :
    InfinityCat.IsEquivalence (unitSections t ≫
      sectionsOverValue (unitFunctorsProj X) (simplicialPointsMap t) y) := by
  have := quasicategory_familyBase k
  have := DerivedGeometry.FurtherTheory.quasicategory_simplicialPointsOf X
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have hX := FurtherTheory.SimplicialModules.isDeltaMonoidal_qc X
  have hp := isCoCartesianFibration_unitFunctorsProj X
  have h₁ := isMonoidalFunctor_qcMonoidalPullback hq (𝟙 X)
  obtain ⟨i, hi, hiσ⟩ := exists_restriction_comp_eq_value hp.1 (simplicialPointsMap t) y
  rw [← hiσ, ← Category.assoc]
  refine InfinityCat.IsEquivalence.comp ?_ hi
  exact isEquivalence_comp_restriction (isRestrictedAction_qc (Category.comp_id t)) hq hX
    (P := fun F => ∃ h : IsLinearFunctor _ _ _ F, SSet.PreservesSmallColimits.{u} h.underlying)
    (isMonoidalFunctor_qcMonoidalPullback hq t)
    (h₁.isCoCartesianFibration_module hX.isCoCartesianFibration hX.isCoCartesianFibration)
    (isEquivalence_restriction_of_isStronglyInitial_point hy rfl
      (whiskerLeft_restrictSheaves_sheafValues _ _ _) (restrictSheaves_proj _ _ _))
    (fun e he => ((h₁.isCoCartesianEdge_module_iff hX.isCoCartesianFibration
      hX.isCoCartesianFibration e).1 he).1)
    (fun F hF => ⟨hF, preservesSmallColimits_of_unit t hF⟩) (unitSections_family t)

end FurtherTheorems.PerfectTransforms

end
