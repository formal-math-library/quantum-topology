import Canon.Lemmas.Links2.Proofs.RealCohomology.First
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.ClopenPart
import Canon.Published2.ClopenHomology

/-!
# The part of a class over a clopen subset

Over an open and closed subset `U` of a space `X` the proofs cut a first homology class and a first
real cohomology class of `X` down to their parts over `U`, by keeping the singular simplices of a
cycle that lie in `U` (`Canon.homologyPart`, `Canon.clopenPart`).  The official notions are the
projections onto the summand of `U` in the splitting of homology and of cohomology over `U` and its
complement (`Published2.ClopenHomology.homologyPart`, `Published2.ClopenHomology.cohomologyPart`).
They agree for every clopen subset of every space.

## Main results

* `homologyEquiv_homologyPart`: the parts of a first homology class.
* `singularEquiv_cohomologyPart`: the parts of a first real cohomology class.
-/

open AlgebraicTopology CategoryTheory SingularHomology

noncomputable section

namespace Published2.Links.ClopenPart

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {U : Set X}

variable (X) in
/-- The first integral homology group of the proofs is the official one; only the universe of the
coefficients differs. -/
def homologyEquiv : Canon.singularHomology 1 X ≃ₗ[ℤ] (singularHomologyB ℤ 1).obj (TopCat.of X) :=
  singularHomologyLinearEquivOfCoefficients (A := ModuleCat.of ℤ ℤ)
    (B := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv.symm 1 X

/-- The identification of homology groups commutes with the maps induced by continuous maps. -/
theorem homologyEquiv_map (f : C(X, Y)) (h : Canon.singularHomology 1 X) :
    homologyEquiv Y (Canon.singularHomologyMap 1 f h) =
      ((singularHomologyB ℤ 1).map (TopCat.ofHom f)).hom (homologyEquiv X h) :=
  ConcreteCategory.congr_hom (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).map
    (ULift.moduleEquiv.{0, 0, 0} (R := ℤ) (M := ℤ)).symm.toModuleIso.hom).naturality
      (TopCat.ofHom f)) h

/-- The part of the image of a class is the image of the part over the preimage. -/
theorem homologyPart_map (hU : IsClopen U) (f : C(Y, X)) (h : Canon.singularHomology 1 Y) :
    Canon.homologyPart hU (Canon.singularHomologyMap 1 f h) =
      Canon.singularHomologyMap 1 f (Canon.homologyPart (hU.preimage f.continuous) h) := by
  obtain ⟨z, rfl⟩ := Canon.cycleClass_surjective h
  have hcyc : ∀ z : Canon.singularCycles Y 0, Canon.pushChain f 1 z.1 ∈ Canon.singularCycles X 0 :=
    fun z => by
      show Canon.singularBoundary X 0 _ = 0
      rw [← Canon.pushChain_singularBoundary, show Canon.singularBoundary Y 0 z.1 = 0 from z.2,
        map_zero]
  rw [Canon.singularHomologyMap_cycleClass f z (hcyc z), Canon.homologyPart_cycleClass,
    Canon.homologyPart_cycleClass, Canon.singularHomologyMap_cycleClass f _ (hcyc _)]
  exact congrArg (Canon.cycleClass X 0) (Subtype.ext (Canon.pushChain_chainPart f U z.1).symm)

/-- Every class is its own part over the whole space. -/
theorem homologyPart_eq_self (hU : IsClopen U) (h : ∀ x, x ∈ U) (c : Canon.singularHomology 1 X) :
    Canon.homologyPart hU c = c := by
  obtain ⟨z, rfl⟩ := Canon.cycleClass_surjective c
  rw [Canon.homologyPart_cycleClass]
  refine congrArg (Canon.cycleClass X 0) (Subtype.ext (DFunLike.congr_fun
    (Canon.singularChains_addHom_ext (f := Canon.chainPart U 1) (g := AddMonoidHom.id _)
      fun σ => ?_) z.1))
  rw [Canon.chainPart, Canon.evalChain_toChain, if_pos (h _), AddMonoidHom.id_apply]

/-- Every class has part zero over the empty set. -/
theorem homologyPart_eq_zero (hU : IsClopen U) (h : ∀ x, x ∉ U) (c : Canon.singularHomology 1 X) :
    Canon.homologyPart hU c = 0 := by
  obtain ⟨z, rfl⟩ := Canon.cycleClass_surjective c
  rw [Canon.homologyPart_cycleClass, ← map_zero (Canon.cycleClass X 0)]
  refine congrArg (Canon.cycleClass X 0) (Subtype.ext (DFunLike.congr_fun
    (Canon.singularChains_addHom_ext (f := Canon.chainPart U 1) (g := 0) fun σ => ?_) z.1))
  rw [Canon.chainPart, Canon.evalChain_toChain, if_neg (h _), AddMonoidHom.zero_apply]

/-- **Parts of homology classes.**  For every clopen subset `U` of `X` the part over `U` that the
proofs assign to a first homology class of `X` is its official projection onto the summand of
`U`. -/
theorem homologyEquiv_homologyPart (hU : IsClopen U) (h : Canon.singularHomology 1 X) :
    homologyEquiv X (Canon.homologyPart hU h) =
      ClopenHomology.homologyPart ℤ hU 1 (homologyEquiv X h) := by
  obtain ⟨⟨a, b⟩, hab⟩ := (ClopenHomology.prodEquiv ℤ hU 1).surjective (homologyEquiv X h)
  obtain ⟨a, rfl⟩ := (homologyEquiv U).surjective a
  obtain ⟨b, rfl⟩ := (homologyEquiv ↥Uᶜ).surjective b
  have e : h = Canon.singularHomologyMap 1 (Canon.subtypeInclusion U) a +
      Canon.singularHomologyMap 1 (Canon.subtypeInclusion Uᶜ) b := by
    refine (homologyEquiv X).injective (hab.symm.trans ?_)
    rw [map_add, homologyEquiv_map, homologyEquiv_map]
    rfl
  rw [← hab]
  trans ((singularHomologyB ℤ 1).map (subspaceι U)).hom (homologyEquiv U a)
  · rw [e, map_add, homologyPart_map, homologyPart_map, homologyPart_eq_self _ fun x => x.2,
      homologyPart_eq_zero _ fun x => x.2, map_zero, add_zero, homologyEquiv_map]
    rfl
  · exact congrArg (fun p => ((singularHomologyB ℤ 1).map (subspaceι U)).hom p.1)
      ((ClopenHomology.prodEquiv ℤ hU 1).symm_apply_apply
        (homologyEquiv U a, homologyEquiv ↥Uᶜ b)).symm

/-- The class of the proofs and its part over `U` have the same restriction to `U`. -/
theorem map_clopenPart_self (hU : IsClopen U) (u : Canon.RealFirstCohomology X) :
    Canon.RealFirstCohomology.map (Canon.subtypeInclusion U) (Canon.clopenPart hU u) =
      Canon.RealFirstCohomology.map (Canon.subtypeInclusion U) u := by
  rw [Canon.map_clopenPart]
  exact AddMonoidHom.ext fun c => congrArg (Canon.RealFirstCohomology.map _ u)
    (homologyPart_eq_self _ (fun x => x.2) c)

/-- **Parts of cohomology classes.**  For every clopen subset `U` of `X` the part over `U` that the
proofs assign to a first real cohomology class of `X` is its official projection onto the summand
of `U`. -/
theorem singularEquiv_cohomologyPart (hU : IsClopen U) (c : singularCohomologyB ℝ X ℝ 1) :
    RealCohomology.singularEquiv X (ClopenHomology.cohomologyPart ℝ ℝ hU 1 c) =
      Canon.clopenPart hU (RealCohomology.singularEquiv X c) := by
  rw [← LinearEquiv.eq_symm_apply]
  refine ((ClopenHomology.cohomologyEquivProd ℝ ℝ hU 1).symm_apply_eq).2 (Prod.ext ?_ ?_)
  · refine (RealCohomology.singularEquiv U).injective ?_
    refine (RealCohomology.singularEquiv_map _ _).trans (Eq.symm ?_)
    refine (RealCohomology.singularEquiv_map _ _).trans (Eq.symm ?_)
    rw [LinearEquiv.apply_symm_apply]
    exact (map_clopenPart_self hU _).symm
  · refine (RealCohomology.singularEquiv ↥Uᶜ).injective ?_
    refine (map_zero _).trans (Eq.symm ?_)
    refine (RealCohomology.singularEquiv_map _ _).trans ?_
    rw [LinearEquiv.apply_symm_apply]
    exact Canon.map_compl_clopenPart hU _

end Published2.Links.ClopenPart
