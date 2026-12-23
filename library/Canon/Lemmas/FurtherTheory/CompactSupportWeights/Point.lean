/-
The weight filtration on the cohomology with compact supports of a point.
-/
import Canon.Lemmas.FurtherTheory.CompactSupportWeights.Basic
import Canon.Lemmas.SingularCohomology.Zero

/-!
# The cohomology with compact supports of a point

For `X = Spec ℂ` the one-point compactification of `X(ℂ)` has two points, and the class that is
one on the point of `X` and zero at infinity comes from `H_c^0`, which has weight `0`.

## Main results

* `FurtherTheory.CompactSupportPoint.exists_ne_zero_mem_weight_zero`.
-/

open CategoryTheory AlgebraicTopology AlgebraicGeometry Set

namespace FurtherTheory.CompactSupportPoint

noncomputable section

/-- The structure map of the point. -/
abbrev structureMap : Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of ℂ) :=
  𝟙 _

/-- The point has one complex point. -/
instance : Unique (analyticPoints (Over.mk structureMap)) where
  default := ⟨𝟙 _, by simp⟩
  uniq p := Subtype.ext (by simpa using p.2)

/-- The nonzero class of `H_c^0` of a point has weight zero. -/
theorem exists_ne_zero_mem_weight_zero :
    ∃ c : compactSupportCohomology ℚ (analyticPoints (Over.mk structureMap)) ℚ 0,
      c ≠ 0 ∧ c ∈ compactSupportWeightFiltration structureMap 0 0 := by
  let M := analyticPoints (Over.mk structureMap)
  let K : TopologicalSpace.Compacts M := ⟨univ, (Set.subsingleton_univ).isCompact⟩
  have : DiscreteTopology M := Subsingleton.discreteTopology
  have : T2Space M := inferInstance
  have : Finite (OnePoint M) := inferInstanceAs (Finite (Option M))
  have hsub : ∀ x y : OnePoint M, Joined x y → x = y :=
    eq_of_joined_of_totallyDisconnectedSpace
  let E := singularCohomologyZeroEquivFun ℚ (OnePoint M) ℚ hsub
  let d := E.symm fun x => x.elim 0 fun _ => 1
  have hd : ∀ φ, Submodule.Quotient.mk φ = d → ∀ x,
      (φ : singularCochain (OnePoint M) ℚ 0) (SingularSimplex.vertexAt x) = x.elim 0 fun _ => 1 :=
    fun φ hφ x => by
      rw [← singularCohomologyZeroEquivFun_mk (R := ℚ) hsub, hφ]
      exact congrFun (E.apply_symm_apply _) x
  obtain ⟨φ, hφ⟩ := singularCohomologyB.exists_mk_eq d
  have hK : singularCohomologyB.map ℚ ℚ 0
      ((ContinuousMap.id (OnePoint M)).restrict (OnePoint.some '' (K : Set M))ᶜ) d = 0 := by
    have hS : ∀ x y : ↥(OnePoint.some '' (K : Set M))ᶜ, Joined x y → x = y :=
      eq_of_joined_of_totallyDisconnectedSpace
    refine (singularCohomologyZeroEquivFun ℚ _ ℚ hS).map_eq_zero_iff.1 (funext fun x => ?_)
    rw [← hφ, singularCohomologyB.map_mk, singularCohomologyZeroEquivFun_mk,
      coe_singularCocycleMap, singularCochainMap_apply]
    refine (congrArg _ ?_).trans ((hd φ hφ x.1).trans ?_)
    · rfl
    · rcases x with ⟨_ | q, hx⟩
      · rfl
      · exact absurd ⟨q, trivial, rfl⟩ hx
  obtain ⟨c, hc⟩ := exists_compactSupportToOnePoint_eq 0 K d hK
  refine ⟨c, fun h => ?_, by rw [compactSupportWeightFiltration_eq_top _ le_rfl]; trivial⟩
  have h1 : (0 : OnePoint M → ℚ) = fun x => x.elim 0 fun _ => 1 := by
    rw [← E.apply_symm_apply fun x => x.elim 0 fun _ => 1]
    change (0 : OnePoint M → ℚ) = E d
    rw [← hc, h, map_zero, map_zero]
  exact zero_ne_one (congrFun h1 ((default : M) : OnePoint M))

end

end FurtherTheory.CompactSupportPoint
