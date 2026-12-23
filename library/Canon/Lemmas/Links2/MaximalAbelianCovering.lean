/-
The holonomy of a maximal abelian covering is the Hurewicz map.
-/
import Canon.Lemmas.Covering.MaximalAbelianUnique
import Canon.Lemmas.Links2.Homology.HurewiczBijective

/-!
# The fundamental group of a maximal abelian covering

The covering transformation of a maximal abelian covering `p : E → X` that moves a point `x` to
the end of the lift of a loop is the class of this loop in `H₁(X)`.  So the loops at `p x` that
lift to loops at `x` are those with class zero, and their classes in the fundamental group form the
commutator subgroup.

## Main results

* `IsMaximalAbelianCovering.unop_fundamentalGroupToMulOpposite`: the holonomy is the Hurewicz map.
* `IsMaximalAbelianCovering.range_map_eq_commutator`: the image of the fundamental group of `E` in
  that of `X` is the commutator subgroup.
-/

universe u

open CategoryTheory AlgebraicTopology

namespace IsMaximalAbelianCovering

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X]
  [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E]
  {p : C(E, X)}

/-- The covering transformation that moves `x` to the end of the lift of a loop is the homology
class of the loop. -/
theorem unop_fundamentalGroupToMulOpposite (hp : IsMaximalAbelianCovering p) (x : E)
    (γ : FundamentalGroup X (p x)) :
    (hp.1.toMultiplicative.fundamentalGroupToMulOpposite (⟨x, rfl⟩ : p ⁻¹' {p x}) γ).unop =
      Published2.Homology.hurewiczMap (p x) γ := by
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath γ)
  have hg := hp.1.toMultiplicative.unop_fundamentalGroupToMulOpposite_smul
    (e := (⟨x, rfl⟩ : p ⁻¹' {p x}))
    (γ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
  have h0 : (γ : C(unitInterval, X)) 0 = p x := γ.source
  have hΓ := hp.1.isCoveringMap.monodromy_mk_eq_of_lift γ (⟨x, rfl⟩ : p ⁻¹' {p x})
    (hp.1.isCoveringMap.liftPath γ x h0).continuous
    (fun t => congrFun (hp.1.isCoveringMap.liftPath_lifts γ x h0) t)
    (hp.1.isCoveringMap.liftPath_zero γ x h0)
  let φ : C(stdSimplex ℝ (Fin 2), unitInterval) :=
    ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩
  have hφ0 : φ (stdSimplex.vertex 0) = 0 := rfl
  have hφ1 : φ (stdSimplex.vertex 1) = 1 := rfl
  obtain ⟨z, hz, hzh⟩ := hp.2.2 ((hp.1.isCoveringMap.liftPath γ x h0).comp φ)
    (Multiplicative.toAdd (MulOpposite.unop
      (hp.1.toMultiplicative.fundamentalGroupToMulOpposite (⟨x, rfl⟩ : p ⁻¹' {p x})
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))))
    (by
      rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, hφ0, hφ1,
        hp.1.isCoveringMap.liftPath_zero γ x h0, ← hΓ, ← hg]
      rfl)
  have hcomp : p.comp ((hp.1.isCoveringMap.liftPath γ x h0).comp φ) =
      (γ : C(unitInterval, X)).comp φ :=
    ContinuousMap.ext fun s => congrFun (hp.1.isCoveringMap.liftPath_lifts γ x h0) (φ s)
  rw [hcomp] at hz
  have hcyc : IsCycle ℤ (singularChainComplexB ℤ X) 1
      (singularChainComplexB.ofSimplex ℤ 1 ((γ : C(unitInterval, X)).comp φ)) := by
    rw [singularChainComplexB.ofSimplex_int, ← hz]
    exact congrArg (fun f => f.hom z)
      ((singularChainComplexB ℤ X).iCycles_d 1 ((ComplexShape.down ℕ).next 1))
  refine Multiplicative.toAdd.injective (hzh.symm.trans ?_)
  refine Eq.trans ?_ (cycleClass_of_isCycle ℤ 1 _ hcyc).symm
  exact congrArg _ (Torsion.iCycles_injective (singularChainComplexB ℤ X) 1
    (hz.trans (iCycles_moduleCatCyclesIso_inv ℤ 1 _ hcyc).symm))

/-- The fundamental group of the total space of a maximal abelian covering has the commutator
subgroup of the fundamental group of the base as its image. -/
theorem range_map_eq_commutator (hp : IsMaximalAbelianCovering p) (x : E) :
    (FundamentalGroup.map p x).range = commutator (FundamentalGroup X (p x)) := by
  have := hp.2.1
  have : PathConnectedSpace X := hp.1.surjective.pathConnectedSpace p.continuous
  have hmap : FundamentalGroup.map p x = FundamentalGroup.mapOfEq p (rfl : p x = p x) :=
    MonoidHom.ext fun γ => by
      rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
      rfl
  rw [hmap]
  refine (hp.1.toMultiplicative.ker_monodromyPerm (⟨x, rfl⟩ : p ⁻¹' {p x})).symm.trans ?_
  rw [← hp.1.toMultiplicative.ker_fundamentalGroupToMulOpposite (⟨x, rfl⟩ : p ⁻¹' {p x})]
  ext γ
  rw [MonoidHom.mem_ker, ← MulOpposite.unop_inj, unop_fundamentalGroupToMulOpposite hp x γ,
    MulOpposite.unop_one, ← Abelianization.ker_of, MonoidHom.mem_ker,
    ← (Published2.Homology.bijective_lift_hurewiczMap (p x)).1.eq_iff, map_one,
    Abelianization.lift_apply_of]

end IsMaximalAbelianCovering
