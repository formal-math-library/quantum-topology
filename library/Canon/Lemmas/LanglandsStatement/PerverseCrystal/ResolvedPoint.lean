import Canon.Lemmas.DerivedGeometry.AnimatedDG.ProductFlat
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ClassicalPointsPullback
import Canon.Lemmas.DerivedGeometry.IndProper.ReducedComponents
import Canon.Lemmas.DerivedGeometry.Postnikov.Comparison
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.OriginCoordinates.SmoothIndecomposables
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Varieties

/-!
# Points over reduced algebras as dg points of the de Rham prestack

A point of a prestack in groupoids over a reduced algebra is the point under a dg point of the
de Rham prestack, over a semifree resolution of the algebra.

## Main results

* `LanglandsStatement.exists_dgPoint_of_isReduced`: the dg point.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet

noncomputable section

namespace LanglandsStatement

open DerivedGeometry ClassicalPrestack Prestack CommDGAlgCat

variable {k : Type u} [Field k] [CharZero k] {Y : ClassicalPrestack k}

/-- When `H₀` of a semifree algebra is reduced it is the algebra of reduced components. -/
theorem exists_algEquiv_reducedComponents (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    [IsReduced R.1.zeroHomology] : Nonempty (R.1.zeroHomology ≃ₐ[k] reducedComponents R) := by
  refine ⟨AlgEquiv.ofBijective (Ideal.Quotient.liftₐ R.1.zeroBoundaries (toReducedComponents R)
    fun z ⟨y, hy, e⟩ => (toReducedComponents_eq_zero_iff R z).2 ⟨1, y, hy, by rwa [pow_one]⟩)
    ⟨(injective_iff_map_eq_zero _).2 fun t ht => ?_, fun t => ?_⟩⟩
  · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective t
    obtain ⟨N, b, hb, e⟩ := (toReducedComponents_eq_zero_iff R z).1 ht
    exact IsReduced.eq_zero _ ⟨N, (map_pow _ _ _).symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.2 ⟨b, hb, e⟩)⟩
  · obtain ⟨z, rfl⟩ := surjective_toReducedComponents R t
    exact ⟨R.1.toZeroHomology z, rfl⟩

/-- **A point over a reduced algebra lies under a dg point** over a semifree algebra with the
algebra of the point as its homology. -/
theorem exists_dgPoint_of_isReduced (a : Y.obj) [IsReduced (Y.p.obj a)] :
    ∃ (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (w : (dgPoints Y.deRham : SSet.{u + 1}) _⦋0⦌) (_ : a ≅ classicalPointAt w)
      (_ : Y.p.obj a ≃ₐ[k] R.1.zeroHomology),
      (dgPoints.algebra Y.deRham).app _ w = algebraVertex R ∧
        ∀ q ≠ 0, Subsingleton (R.1.homologyModule q) := by
  let A := Y.p.obj a
  let R := resolvedAlgebra (ofAlgebra k A)
  let p : R.1.zeroHomology ≃ₐ[k] A :=
    AlgEquiv.ofBijective (zeroHomologyProj (k := k) A) (bijective_zeroHomologyProj A)
  have : IsReduced R.1.zeroHomology := isReduced_of_injective p p.injective
  obtain ⟨e⟩ := exists_algEquiv_reducedComponents R
  let ε : A ≅ reducedComponents R := CommAlgCat.isoMk (p.symm.trans e)
  obtain ⟨b, m, hm⟩ := Y.exists_lift a ε.hom
  have hb : Y.p.obj b = reducedComponents R := IsHomLift.codomain_eq Y.p ε.hom m
  obtain ⟨w, hw, hwa⟩ := Types.exists_of_isPullback
    ((isPullback_classicalPoints Y).map ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌)))
    (show Y.points _⦋0⦌ from nerveEquiv.symm b) (algebraVertex R)
    (show Y.pointsProjection.app (op ⦋0⦌) (nerveEquiv.symm b : (nerve Y.obj) _⦋0⦌) =
      (ClosedSupport.dgReducedPiZero k).app (op ⦋0⦌) (algebraVertex R) from
      ComposableArrows.ext₀ hb)
  obtain rfl : classicalPointAt w = b := congrArg nerveEquiv hw
  have := Y.isStronglyCocartesian_of_isHomLift ε.hom m
  have := Functor.IsStronglyCocartesian.isIso_of_base_isIso Y.p ε.hom m
  refine ⟨R, w, asIso m, p.symm, hwa, fun q hq => ?_⟩
  have := subsingleton_homologyModule_ofAlgebra k A hq
  exact (isHomologyBijective_of_surjective _ (surjective_resolutionProj _ fun i hi x hx =>
    eq_zero_of_mem_degreeZeroDeg hi.ne hx) (resolutionProj_exists_primitive _)
    |>.bijective_homologyModuleMap q).1.subsingleton

end LanglandsStatement

end
