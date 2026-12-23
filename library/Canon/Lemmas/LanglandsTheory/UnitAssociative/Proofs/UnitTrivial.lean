import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.UnitConnective

/-!
# The pullback along the unit section is the structure crystal

A perverse half-twisted sheaf on the local Hecke space of one point that vanishes off the unit
locus and is the delta crystal at the unit over rational points pulls back along the unit section
to the structure crystal as soon as the pullback is its own square and has at most lines in degree
zero as values at field points: it is connective at the charts of the curve, so a line there, so
trivial.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.

## Main results

* `LanglandsTheory.sheafClass_unitCrystal_eq_one`: the pullback is trivial.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  ClassicalLanglands LanglandsStatement AlgebraicGeometry

namespace LanglandsTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) (M : (localHeckeSheaves k H X) _⦋0⦌)
  (hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0)))
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ}

/-- **An idempotent pullback along the unit section is the structure crystal**, for a perverse
half-twisted sheaf that vanishes off the unit locus and is the delta crystal at rational points,
when the pullback has at most lines as values at field points. -/
theorem sheafClass_unitCrystal_eq_one (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hperv : IsShiftedPerverse M hM) (htw : IsHalfTwisted M)
    (hoff : ∀ y, ClassicalPrestack.classicalPointAt y ∈
        Kashiwara.avoiding _ (UnitLocus.unitLocus k H X 0) →
      ∀ (d : ℤ) a, ((valueTuple _ (grassmannianRestriction M hM) y).obj a
        ).toDGModule.HomologyVanishes d)
    (hdelta : ∀ x, IsDeltaAtUnit P M hM x)
    (hfield : ∀ w : CrystalPoint (CrystalPoint.schemePrestack X), IsField w.alg →
      (∀ a, ∀ n : ℤ, 0 < n → ((valueTuple (pointsStack X (ULift.{u} (Fin 1))).deRham
        (unitCrystal hH M hM) (CrystalPoint.dgPoint ((CrystalPoint.mapPoints
          (CrystalPoint.constantTuple X (ULift.{u} (Fin 1)))).obj w))).obj
            a).toDGModule.HomologyVanishes n) ∧
      ∀ x y : ((CrystalPoint.modules ((underlyingPullback (ClassicalPrestack.deRhamMap
        (CrystalPoint.constantTuple X (ULift.{u} (Fin 1))))).app (op ⦋0⦌)
          (unitCrystal hH M hM))).obj w).module, y ≠ 0 → ∃ c : w.alg, x = c • y)
    (hsq : sheafClass (unitCrystal hH M hM) * sheafClass (unitCrystal hH M hM) =
      sheafClass (unitCrystal hH M hM)) :
    sheafClass (unitCrystal hH M hM) = 1 := by
  have := IsSmoothProjectiveCurve.connectedSpace (f := X.hom)
  have := ClassicalLanglands.CurveBridge.isIntegral_of_connected X.hom
  exact CrystalPoint.sheafClass_eq_one_of_idempotent_tuples hT hsq
    (fun c hs ho => isConnectiveAt_unitCrystal hH M hM hT hperv htw hoff hs ho)
    hfield
    (nontrivial_modules_unitSection hH M hM hdelta)

end LanglandsTheory

end
