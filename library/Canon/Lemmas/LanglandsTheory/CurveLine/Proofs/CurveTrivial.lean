import Canon.Lemmas.AlgebraicGeometry.AffineChartSections
import Canon.Lemmas.ClassicalLanglands.CurveBridge.AffineSections
import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.ChartsToPoints
import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.FieldLines

/-!
# Idempotent crystals on a curve

On a smooth integral curve over an algebraically closed field a crystal that is connective at the
smooth charts, whose values at points with field algebras have no homology in positive degrees and
homology of dimension at most one in degree zero, not zero at rational points, and that is its own
square is the structure crystal.

## Main results

* `LanglandsTheory.CrystalPoint.isDedekindDomain_of_chart`.
* `LanglandsTheory.CrystalPoint.sheafClass_eq_one_of_idempotent_curve`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack

noncomputable section

namespace LanglandsTheory.CrystalPoint

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {X : Over (Spec (CommRingCat.of k))} [SmoothOfRelativeDimension 1 X.hom] [QuasiCompact X.hom]
  [IsIntegral X.left]

omit [CharZero k] in
/-- The algebra of a chart of a curve is a Dedekind domain. -/
theorem isDedekindDomain_of_chart {R : CommRingCat.{u}} (c : Spec R ⟶ X.left) [IsOpenImmersion c]
    [Nonempty (Spec R)] : IsDedekindDomain R := by
  have : Nonempty c.opensRange := ⟨⟨c (Classical.arbitrary _), Set.mem_range_self _⟩⟩
  have := ClassicalLanglands.CurveBridge.isDedekindDomain_of_isAffineOpen X.hom
    (isAffineOpen_opensRange c)
  let e : R ≃+* X.left.presheaf.obj (op c.opensRange) :=
    (chartSections c).commRingCatIsoToRingEquiv
  have : IsDomain R := e.toMulEquiv.isDomain _
  have : IsDedekindRing R :=
    { isNoetherianRing_of_ringEquiv _ e.symm, Ring.DimensionLEOne.of_ringEquiv e,
      IsIntegrallyClosed.of_equiv e.symm with }
  exact {}

variable {F : (Prestack.QCoh (schemePrestack X).deRham : SSet.{u + 1}) _⦋0⦌}

/-- **An idempotent crystal on a curve with lines as values at field points is the structure
crystal.** -/
theorem sheafClass_eq_one_of_idempotent_curve (hT : InfinityCat.IsEquivalence (toAnimated k))
    [IsSeparated X.hom] (h : sheafClass F * sheafClass F = sheafClass F)
    (hconn : ∀ c : ReductionPoint X, Algebra.Smooth k c.1.obj → IsOpenImmersion c.2.left →
      IsConnectiveAt F ((ofReductionPoint X).obj c))
    (hfield : ∀ w : CrystalPoint (schemePrestack X), IsField w.alg →
      (∀ a, ∀ n : ℤ, 0 < n →
        ((valueTuple (schemePrestack X).deRham F (dgPoint w)).obj a).toDGModule.HomologyVanishes
          n) ∧
      ∀ x y : ((modules F).obj w).module, y ≠ 0 → ∃ c : w.alg, x = c • y)
    (hrational : ∀ w : CrystalPoint (schemePrestack X), Function.Bijective (algebraMap k w.alg) →
      Nontrivial ((modules F).obj w).module) :
    sheafClass F = 1 := by
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  refine sheafClass_eq_one_of_idempotent_charts hT h fun x => ?_
  obtain ⟨c, hs, ho, hx⟩ := exists_smooth_chart x
  refine ⟨c, hs.formallySmooth, ho, hx, ?_⟩
  let z := (ofReductionPoint X).obj c
  have hred : IsReduced c.1.obj := Algebra.Smooth.isReduced_of_field k
  have hne : Nonempty (Spec (CommRingCat.of (c.1.obj ⧸ nilradical c.1.obj))) :=
    ⟨hx.choose⟩
  let j : Spec (CommRingCat.of (c.1.obj ⧸ nilradical c.1.obj)) ⟶ X.left := c.2.left
  have : IsOpenImmersion j := ho
  have := isDedekindDomain_of_chart j
  let e : (c.1.obj ⧸ nilradical c.1.obj) ≃+* c.1.obj :=
    (Ideal.quotEquivOfEq (nilradical_eq_zero c.1.obj)).trans (RingEquiv.quotientBot _)
  have : IsDomain z.alg := e.symm.toMulEquiv.isDomain _
  have : IsDedekindRing z.alg :=
    { isNoetherianRing_of_ringEquiv _ e, Ring.DimensionLEOne.of_ringEquiv e.symm,
      IsIntegrallyClosed.of_equiv e with }
  have : IsDedekindDomain z.alg := {}
  have : Algebra.Smooth k z.alg := hs
  refine isLineAt_of_fieldValues (hconn c hs ho) (fun w _ hw => hfield w hw) fun w _ hw hft => ?_
  let := hw.toField
  have : Module.Finite k w.alg := finite_of_finite_type_of_isJacobsonRing k w.alg
  exact hrational w (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := w.alg))

end LanglandsTheory.CrystalPoint

end
