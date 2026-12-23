import Canon.ClassicalLanglands.CoadjointComodule
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Curve
import Canon.Lemmas.ClassicalLanglands.SquareRoot.DualPairing
import Canon.Lemmas.LanglandsStatement.LocalSystems.DeRham.ChartHypercohomology
import Canon.Lemmas.LanglandsStatement.LocalSystems.DeRham.CurveDuality

/-!
# Pointwise duality for de Rham cohomology

For a local system on a curve over a field `K` and a perfect invariant form on `V'` and `V`, the
horizontal sections of the bundle of `V'` are the dual over `K` of the de Rham cohomology of
degree two of the bundle of `V`.

## Main results

* `ClassicalLanglands.LocalSystemPoint.nonempty_horizontalSections_equiv_dual`.
* `ClassicalLanglands.LocalSystemPoint.nonempty_horizontalSections_coadjoint_equiv_dual`: the
  case of the coadjoint bundle.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme.diagonalNeighbourhood TensorProduct
open AlgebraicGeometry.SchemeTorsor

namespace ClassicalLanglands.LocalSystemPoint

variable {k : Type u} [Field k]
  {X : Over (Spec (CommRingCat.of k))}

/-- The product of a separated curve with an affine scheme is separated. -/
theorem isSeparated_product [IsSeparated X.hom] (R : CommAlgCat.{u} k) :
    (X ⊗ (algSpec (CommRingCat.of k)).obj (op R)).left.IsSeparated := by
  let S := (algSpec (CommRingCat.of k)).obj (op R)
  have : IsAffine S.left := inferInstanceAs (IsAffine (Spec (CommRingCat.of R)))
  have : IsSeparated (CartesianMonoidalCategory.snd X S).left :=
    inferInstanceAs (IsSeparated (pullback.snd X.hom S.hom))
  have : IsSeparated (terminal.from S.left) := inferInstance
  exact ⟨(terminal.hom_ext ((CartesianMonoidalCategory.snd X S).left ≫ terminal.from S.left)
    (terminal.from _)) ▸ inferInstanceAs
      (IsSeparated ((CartesianMonoidalCategory.snd X S).left ≫ terminal.from S.left))⟩

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [IsAlgClosed k] [CharZero k]
  [IsSmoothProjectiveCurve X.hom]
  (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
  {V V' : FDComod.{u, u} k H} (B : V' →ₗ[k] V →ₗ[k] k)

-- Unifying the sheaves on the product with the spectrum of `K` is slow.
set_option maxHeartbeats 400000 in
omit A [CharZero k] in
/-- Pointwise duality on the product with the spectrum of a field, given two charts of the curve
and their residue duality. -/
theorem nonempty_ker_equiv_dual_of_field {K : Type u} [Field K] [Algebra k K]
    {t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k)}
    (ht : t = Spec.map (CommRingCat.ofHom (algebraMap k K)))
    {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
      (X ⊗ Over.mk t)}
    (c : P.ConnectionAlongFst)
    (hB : ∀ v' v, SquareRoot.pairTensor B H (TensorProduct.comm k V' H (V'.coact v'))
      (TensorProduct.comm k V H (V.coact v)) = algebraMap k H (B v' v))
    (hperf : Function.Bijective B) (C : Picard.TwoChartCover X.hom)
    (R : DetCohomology.Lattice.ChartDuality
      (DetCohomology.Trace.mulUnit k (DetCohomology.Trace.coordUnit C.toTwoChartCurve))
      C.toTwoChartCurve.i₀.toLinearMap C.toTwoChartCurve.i₁.toLinearMap
      (DetCohomology.Trace.kaehlerMap C.toTwoChartCurve.i₀)
      (DetCohomology.Trace.kaehlerMap C.toTwoChartCurve.i₁))
    (hR : ∀ a w, R.B a w = R.B 1 (a • w))
    (hexact : ∀ a, R.B 1 (KaehlerDifferential.D k C.toTwoChartCurve.A a) = 0)
    (hplus : CochainComplex.IsStrictlyGE (HomologicalComplex.double
      (c.covariantDerivative (A := CommRingCat.of K) (𝟙 _) V)
      (show (ComplexShape.up ℤ).Rel 0 1 from rfl)) 0) :
    Nonempty (LinearMap.ker
        ((c.covariantDerivative (A := CommRingCat.of K) (𝟙 _) V').hom.app (op ⊤)).hom
        ≃ₗ[CommRingCat.of K]
      Module.Dual (CommRingCat.of K) ((hypercohomology (CommRingCat.of K) _ 2).obj
        ⟨HomologicalComplex.double (c.covariantDerivative (A := CommRingCat.of K) (𝟙 _) V)
          (show (ComplexShape.up ℤ).Rel 0 1 from rfl), 0, hplus⟩)) := by
  subst ht
  obtain ⟨θ, ρ, -, -, e, -⟩ :=
    ConnectionAlongFst.exists_horizontalEquivDual B hB hperf C R hR hexact c
  let S := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K)))
  obtain ⟨hU₀, hU₁, hcover, -, -⟩ := ConnectionAlongFst.preimage_twoChartCover
    (Y := Over.mk (CartesianMonoidalCategory.snd X S).left)
    (CartesianMonoidalCategory.fst X S).left (IsPullback.of_hasPullback _ _) C
  have : (X ⊗ S).left.IsSeparated := isSeparated_product (X := X) (CommAlgCat.of k K)
  exact ConnectionAlongFst.nonempty_ker_equiv_dual_of_charts c (A := CommRingCat.of K) (𝟙 _)
    hU₀ hU₁ hcover (ConnectionAlongFst.isQuasicoherent_formsModule B hB
      (ConnectionAlongFst.hasFormFrames S.hom P V)) hplus e

-- Unifying the sheaves on the product with the spectrum of `K` is slow.
set_option maxHeartbeats 400000 in
omit A in
/-- Pointwise duality, for a connection on the product with the spectrum of a field. -/
theorem nonempty_ker_equiv_dual_hypercohomology {K : Type u} [CommRing K] (hK : IsField K)
    [Algebra k K]
    {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
      (X ⊗ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))))}
    (c : P.ConnectionAlongFst)
    (hB : ∀ v' v, SquareRoot.pairTensor B H (TensorProduct.comm k V' H (V'.coact v'))
      (TensorProduct.comm k V H (V.coact v)) = algebraMap k H (B v' v))
    (hperf : Function.Bijective B)
    (hplus : CochainComplex.IsStrictlyGE (HomologicalComplex.double
      (c.covariantDerivative (A := CommRingCat.of K) (𝟙 _) V)
      (show (ComplexShape.up ℤ).Rel 0 1 from rfl)) 0) :
    Nonempty (LinearMap.ker
        ((c.covariantDerivative (A := CommRingCat.of K) (𝟙 _) V').hom.app (op ⊤)).hom
        ≃ₗ[CommRingCat.of K]
      Module.Dual (CommRingCat.of K) ((hypercohomology (CommRingCat.of K) _ 2).obj
        ⟨HomologicalComplex.double (c.covariantDerivative (A := CommRingCat.of K) (𝟙 _) V)
          (show (ComplexShape.up ℤ).Rel 0 1 from rfl), 0, hplus⟩)) := by
  obtain ⟨F, rfl⟩ : ∃ F : Field K, F.toCommRing = ‹CommRing K› := ⟨hK.toField, rfl⟩
  exact (AlgebraicGeometry.DetCohomology.nonempty_twoChartCover X.hom).elim fun C =>
    (DetCohomology.Trace.exists_functionDuality C.toTwoChartCurve).elim fun R hR =>
      nonempty_ker_equiv_dual_of_field B rfl c hB hperf C R hR.1 hR.2 hplus

/-- **Pointwise duality**: over a field the horizontal sections of the bundle of `V'` are the
dual of the de Rham cohomology of degree two of the bundle of `V`. -/
theorem nonempty_horizontalSections_equiv_dual (hA : IsField A.toBunPoint.algebra)
    (hB : ∀ v' v, SquareRoot.pairTensor B H (TensorProduct.comm k V' H (V'.coact v'))
      (TensorProduct.comm k V H (V.coact v)) = algebraMap k H (B v' v))
    (hperf : Function.Bijective B) :
    Nonempty (A.horizontalSections V' ≃ₗ[A.toBunPoint.algebra]
      Module.Dual A.toBunPoint.algebra (A.deRhamCohomology V 2)) :=
  nonempty_ker_equiv_dual_hypercohomology B hA A.connection hB hperf
    ((CochainComplex.isStrictlyGE_iff _ _).2 fun _ hi =>
      HomologicalComplex.isZero_double_X _ _ _ (by omega) (by omega))

/-- Over a field the horizontal sections of the coadjoint bundle are the dual of the de Rham
cohomology of degree two of the adjoint bundle. -/
theorem nonempty_horizontalSections_coadjoint_equiv_dual [Algebra.FiniteType k H]
    (hA : IsField A.toBunPoint.algebra) :
    Nonempty (A.horizontalSections (HopfAlgebra.coadjointComodule k H) ≃ₗ[A.toBunPoint.algebra]
      Module.Dual A.toBunPoint.algebra
        (A.deRhamCohomology (HopfAlgebra.adjointComodule k H) 2)) :=
  A.nonempty_horizontalSections_equiv_dual
    (HopfAlgebra.adjointComodule k H).dualEvalPairing hA
    (HopfAlgebra.adjointComodule k H).pairTensor_dual
    (HopfAlgebra.adjointComodule k H).bijective_dualEvalPairing

end ClassicalLanglands.LocalSystemPoint

end
