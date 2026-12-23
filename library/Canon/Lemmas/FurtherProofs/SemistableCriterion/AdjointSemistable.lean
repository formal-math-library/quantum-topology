/-
Semistable torsors through the rows of their adjoint bundles.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Atlas.Model
import Canon.Lemmas.ClassicalLanglands.Semistable.Adjoint
import Canon.Lemmas.FurtherNotions.SemistableBundles.CurveExtension
import Canon.Lemmas.FurtherProofs.SemistableCriterion.AdjointRows
import Canon.Lemmas.FurtherProofs.SemistableCriterion.AssociatedLattice
import Canon.Lemmas.FurtherProofs.SemistableCriterion.RowDegree
import Canon.Lemmas.FurtherProofs.SemistableCriterion.Subsheaves

/-!
# Semistable torsors and the lattices of their adjoint bundles

A torsor on a curve over an algebraically closed field `K` is semistable exactly if the lattices of
its adjoint bundle, which consist of rows over the function field, have no subbundle of positive
degree.

## Main results

* `ClassicalLanglands.BunG.exists_hasSemistableAdjoint_iff_forall_of_charts`: for two charts of a
  curve.
* `ClassicalLanglands.BunG.TwoChartTorsor.exists_hasSemistableAdjoint_iff_forall`: for a curve over
  a subfield.
* `ClassicalLanglands.BunG.TwoChartTorsor.exists_hasSemistableAdjoint_iff`: the same, if the
  determinant of the adjoint bundle is trivial.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits TopologicalSpace Module
open AlgebraicGeometry AlgebraicSet BeilinsonDrinfeldGrassmannian
open ClassicalLanglands.BunG.Chart ClassicalLanglands.CurveBridge
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)
open HopfAlgebra (AffineTorsor adjointComodule adjointCoeff)
open scoped TensorProduct

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]
  {V V' : Type*} [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]
  [FiniteDimensional K V] [AddCommGroup V'] [Module k V'] [Module K V'] [IsScalarTower k K V']
  {L : Place k K → Submodule k V} {L' : Place k K → Submodule k V'}

/-- Subspaces under an equivalence of bundles. -/
theorem chi_restrict_le_of_equiv (hL : IsLatticeFamily L) (Φ : V ≃ₗ[K] V')
    (hΦ : ∀ x v, Φ v ∈ L' x ↔ v ∈ L x) {c : ℤ}
    (h : ∀ W : Submodule K V, chi (restrict L W) ≤ finrank K W * c) (W : Submodule K V') :
    chi (restrict L' W) ≤ finrank K W * c := by
  rw [← (Φ.ofSubmodule' W).finrank_eq]
  exact (chi_congr (hL.restrict (W.comap Φ.toLinearMap)).isFiniteFamily
    ((Φ.ofSubmodule' W).restrictScalars k) fun x v ↦ hΦ x v).trans_le (h _)

end CurveField

namespace ClassicalLanglands.BunG

section Charts

variable {k K H : Type u} [Field k] [IsAlgClosed k] [Field K] [IsAlgClosed K] [Algebra k K]
  [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H] {C : TwoChartCurve k}
  {T : TwoChartTorsor H C K} {Y : Over (Spec (CommRingCat.of k))}
  [AlgebraicGeometry.IsIntegral Y.left] [AlgebraicGeometry.IsNoetherian Y.left]
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y}
  {j₀ : (Spec (.of (K ⊗[k] C.A₀))).asOver (Spec (.of k)) ⟶ Y}
  {j₁ : (Spec (.of (K ⊗[k] C.A₁))).asOver (Spec (.of k)) ⟶ Y}
  (hj : IsOpenPair j₀ j₁) (hpb : IsPullback (algHomEquivSpec ((C.res₀ K).restrictScalars k))
    (algHomEquivSpec ((C.res₁ K).restrictScalars k)) j₀ j₁)
  {q₀ : T.P₀.torsor.tot ⟶ P.tot} {q₁ : T.P₁.torsor.tot ⟶ P.tot}
  (h₀ : IsBaseChange T.P₀.torsor P j₀ q₀) (h₁ : IsBaseChange T.P₁.torsor P j₁ q₁)
  (hw : T.ι₀.specMap ≫ q₀ = T.ι₁.specMap ≫ q₁) [IsDedekindDomain (K ⊗[k] C.A₀)]
  [IsDedekindDomain (K ⊗[k] C.A₁)] [Nonempty (openLeft hj)] [Nonempty (openRight hj)]
  (s : Y ⟶ (Spec (.of K)).asOver (Spec (.of k))) [IsSmoothProjectiveCurve (k := K) s.left]
  (hs : j₀ ≫ s = algHomEquivSpec Algebra.TensorProduct.includeLeft)

include hj hpb h₀ h₁ hw hs in
/-- **Subbundles of the adjoint bundle through its lattices.** -/
theorem exists_hasSemistableAdjoint_iff_forall_of_charts [CharZero k]
    (hG : HopfAlgebra.IsReductive k H)
    (hM : HasFrames P.adjointBundle) {d : ℕ} (e : Basis (Fin d) k (adjointComodule k H)) :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra K F) (_ : Algebra k F) (_ : IsScalarTower k K F)
      (ψ : K ⊗[k] C.A →ₐ[K] F), TwoChartCurve.IsFunctionField ψ ∧
      (P.HasSemistableAdjoint (K := K) s.left ↔ ∀ W : Submodule F (T.Fibre ψ (adjointCoeff e)),
        CurveField.chi (CurveField.restrict (T.lattice ψ (adjointCoeff e)) W) ≤
          finrank F W * (1 - CurveField.genus K F : ℤ)) := by
  let _ := functionFieldAlgebra (k := K) s.left
  let _ := fibreModule (k := K) s.left P.adjointBundle
  have := fibreModule_isScalarTower (k := K) s.left P.adjointBundle
  let _ : Algebra k Y.left.functionField := .compHom _ (algebraMap k K)
  have : IsScalarTower k K Y.left.functionField := .of_algebraMap_eq fun _ ↦ rfl
  have hc : FDComod.IsComatrix (k := k) (adjointCoeff e) :=
    (FDComod.isComatrix_coeff (adjointComodule k H) e).transpose_antipode
  obtain ⟨ψ, Φ, hψ, hΦ⟩ : ∃ (ψ : K ⊗[k] C.A →ₐ[K] Y.left.functionField)
      (Φ : GenericFibre P.adjointBundle ≃ₗ[Y.left.functionField] T.Fibre ψ (adjointCoeff e)),
      TwoChartCurve.IsFunctionField ψ ∧ ∀ x v, Φ v ∈ T.lattice ψ (adjointCoeff e) x ↔
        v ∈ lattice (k := K) s.left P.adjointBundle x :=
    TwoChartTorsor.exists_fibreEquiv hj hpb h₀ h₁ hw e s hs hM
  have := hψ.isCurveField
  have := T.finiteDimensional_fibre ψ hc
  have := finiteDimensional_genericFibre hM
  exact ⟨Y.left.functionField, inferInstance, inferInstance, inferInstance, inferInstance, ψ, hψ,
    (and_iff_right hG).trans <| (forall_degree_nonpos_iff (k := K) s.left hM).trans
      ⟨CurveField.chi_restrict_le_of_equiv (isLatticeFamily_lattice (k := K) s.left hM) Φ hΦ,
        CurveField.chi_restrict_le_of_equiv (T.isLatticeFamily_lattice hψ hc) Φ.symm fun x v ↦
          (hΦ x _).symm.trans (by rw [LinearEquiv.apply_symm_apply])⟩⟩

end Charts

namespace TwoChartTorsor

variable {k H K : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} [Field K] [IsAlgClosed K] [Algebra k K]
  {T : TwoChartTorsor H C.toTwoChartCurve K} (M : Model T) {d : ℕ}

/-- **Semistability through the subbundles of the rows of the adjoint bundle.** -/
theorem exists_hasSemistableAdjoint_iff_forall (hG : HopfAlgebra.IsReductive k H)
    (e : Basis (Fin d) k (adjointComodule k H)) :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra K F) (_ : Algebra k F) (_ : IsScalarTower k K F)
      (ψ : K ⊗[k] C.toTwoChartCurve.A →ₐ[K] F), TwoChartCurve.IsFunctionField ψ ∧
      (M.E.HasSemistableAdjoint (snd X ((Spec (.of K)).asOver (Spec (.of k)))).left ↔
        ∀ W : Submodule F (T.Fibre ψ (adjointCoeff e)),
          CurveField.chi (CurveField.restrict (T.lattice ψ (adjointCoeff e)) W) ≤
            finrank F W * (1 - CurveField.genus K F : ℤ)) := by
  let Y := X ⊗ (Spec (.of K)).asOver (Spec (.of k))
  let f : Y.left ⟶ Spec (.of K) := (snd X ((Spec (.of K)).asOver (Spec (.of k)))).left
  have : AlgebraicGeometry.IsIntegral Y.left := (C.model K).isIntegral
  have : IsSmoothProjectiveCurve f := C.isSmoothProjectiveCurve_snd K
  have : AlgebraicGeometry.IsNoetherian Y.left :=
    have := SmoothOfRelativeDimension.smooth (n := 1) f
    have := LocallyOfFiniteType.isLocallyNoetherian f
    have : CompactSpace Y.left := QuasiCompact.compactSpace_of_compactSpace f
    {}
  have := C.isDedekindDomain₀ K
  have := C.isDedekindDomain₁ K
  have : Nonempty (openLeft (C.isOpenPair_chart K)) :=
    (inferInstance : Nonempty (Spec (.of (K ⊗[k] C.toTwoChartCurve.A₀)))).map fun x ↦ ⟨_, x, rfl⟩
  have : Nonempty (openRight (C.isOpenPair_chart K)) :=
    (inferInstance : Nonempty (Spec (.of (K ⊗[k] C.toTwoChartCurve.A₁)))).map fun x ↦ ⟨_, x, rfl⟩
  exact exists_hasSemistableAdjoint_iff_forall_of_charts (C.isOpenPair_chart K)
    (C.isPullback_chart K)
    M.isRealisation.isBaseChange₀ M.isRealisation.isBaseChange₁ M.isRealisation.comm
    (snd X ((Spec (.of K)).asOver (Spec (.of k)))) (prodChart_snd C.ι₀ K)
    hG (hasFrames_of_isLocallyFreeOfRank (M.obj.isLocallyFreeOfRank_associatedBundle _)) e

/-- **Semistability through the rows of the adjoint bundle**, if its determinant is trivial. -/
theorem exists_hasSemistableAdjoint_iff (hG : HopfAlgebra.IsReductive k H)
    {e : Basis (Fin d) k (adjointComodule k H)} (hdet : (Matrix.of (adjointCoeff e)).det = 1) :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra K F) (_ : Algebra k F) (_ : IsScalarTower k K F)
      (ψ : K ⊗[k] C.toTwoChartCurve.A →ₐ[K] F), TwoChartCurve.IsFunctionField ψ ∧
      (M.E.HasSemistableAdjoint (snd X ((Spec (.of K)).asOver (Spec (.of k)))).left ↔
        CurveField.IsSemistableFamily (T.lattice ψ (adjointCoeff e))) := by
  have := C.isDedekindDomain₀ K
  have := C.isDedekindDomain₁ K
  have hc : FDComod.IsComatrix (k := k) (adjointCoeff e) :=
    (FDComod.isComatrix_coeff (adjointComodule k H) e).transpose_antipode
  obtain ⟨F, _, _, _, _, ψ, hψ, h⟩ := exists_hasSemistableAdjoint_iff_forall M hG e
  refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, ψ, hψ, h.trans
    ⟨fun h ↦ ⟨T.isLatticeFamily_lattice hψ hc, ?_, h⟩, fun h ↦ h.chi_restrict_le⟩⟩
  rw [T.chi_lattice hψ hc hdet, T.finrank_fibre ψ hc]

end TwoChartTorsor

end ClassicalLanglands.BunG
