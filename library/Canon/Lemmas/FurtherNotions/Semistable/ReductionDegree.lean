/-
The degree of the adjoint bundle of a reduction.
-/
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.FaithfulComodule
import Canon.Lemmas.FurtherNotions.Semistable.ReductionValues
import Canon.Lemmas.FurtherNotions.Semistable.RowValues
import Canon.Lemmas.FurtherNotions.Semistable.Subbundle
import Canon.Lemmas.FurtherProofs.SemistableCriterion.AssociatedLattice
import Canon.Lemmas.FurtherProofs.SemistableCriterion.Degree

/-!
# The degree of the adjoint bundle of a reduction

Let a torsor on a curve have a reduction to a closed subgroup. The degree of the adjoint bundle of
the reduction is that of the subspace of the generic fibre of the adjoint bundle of the torsor whose
values at a point of the reduction lie in the Lie algebra of the subgroup.

## Main results

* `FurtherNotions.Semistable.hasLineDegree_det_adjointBundle`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Limits AlgebraicGeometry AlgebraicSet Module TensorProduct
open AlgebraicGeometry.SchemeTorsor HopfAlgebra LanglandsSpectral BeilinsonDrinfeldGrassmannian
open ClassicalLanglands.BunG ClassicalLanglands.BunG.Chart ClassicalLanglands.BunG.TwoChartTorsor
open ClassicalLanglands.CurveBridge
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.Picard (TwoChartCurve)

namespace FurtherNotions.Semistable

variable {k K H H' : Type u} [Field k] [IsAlgClosed k] [Field K] [IsAlgClosed K] [Algebra k K]
  [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H] [CommRing H'] [HopfAlgebra k H']
  [Algebra.FiniteType k H'] {π : H →ₐc[k] H'} (hπ : Function.Surjective π) {C : TwoChartCurve k}
  {T : TwoChartTorsor H C K} {Y : Over (Spec (CommRingCat.of k))}
  [AlgebraicGeometry.IsIntegral Y.left] [AlgebraicGeometry.IsNoetherian Y.left]
  {R : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) Y}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y} (w : TorsorMapAlong π R P)
  {j₀ : (Spec (.of (K ⊗[k] C.A₀))).asOver (Spec (.of k)) ⟶ Y}
  {j₁ : (Spec (.of (K ⊗[k] C.A₁))).asOver (Spec (.of k)) ⟶ Y}
  (hj : IsOpenPair j₀ j₁) (hpb : IsPullback (algHomEquivSpec ((C.res₀ K).restrictScalars k))
    (algHomEquivSpec ((C.res₁ K).restrictScalars k)) j₀ j₁)
  {q₀ : T.P₀.torsor.tot ⟶ P.tot} {q₁ : T.P₁.torsor.tot ⟶ P.tot}
  (h₀ : IsBaseChange T.P₀.torsor P j₀ q₀) (h₁ : IsBaseChange T.P₁.torsor P j₁ q₁)
  (hw : T.ι₀.specMap ≫ q₀ = T.ι₁.specMap ≫ q₁) [IsDedekindDomain (K ⊗[k] C.A₀)]
  [IsDedekindDomain (K ⊗[k] C.A₁)] [Nonempty (openLeft hj)] [Nonempty (openRight hj)]
  [Nonempty (openLeft hj ⊓ openRight hj : Y.left.Opens)] {d : ℕ}
  (b : Basis (Fin d) k (PointDerivation k H)) (f : Y.left ⟶ Spec (.of K)) [IsSmoothProjectiveCurve f]

include hj hpb h₀ h₁ hw in
omit [AlgebraicGeometry.IsNoetherian Y.left] in
/-- The generic fibre of the adjoint bundle and its lattices in the rows over the field of
functions. -/
theorem exists_adjointFibreEquiv :
    letI := functionFieldAlgebra f
    letI := fibreModule f P.adjointBundle
    ∀ [Algebra k Y.left.functionField] [IsScalarTower k K Y.left.functionField]
      {ψ : K ⊗[k] C.A →ₐ[K] Y.left.functionField} (_ : TwoChartCurve.IsFunctionField ψ)
      (_ : ∀ a, ψ (chartFunction _ (mem_overlap hj hpb) a) =
        Y.left.germToFunctionField (openLeft hj ⊓ openRight hj) a),
      ∃ Φ : GenericFibre P.adjointBundle ≃ₗ[Y.left.functionField] T.Fibre ψ (adjointCoeff b),
        (∀ s : Γ(P.adjointBundle, openLeft hj), Φ (CurveBridge.toFibre P.adjointBundle _ s) =
          T.toFibre₀ ψ (adjointCoeff b) (bundleRows h₀ (U := openLeft hj) (fun x ↦ ⟨x, rfl⟩)
            (V := adjointComodule k H) b s)) ∧
        ∀ x v, Φ v ∈ T.lattice ψ (adjointCoeff b) x ↔ v ∈ lattice f P.adjointBundle x := by
  let _ := functionFieldAlgebra f
  intro _ _ ψ hψ hψa
  obtain ⟨Φ, hΦ₀, hΦ₁⟩ := exists_genericFibreEquiv hj hpb h₀ h₁ hw (V := adjointComodule k H) b hψ
    hψa (hasFrames_of_isLocallyFreeOfRank (P.isTorsorAction.isLocallyFreeOfRank_associatedBundle _))
  exact ⟨Φ, hΦ₀, mem_lattice_iff hj hpb h₀ h₁ (V := adjointComodule k H) b f hψ hψa hΦ₀ hΦ₁⟩

include hπ w h₀ h₁ hw in
/-- **The degree of the adjoint bundle of a reduction.** -/
theorem hasLineDegree_det_adjointBundle :
    letI := functionFieldAlgebra f
    ∀ [Algebra k Y.left.functionField] [IsScalarTower k K Y.left.functionField]
      {ψ : K ⊗[k] C.A →ₐ[K] Y.left.functionField} (_ : TwoChartCurve.IsFunctionField ψ)
      (_ : ∀ a, ψ (chartFunction _ (mem_overlap hj hpb) a) =
        Y.left.germToFunctionField (openLeft hj ⊓ openRight hj) a)
      {p : (T.generic ψ).A →ₐ[Y.left.functionField] Y.left.functionField}
      {z : (Spec (.of Y.left.functionField)).asOver (Spec (.of k)) ⟶ R.tot}
      (_ : z ≫ w.hom =
        algHomEquivSpec ((p.restrictScalars k).comp (T.genericHom₀ ψ).toAlgHom) ≫ q₀)
      {W : Submodule Y.left.functionField (T.Fibre ψ (adjointCoeff b))}
      (_ : ∀ a, a ∈ W ↔ (T.generic ψ).lieValue p b a ∈
        LinearMap.range ((PointDerivation.map π).toLinearMap.baseChange Y.left.functionField)),
      (Scheme.Modules.det R.adjointBundle (finrank k (PointDerivation k H'))).HasLineDegree f
        (CurveField.bundleDegree (CurveField.restrict (T.lattice ψ (adjointCoeff b)) W)) := by
  let _ := functionFieldAlgebra f
  intro _ _ ψ hψ hψa p z hz W hW
  let _ := fibreModule f P.adjointBundle
  have := fibreModule_isScalarTower f P.adjointBundle
  let _ := fibreModule f R.adjointBundle
  have := fibreModule_isScalarTower f R.adjointBundle
  have hM : HasFrames P.adjointBundle :=
    hasFrames_of_isLocallyFreeOfRank (P.isTorsorAction.isLocallyFreeOfRank_associatedBundle _)
  have hR := R.isTorsorAction.isLocallyFreeOfRank_associatedBundle (adjointComodule k H')
  have hR' : HasFrames R.adjointBundle := hasFrames_of_isLocallyFreeOfRank hR
  obtain ⟨Φ, hΦ₀, hΦ⟩ := exists_adjointFibreEquiv hj hpb h₀ h₁ hw b f hψ hψa
  obtain ⟨N, i, g, h, hS, ⟨r, hN⟩, hval⟩ := exists_shortExact_adjointBundle w hπ
  let V : Submodule Y.left.functionField (GenericFibre P.adjointBundle) :=
    LinearMap.range (fibreMap i)
  let D := (PointDerivation.map π).toLinearMap.baseChange Y.left.functionField
  have hV : V.map Φ.toLinearMap ≤ W := by
    let g₀ : Spec (.of (K ⊗[k] C.A₀)) ⟶ Y.left := j₀.left
    have : IsOpenImmersion g₀ := hj.left
    have : R.adjointBundle.IsQuasicoherent :=
      R.isQuasicoherent_associatedBundle (adjointComodule k H')
    have h1 := span_range_toFibre (M := R.adjointBundle)
      (U := openLeft hj) (isAffineOpen_opensRange g₀)
    rw [← LinearMap.range_comp, LinearMap.range_eq_map, ← h1, Submodule.map_span,
      Submodule.span_le]
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    have h2 : Φ (fibreMap i (CurveBridge.toFibre R.adjointBundle (openLeft hj) t)) =
        T.toFibre₀ ψ (adjointCoeff b) (bundleRows h₀ (U := openLeft hj) (fun x ↦ ⟨x, rfl⟩)
            (V := adjointComodule k H) b (i.app _ t)) := by
      rw [fibreMap_toFibre, hΦ₀]
    exact (hW _).2 ((congrArg (· ∈ LinearMap.range D) ((congrArg ((T.generic ψ).lieValue p b)
      h2).trans ((T.generic ψ).lieValue_apply p b _))).mpr
        (sum_bundleRows_mem_range w h₀ _ b hz (hval _ t)))
  have hD : Function.Injective D :=
    Module.Flat.lTensor_preserves_injective_linearMap _ (map_injective_of_surjective hπ)
  have := T.finiteDimensional_fibre ψ
    (FDComod.isComatrix_coeff (adjointComodule k H) b).transpose_antipode
  let E : T.Fibre ψ (adjointCoeff b) ≃ₗ[Y.left.functionField]
    Y.left.functionField ⊗[k] PointDerivation k H := (T.generic ψ).lieValue p b
  have hr : finrank Y.left.functionField W = finrank k (PointDerivation k H') := by
    obtain rfl : (LinearMap.range D).comap E.toLinearMap = W := Submodule.ext fun a ↦ (hW a).symm
    rw [(E.ofSubmodule' (LinearMap.range D)).finrank_eq, LinearMap.finrank_range_of_inj hD,
      finrank_baseChange]
  have hV' : finrank Y.left.functionField V = finrank k (PointDerivation k H') := by
    have := hS.mono_f
    rw [LinearMap.finrank_range_of_inj (fibreMap_injective_of_hasFrames hM i)]
    exact finrank_genericFibre hR
  obtain rfl : V.map Φ.toLinearMap = W := Submodule.eq_of_le_of_finrank_eq hV
    ((Φ.finrank_map_eq V).trans (hV'.trans hr.symm))
  have hchi : CurveField.chi (CurveField.restrict (T.lattice ψ (adjointCoeff b))
      (V.map Φ.toLinearMap)) = CurveField.chi (lattice f R.adjointBundle) := by
    have := isCurveField f
    have := finiteDimensional_genericFibre hM
    rw [← chi_restrict_range_fibreMap hS hM (hasFrames_of_isLocallyFreeOfRank hN) f hR']
    exact CurveField.chi_congr ((isLatticeFamily_lattice f hM).restrict V).isFiniteFamily
      ((Φ.submoduleMap V).restrictScalars K) fun x v ↦ hΦ x v.1
  rw [CurveField.bundleDegree, hchi, hr]
  exact hasLineDegree_det f hR

end FurtherNotions.Semistable

end
