/-
The tangent bundle of a bundle of flag varieties along a reduction.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Euler.Adjoint
import Canon.Lemmas.FurtherNotions.Semistable.ParabolicReductions

/-!
# The tangent bundle along a reduction

A reduction `R` of a bundle `P` of a group `G` to a subgroup `Q` is a section of `P/Q`. The tangent
bundle of `P/Q` along its fibres at this section is the bundle that `R` associates with the
representation `Lie G / Lie Q` of `Q`. On a curve its degree is minus that of the adjoint bundle of
`R` if `G` is connected and reductive, as then the adjoint bundle of `P` has degree zero.

## Main definition

* `HopfAlgebra.lieQuotient`.

## Main results

* `AlgebraicGeometry.SchemeTorsor.hasLineDegree_adjointBundle_zero`.
* `AlgebraicGeometry.SchemeTorsor.hasLineDegree_lieQuotient_iff`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry AlgebraicSet Module
open TensorProduct HopfAlgebra LanglandsSpectral BeilinsonDrinfeldGrassmannian
open ClassicalLanglands.BunG ClassicalLanglands.BunG.Chart ClassicalLanglands.BunG.TwoChartTorsor
open ClassicalLanglands.CurveBridge FurtherNotions.Semistable
open ClassicalLanglands hiding associatedBundle

/-- The Lie algebra of a group modulo that of a subgroup, as a representation of the subgroup. -/
def HopfAlgebra.lieQuotient {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
    (π : H →ₐc[k] H') : FDComod.{u, u} k H' :=
  FDComod.cokernel (FDComod.ofHom (M := adjointComodule k H')
    (N := restrictRep π (adjointComodule k H)) (PointDerivation.map π).toLinearMap
    (LinearMap.ext fun η => (rTensor_map_adjointCoact π η).symm))

namespace AlgebraicGeometry.SchemeTorsor

variable {k K H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [Field K] [IsAlgClosed K]
  [Algebra k K] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- **The adjoint bundle of a bundle of a connected reductive group has degree zero.** -/
theorem hasLineDegree_adjointBundle_zero (hH : IsReductive k H)
    (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of K)).asOver (Spec (.of k))))
    [IsSmoothProjectiveCurve (snd X ((Spec (.of K)).asOver (Spec (.of k)))).left] :
    (Scheme.Modules.det P.adjointBundle (finrank k (PointDerivation k H))).HasLineDegree
      (snd X ((Spec (.of K)).asOver (Spec (.of k)))).left 0 := by
  let Y := X ⊗ (Spec (.of K)).asOver (Spec (.of k))
  let f : Y.left ⟶ Spec (.of K) := (snd X ((Spec (.of K)).asOver (Spec (.of k)))).left
  have : Algebra.FinitePresentation k H := .of_finiteType.1 inferInstance
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨T, q₀, q₁, hT⟩ := exists_isRealisation_family C P
  have : AlgebraicGeometry.IsIntegral Y.left := (C.model K).isIntegral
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
  have : Nonempty (openLeft (C.isOpenPair_chart K) ⊓ openRight (C.isOpenPair_chart K) :
      Y.left.Opens) := ⟨⟨_, genericPoint_mem _, genericPoint_mem _⟩⟩
  let _ := functionFieldAlgebra f
  let _ := fibreModule f P.adjointBundle
  have := fibreModule_isScalarTower f P.adjointBundle
  let _ : Algebra k Y.left.functionField := .compHom _ (algebraMap k K)
  have : IsScalarTower k K Y.left.functionField := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨ψ, hψ, hψa⟩ := exists_isFunctionField (C.isOpenPair_chart K) (C.isPullback_chart K)
    (snd X ((Spec (.of K)).asOver (Spec (.of k)))) (prodChart_snd C.ι₀ K)
  have hr : Scheme.Modules.IsLocallyFreeOfRank (finrank k (PointDerivation k H)) P.adjointBundle :=
    P.isTorsorAction.isLocallyFreeOfRank_associatedBundle (adjointComodule k H)
  have hM : HasFrames P.adjointBundle := hasFrames_of_isLocallyFreeOfRank hr
  let b := finBasis k (PointDerivation k H)
  obtain ⟨Φ, -, hΦ⟩ := exists_adjointFibreEquiv (C.isOpenPair_chart K) (C.isPullback_chart K)
    hT.isBaseChange₀ hT.isBaseChange₁ hT.comm b f hψ hψa
  have hb : FDComod.IsComatrix (k := k) ((adjointComodule k H).coeff b) :=
    FDComod.isComatrix_coeff (adjointComodule k H) b
  have := isCurveField f
  have h := CurveBridge.hasLineDegree_det f hr
  have h1 := CurveField.chi_congr (isLatticeFamily_lattice f hM).isFiniteFamily
    (L' := T.lattice ψ (adjointCoeff b)) (Φ.restrictScalars K) hΦ
  rwa [← h1, T.chi_lattice hψ hb.transpose_antipode
    (hb.det_transpose_antipode (hH.det_coeff_adjointComodule b)), sub_self] at h

/-- **The degree of the tangent bundle along a reduction** is minus that of the adjoint bundle of
the reduction. -/
theorem hasLineDegree_lieQuotient_iff (hH : IsReductive k H) {H' : Type u} [CommRing H']
    [HopfAlgebra k H'] [Algebra.FiniteType k H'] {π : H →ₐc[k] H'} (hπ : Function.Surjective π)
    {R : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of K)).asOver (Spec (.of k)))}
    {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of K)).asOver (Spec (.of k)))} (w : TorsorMapAlong π R P)
    [IsSmoothProjectiveCurve (snd X ((Spec (.of K)).asOver (Spec (.of k)))).left] {d : ℤ} :
    (Scheme.Modules.det (R.associatedBundle (lieQuotient π))
      (finrank k (lieQuotient π))).HasLineDegree
        (snd X ((Spec (.of K)).asOver (Spec (.of k)))).left d ↔
    (Scheme.Modules.det R.adjointBundle (finrank k (PointDerivation k H'))).HasLineDegree
        (snd X ((Spec (.of K)).asOver (Spec (.of k)))).left (-d) := by
  let Y := X ⊗ (Spec (.of K)).asOver (Spec (.of k))
  let f : Y.left ⟶ Spec (.of K) := (snd X ((Spec (.of K)).asOver (Spec (.of k)))).left
  have : AlgebraicGeometry.IsIntegral Y.left := CurveBridge.isIntegral f
  have : AlgebraicGeometry.IsNoetherian Y.left :=
    have := SmoothOfRelativeDimension.smooth (n := 1) f
    have := LocallyOfFiniteType.isLocallyNoetherian f
    have : CompactSpace Y.left := QuasiCompact.compactSpace_of_compactSpace f
    {}
  let φ : adjointComodule k H' ⟶ restrictRep π (adjointComodule k H) :=
    FDComod.ofHom (M := adjointComodule k H') (N := restrictRep π (adjointComodule k H))
      (PointDerivation.map π).toLinearMap
      (LinearMap.ext fun η ↦ (rTensor_map_adjointCoact π η).symm)
  have hφ : Function.Injective (FDComod.Hom.toLinearMap φ) := map_injective_of_surjective hπ
  have hS := R.isTorsorAction.shortExact_associatedBundle _ (FDComod.shortExact_cokernelπ φ hφ)
  have h₁ : Scheme.Modules.IsLocallyFreeOfRank (finrank k (PointDerivation k H')) R.adjointBundle :=
    R.isTorsorAction.isLocallyFreeOfRank_associatedBundle (adjointComodule k H')
  have h₂ : Scheme.Modules.IsLocallyFreeOfRank (finrank k (PointDerivation k H))
      (R.associatedBundle (restrictRep π (adjointComodule k H))) :=
    R.isTorsorAction.isLocallyFreeOfRank_associatedBundle (restrictRep π (adjointComodule k H))
  have h₃ : Scheme.Modules.IsLocallyFreeOfRank (finrank k (lieQuotient π))
      (R.associatedBundle (lieQuotient π)) :=
    R.isTorsorAction.isLocallyFreeOfRank_associatedBundle (lieQuotient π)
  have hchi := chi_add_chi_of_shortExact f hS (hasFrames_of_isLocallyFreeOfRank h₁)
    (hasFrames_of_isLocallyFreeOfRank h₂) (hasFrames_of_isLocallyFreeOfRank h₃)
  have := isIso_bundleRestrict w (adjointComodule k H)
  have h0 := (P.hasLineDegree_adjointBundle_zero hH).of_iso
    (Scheme.Modules.detIso (asIso (w.bundleRestrict (adjointComodule k H))) _)
  have h0' := eq_of_hasLineDegree_det f h₂ h0
  have hr := (LinearMap.range (FDComod.Hom.toLinearMap φ)).finrank_quotient_add_finrank
  rw [LinearMap.finrank_range_of_inj hφ] at hr
  have e : ∀ {c₁ c₂ c₃ d₁ d₃ g : ℤ} {r₁ r₂ r₃ : ℕ}, r₃ + r₁ = r₂ → c₁ + c₃ = c₂ →
      0 = c₂ - r₂ * g → d₁ = c₁ - r₁ * g → d₃ = c₃ - r₃ * g → d₁ = -d₃ := by
    rintro _ _ _ _ _ _ _ _ _ rfl rfl h rfl rfl
    push_cast at h
    linarith
  refine ⟨fun hd ↦ ?_, fun hd ↦ ?_⟩
  · exact (congrArg (Scheme.Modules.HasLineDegree f _) (e hr hchi h0' rfl
      (eq_of_hasLineDegree_det f h₃ hd))).mp (hasLineDegree_det f h₁)
  · exact (congrArg (Scheme.Modules.HasLineDegree f _) (neg_injective (e hr hchi h0'
      (eq_of_hasLineDegree_det f h₁ hd) rfl)).symm).mp (hasLineDegree_det f h₃)

end AlgebraicGeometry.SchemeTorsor

end
