/-
Parabolic reductions of a bundle and subbundles of its adjoint bundle.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Charts.Realisation
import Canon.Lemmas.FurtherNotions.Ramanathan.PositiveReduction
import Canon.Lemmas.FurtherNotions.Semistable.ReductionDegree

/-!
# Parabolic reductions and subbundles of the adjoint bundle

Let `G` be a connected reductive group over an algebraically closed field of characteristic zero
and `P` a `G`-bundle on a smooth projective curve. No reduction of `P` to a parabolic subgroup has
an adjoint bundle of positive degree exactly if no subbundle of the adjoint bundle of `P` has
positive degree.

## Main results

* `FurtherNotions.Semistable.forall_parabolic_nonpos_iff`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry AlgebraicSet Module
open TensorProduct HopfAlgebra LanglandsSpectral BeilinsonDrinfeldGrassmannian
open ClassicalLanglands.BunG ClassicalLanglands.BunG.Chart ClassicalLanglands.BunG.TwoChartTorsor
open ClassicalLanglands.CurveBridge
open ClassicalLanglands hiding associatedBundle

namespace FurtherNotions.Semistable

/-- The adjoint bundle of a reduction is a subbundle. -/
theorem hasLineDegree_nonpos_of_reduction {k H H' : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing H'] [HopfAlgebra k H']
    [Algebra.FiniteType k H'] {π : H →ₐc[k] H'} (hπ : Function.Surjective π)
    {Y : Over (Spec (CommRingCat.of k))}
    {R : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) Y}
    {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y} (w : TorsorMapAlong π R P)
    {K : Type u} [Field K] {f : Y.left ⟶ Spec (.of K)}
    (h : ∀ (F : Y.left.Modules) (i : F ⟶ P.adjointBundle) (r : ℕ), Mono i →
      Scheme.Modules.IsLocallyFreeOfRank r F →
        ∀ d, (Scheme.Modules.det F r).HasLineDegree f d → d ≤ 0) {d : ℤ}
    (hd : (Scheme.Modules.det R.adjointBundle
      (finrank k (PointDerivation k H'))).HasLineDegree f d) : d ≤ 0 := by
  obtain ⟨N, i, p, h', hS, -, -⟩ := exists_shortExact_adjointBundle w hπ
  exact h R.adjointBundle i _ hS.mono_f
    (R.isTorsorAction.isLocallyFreeOfRank_associatedBundle (adjointComodule k H')) d hd

variable {k K H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [Field K] [IsAlgClosed K]
  [Algebra k K] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- **Semistability by parabolic reductions and by the adjoint bundle.** Every reduction of a bundle
to a parabolic subgroup has an adjoint bundle of degree at most zero exactly if every subbundle of
the adjoint bundle has degree at most zero. -/
theorem forall_parabolic_nonpos_iff (hH : IsReductive k H)
    (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of K)).asOver (Spec (.of k))))
    [IsSmoothProjectiveCurve (snd X ((Spec (.of K)).asOver (Spec (.of k)))).left] :
    (∀ (H' : Type u) [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H'] (π : H →ₐc[k] H')
      (R : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k)))
        (X ⊗ (Spec (.of K)).asOver (Spec (.of k)))) (q : R.tot ⟶ P.tot), IsParabolic π →
          q ≫ P.proj = R.proj → R.act ≫ q = lift (fst R.tot _ ≫ q)
            (snd R.tot _ ≫ algHomEquivSpec (π : H →ₐ[k] H')) ≫ P.act →
              ∀ d, (Scheme.Modules.det R.adjointBundle
                (finrank k (PointDerivation k H'))).HasLineDegree
                  (snd X ((Spec (.of K)).asOver (Spec (.of k)))).left d → d ≤ 0) ↔
    ∀ (F : (X ⊗ (Spec (.of K)).asOver (Spec (.of k))).left.Modules) (i : F ⟶ P.adjointBundle)
      (r : ℕ), Mono i → Scheme.Modules.IsLocallyFreeOfRank r F →
        ∀ d, (Scheme.Modules.det F r).HasLineDegree
          (snd X ((Spec (.of K)).asOver (Spec (.of k)))).left d → d ≤ 0 := by
  refine ⟨fun h ↦ ?_, fun h H' _ _ _ π R q hπ h1 h2 d ↦
    hasLineDegree_nonpos_of_reduction hπ.1 ⟨q, h1, h2⟩ h⟩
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
  have hM : HasFrames P.adjointBundle :=
    hasFrames_of_isLocallyFreeOfRank (P.isTorsorAction.isLocallyFreeOfRank_associatedBundle _)
  let b := finBasis k (PointDerivation k H)
  obtain ⟨Φ, -, hΦ⟩ := exists_adjointFibreEquiv (C.isOpenPair_chart K) (C.isPullback_chart K)
    hT.isBaseChange₀ hT.isBaseChange₁ hT.comm b f hψ hψa
  refine (forall_degree_nonpos_iff f hM).2 fun W ↦ ?_
  by_contra! hW
  have := isCurveField f
  have := finiteDimensional_genericFibre hM
  have hpos : 0 < CurveField.bundleDegree
      (CurveField.restrict (T.lattice ψ (adjointCoeff b)) (W.map Φ.toLinearMap)) := by
    have h1 := CurveField.chi_congr ((isLatticeFamily_lattice f hM).restrict W).isFiniteFamily
      (L' := CurveField.restrict (T.lattice ψ (adjointCoeff b)) (W.map Φ.toLinearMap))
      ((Φ.submoduleMap W).restrictScalars K) fun x v ↦ hΦ x v.1
    rw [CurveField.bundleDegree, h1, Φ.finrank_map_eq W]
    exact sub_pos.2 hW
  obtain ⟨Λ, _, _, _, ⟨B⟩⟩ := hH.exists_pinning
  have : IsOpenImmersion (C.chart₀ K).left := (C.isOpenPair_chart K).left
  obtain ⟨l, Z, w, p, z, V, hz, hV, hdeg⟩ := Ramanathan.exists_reduction_of_bundleDegree_pos hH
    B.toBorelTorus hψ (i := C.chart₀ K) (q₀ := q₀) hT.isBaseChange₀.isPullback.w b hpos
  have hπ := SatakeTheory.Parabolic.isParabolic_attractor hH B.toBorelTorus l
  exact hdeg.not_ge (h _ _ Z w.hom hπ w.hom_proj w.act_hom _
    (hasLineDegree_det_adjointBundle hπ.1 w (C.isOpenPair_chart K) (C.isPullback_chart K)
      hT.isBaseChange₀ hT.isBaseChange₁ hT.comm b f hψ hψa hz hV))

end FurtherNotions.Semistable

end
