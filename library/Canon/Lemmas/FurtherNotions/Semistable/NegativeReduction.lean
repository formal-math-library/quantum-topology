/-
Parabolic reductions of negative degree.
-/
import Canon.Lemmas.FurtherNotions.Ramanathan.MovingPoint
import Canon.Lemmas.FurtherNotions.Semistable.ConstantSubbundle
import Canon.Lemmas.FurtherNotions.Semistable.ParabolicReductions
import Canon.Lemmas.FurtherNotions.Semistable.SectionLattice

/-!
# Parabolic reductions of negative degree

Let `G` be a connected reductive group over an algebraically closed field of characteristic zero
whose Lie algebra is not commutative. The trivial `G`-bundle on a smooth projective curve has a
reduction to a parabolic subgroup whose adjoint bundle has negative degree.

## Main results

* `FurtherNotions.Semistable.exists_parabolic_neg_of_section`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry AlgebraicSet Module
open TensorProduct HopfAlgebra LanglandsSpectral BeilinsonDrinfeldGrassmannian
open ClassicalLanglands.BunG ClassicalLanglands.BunG.Chart ClassicalLanglands.BunG.TwoChartTorsor
open ClassicalLanglands.CurveBridge SatakeTheory.Parabolic
open ClassicalLanglands hiding associatedBundle

namespace FurtherNotions.Semistable

variable {k K H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [Field K] [IsAlgClosed K]
  [Algebra k K] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- **Parabolic reductions of negative degree.** A bundle with a section on a curve, under a
reductive group whose Lie algebra is not commutative, has a reduction to a parabolic subgroup whose
adjoint bundle has negative degree. -/
theorem exists_parabolic_neg_of_section (hH : IsReductive k H)
    {x y : PointDerivation k H} (hxy : ⁅x, y⁆ ≠ 0)
    {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of K)).asOver (Spec (.of k)))} {σ : X ⊗ _ ⟶ P.tot} (hσ : σ ≫ P.proj = 𝟙 _)
    [IsSmoothProjectiveCurve (snd X ((Spec (.of K)).asOver (Spec (.of k)))).left] :
    ∃ (H' : Type u) (_ : CommRing H') (_ : HopfAlgebra k H') (_ : Algebra.FiniteType k H')
      (π : H →ₐc[k] H') (R : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k)))
        (X ⊗ (Spec (.of K)).asOver (Spec (.of k)))) (q : R.tot ⟶ P.tot), IsParabolic π ∧
          q ≫ P.proj = R.proj ∧ R.act ≫ q = lift (fst R.tot _ ≫ q)
            (snd R.tot _ ≫ algHomEquivSpec (π : H →ₐ[k] H')) ≫ P.act ∧
              ∃ d < 0, (Scheme.Modules.det R.adjointBundle
                (finrank k (PointDerivation k H'))).HasLineDegree
                  (snd X ((Spec (.of K)).asOver (Spec (.of k)))).left d := by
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
  let _ : Algebra k Y.left.functionField := .compHom _ (algebraMap k K)
  have : IsScalarTower k K Y.left.functionField := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨ψ, hψ, hψa⟩ := exists_isFunctionField (C.isOpenPair_chart K) (C.isPullback_chart K)
    (snd X ((Spec (.of K)).asOver (Spec (.of k)))) (prodChart_snd C.ι₀ K)
  have := isCurveField f
  let b := finBasis k (PointDerivation k H)
  obtain ⟨Λ, _, _, _, ⟨B⟩⟩ := hH.exists_pinning
  have : IsOpenImmersion (C.chart₀ K).left := (C.isOpenPair_chart K).left
  obtain ⟨p, hp⟩ := hT.exists_lattice_eq_basisLattice hσ hψ
  obtain ⟨g, h1, t, ht⟩ := CurveField.exists_apply_one_eq_zero K Y.left.functionField
  have hc := (FDComod.isComatrix_coeff (adjointComodule k H) b).transpose_antipode
  let e : Basis _ Y.left.functionField (T.Fibre ψ (adjointCoeff b)) :=
    .ofEquivFun ((T.generic ψ).rowsAt p hc)
  have he (a : T.Fibre ψ (adjointCoeff b)) (j) : e.repr a j =
      p (AffineTorsor.rows (adjointCoeff b) (T.generic ψ) |>.subtype a j) :=
    (T.generic ψ).repr_ofEquivFun_rowsAt p hc a j
  obtain ⟨p', l, a, ha, ha'⟩ := (T.generic ψ).exists_lieValue_notMem p b hH B.toBorelTorus hxy
    (f := g.restrictScalars k) h1 ht
  obtain ⟨Z, w, z, hz⟩ := Ramanathan.exists_reduction_of_algHom hH B.toBorelTorus l hψ
    (i := C.chart₀ K) (q₀ := q₀) hT.isBaseChange₀.isPullback.w p'
  have hπ := SatakeTheory.Parabolic.isParabolic_attractor hH B.toBorelTorus l
  let W : Submodule Y.left.functionField (T.Fibre ψ (adjointCoeff b)) :=
    (LinearMap.range ((PointDerivation.map (Bialgebra.Quotient.mkBialgHom (R := k)
      (attractorIdeal (innerAction B.toBorelTorus.torus) l))).toLinearMap.baseChange
        Y.left.functionField)).comap ((T.generic ψ).lieValue p' b).toLinearMap
  refine ⟨_, _, _, _, _, Z, w.hom, hπ, w.hom_proj, w.act_hom, _, ?_,
    hasLineDegree_det_adjointBundle hπ.1 w (C.isOpenPair_chart K) (C.isPullback_chart K)
      hT.isBaseChange₀ hT.isBaseChange₁ hT.comm b f hψ hψa hz (W := W) fun a ↦ Iff.rfl⟩
  by_contra! h0
  refine ha' _ (fun j ↦ ?_) (CurveField.map_coord_mem_of_chi_le e (W := W) ?_ g ha)
  · refine (he _ j).symm.trans ?_
    rw [e.repr_sum_self]
    exact congrArg g (he a j)
  rw [← funext (hp hc)]
  exact sub_nonneg.1 h0

end FurtherNotions.Semistable

end
