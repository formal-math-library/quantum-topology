/-
The determinants for systems of covectors detect semistable bundles.
-/
import Canon.Lemmas.AffineGroup.AdjointDeterminant.Reductive
import Canon.Lemmas.ClassicalLanglands.BunG.Euler.Adjoint
import Canon.Lemmas.FurtherProofs.BundleQuotient.ThetaCharts
import Canon.Lemmas.FurtherProofs.SemistableCriterion.AdjointAction
import Canon.Lemmas.FurtherProofs.SemistableCriterion.AdjointSemistable
import Canon.Lemmas.FurtherProofs.SemistableCriterion.BlockFrames
import Canon.Lemmas.FurtherProofs.SemistableCriterion.BlockSemistable
import Canon.Lemmas.FurtherProofs.SemistableCriterion.ThetaCovectors

/-!
# The criterion for semistable bundles

Let `V` be a faithful representation with irreducible blocks of a reductive group. A torsor on a
curve is semistable exactly if some general system of covectors for its bundle `P(V)` has an
invertible determinant: the adjoint bundle acts on `P(V)`, so both are semistable or none is, and a
bundle of slope zero is semistable exactly if it has general covectors.

## Main results

* `BundleQuotient.BlockRepresentation.IsIrreducible.isSemistableFamily`: associated bundles of a
  semistable torsor.
* `BundleQuotient.Setting.detectsSemistable`: the criterion.
-/

noncomputable section

open AlgebraicGeometry AlgebraicSet CategoryTheory CartesianMonoidalCategory CurveField HopfAlgebra
  Module TensorProduct
open ClassicalLanglands.BunG (TwoChartTorsor Model)
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)

universe u

namespace BundleQuotient

/-- **The associated bundle of a torsor with a semistable adjoint bundle is semistable**, if the
blocks of the representation are irreducible. -/
theorem BlockRepresentation.IsIrreducible.isSemistableFamily {k H K F : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    {C : TwoChartCurve k} [Field K] [IsAlgClosed K] [Algebra k K] [IsDedekindDomain (K ⊗[k] C.A₀)]
    [IsDedekindDomain (K ⊗[k] C.A₁)] [Field F] [Algebra K F] [Algebra k F] [IsScalarTower k K F]
    {ψ : K ⊗[k] C.A →ₐ[K] F} (hψ : TwoChartCurve.IsFunctionField ψ) {V : BlockRepresentation k H}
    (hV : V.IsIrreducible) {T : TwoChartTorsor H C K} {d : ℕ}
    {e : Basis (Fin d) k (adjointComodule k H)}
    (h : IsSemistableFamily (T.lattice ψ (adjointCoeff e))) :
    IsSemistableFamily (T.lattice ψ V.c) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have := T.finiteDimensional_fibre ψ
    (FDComod.isComatrix_coeff (adjointComodule k H) e).transpose_antipode
  refine T.isSemistableFamily_lattice_of_action hψ hV h
    (fun x a ha v hv ↦ TwoChartTorsor.adjointAction_mem_lattice e V.isComatrix ha hv)
    (fun b a v hv i hi ↦ ?_) fun b ↦ TwoChartTorsor.eq_bot_or_forall_mem e T ψ hV b
  rw [TwoChartTorsor.adjointAction_apply]
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hj : V.block j = b
  · rw [V.eq_zero_of_block_ne _ _ (hj.trans_ne hi.symm), map_zero, zero_smul]
  · rw [hv j hj, mul_zero, smul_zero]

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  (D : Setting C.toTwoChartCurve H)

/-- **The determinants detect semistable bundles.** -/
theorem Setting.detectsSemistable (hG : IsReductive k H) (hV : D.IsIrreducible)
    (he : finrank k (C.toTwoChartCurve.A ⧸
      LinearMap.range (C.toTwoChartCurve.twistedDifference (-1))) + 1 < D.e)
    (hr : (D.n * D.e) ^ 3 + D.n * (2 * D.e) < D.r) : D.DetectsSemistable := by
  refine ⟨hG, fun K _ _ _ T M ↦ ?_⟩
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have := C.isDedekindDomain₀ K
  have := C.isDedekindDomain₁ K
  let e := Module.finBasis k (adjointComodule k H)
  have hc := (FDComod.isComatrix_coeff (adjointComodule k H) e).transpose_antipode
  have hdet := (FDComod.isComatrix_coeff (adjointComodule k H) e).det_transpose_antipode
    (hG.det_coeff_adjointComodule e)
  obtain ⟨F, _, _, _, _, ψ, hψ, hM⟩ := TwoChartTorsor.exists_hasSemistableAdjoint_iff M hG hdet
  have := hψ.isCurveField
  have := T.finiteDimensional_fibre ψ D.isComatrix
  have := T.finiteDimensional_fibre ψ hc
  obtain ⟨hP₀, hP₁, hP⟩ := poleDivisor_spec (k := K) hψ.transcendental
  have hdeg := D.degree_add_one_sub_genus hψ
  have hgen : genus K F + 1 < D.e := by
    have h := hψ.degree_poleDivisor (-1)
    rw [degree_zsmul] at h
    omega
  obtain ⟨x, hx, hxz⟩ := D.exists_place hψ
  rw [hM]
  constructor
  · intro hA
    have hL := hV.isSemistableFamily hψ hA
    obtain ⟨hcech, w, hw, hwb⟩ := D.exists_isFrame hψ hL he
    obtain ⟨l, hl⟩ := hL.exists_isGeneral (k₀ := k) hdeg hgen rfl (by
      rw [T.finrank_fibre ψ D.isComatrix]
      have h : (((D.n * D.e) ^ 3 + D.n * (2 * D.e) : ℕ) : ℤ) < D.r := by exact_mod_cast hr
      push_cast at h ⊢
      nlinarith) hx
    have hb := fun j ↦ BlockRepresentation.component_eq_self_iff _ |>.1 (hwb j)
    exact ⟨l, w, hcech, hw, fun j i h ↦ (hb j).1 i h, fun j i h ↦ (hb j).2 i h, fun G₀ G₁ h ↦
      isUnit_iff_ne_zero.2 ((D.isGeneral_iff hψ hw h hP₀ hP₁ hxz l).1 hl)⟩
  · rintro ⟨l, w, hw⟩
    obtain ⟨G₀, G₁, h⟩ := T.exists_isGram D.isSelfPairing w
    have hl := (D.isGeneral_iff hψ hw.isFrame h hP₀ hP₁ hxz l).2 (hw.isUnit_theta _ _ h).ne_zero
    have hL := hl.isSemistableFamily (T.isLatticeFamily_lattice hψ D.isComatrix)
      (by rw [T.finrank_fibre ψ D.isComatrix, T.chi_lattice hψ D.isComatrix hV.det_of]) hdeg D.r_pos
      rfl
    refine ⟨T.isLatticeFamily_lattice hψ hc, ?_, fun W ↦ ?_⟩
    · rw [T.finrank_fibre ψ hc, T.chi_lattice hψ hc hdet]
    · have h := hL.bundleDegree_restrict_le_of_injective
        (β := TwoChartTorsor.adjointAction e T ψ D.isComatrix) (T.isLatticeFamily_lattice hψ hc)
        (fun x a ha v hv ↦ TwoChartTorsor.adjointAction_mem_lattice e D.isComatrix ha hv)
        (TwoChartTorsor.injective_adjointAction e T ψ D.isComatrix D.adjoin_eq_top) W
      rwa [bundleDegree, sub_nonpos] at h

end BundleQuotient
