/-
Operators of Dirac type with a term of order zero, on sections of class `L²_1` and `L²_2`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.CylinderOperator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.TestOperator
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Dirac
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Injective
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Restriction

/-!
# Operators of Dirac type with a term of order zero

The linearised equations at a bounded section `a` are an operator of Dirac type whose part of order
zero is the product with `a` and a further term.  It stays Fredholm if `a` changes by a section of
class `L²_1` and the further term by a compact operator.  Its restriction to the sections of class
`L²_2` has the same kernel and the same cokernel.

## Main results

* `FurtherProofs.InstantonKnot.isFredholm_diracOperator_add`: changes of the part of order zero.
* `FurtherProofs.InstantonKnot.IsParallelSymbol.isRegularRestriction_of_testSections`: the
  restriction.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (IsDiracSymbol)

noncomputable section

namespace FurtherProofs.InstantonKnot

open MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {n : ℕ}
  {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T W} {γ : Fin n → V →L[ℝ] W}
  {P : V →ₗ[ℝ] V →ₗ[ℝ] W} {a v : M → V} {b b' : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume}

/-- **Operators of Dirac type stay Fredholm** if their terms of order zero change by a section of
class `L²_1` and a compact operator. -/
theorem isFredholm_diracOperator_add (ha : F.IsBounded a) (hv : F.IsBounded v) {J : F.jets}
    (hJ : F.IsJet J.1 v) {C : ℝ≥0} (hC : F.IsEmbedded C)
    (h : (F.diracOperator γ (fieldMulL T.volume _ (ha.memLp P) + b)).IsFredholm)
    (hb : IsCompactOperator ((b' - b) ∘L F.jetValue))
    (hav : MemLp (fun x => P.toContinuousBilinearMap (a x + v x)) ∞ T.volume) :
    (F.diracOperator γ (fieldMulL T.volume _ hav + b')).IsFredholm := by
  have hv4 : MemLp (fun x => P.toContinuousBilinearMap (v x)) 4 T.volume := by
    have h1 : MemLp v 4 T.volume := ⟨hv.isSmooth.stronglyMeasurable.aestronglyMeasurable,
      (eLpNorm_congr_ae hJ.fst_ae_eq).symm.trans_lt
        ((hC J).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top enorm_lt_top))⟩
    exact P.toContinuousBilinearMap.comp_memLp' h1
  have h1 := (isCompactOperator_fieldMulL_of_memLp_four hC (hv.memLp P) hv4).add hb
  have h2 := (FloerAnalysis.isFredholm_add_compact h (K := fieldMulL T.volume _ (hv.memLp P) ∘L
    F.jetValue + (b' - b) ∘L F.jetValue) h1).1
  refine (congrArg ContinuousLinearMap.IsFredholm (ContinuousLinearMap.ext fun K => ?_)).mpr h2
  have h3 : fieldMulL T.volume _ hav (F.jetValue K) = fieldMulL T.volume _ (ha.memLp P)
      (F.jetValue K) + fieldMulL T.volume _ (hv.memLp P) (F.jetValue K) := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_add (fieldMulL T.volume _ (ha.memLp P) (F.jetValue K))
      (fieldMulL T.volume _ (hv.memLp P) (F.jetValue K)), coeFn_fieldMulL hav (F.jetValue K),
      coeFn_fieldMulL (ha.memLp P) (F.jetValue K), coeFn_fieldMulL (hv.memLp P) (F.jetValue K)]
      with x h3 h4 h5 h6
    rw [h3, h4, Pi.add_apply, h5, h6, map_add, _root_.add_apply]
  have h4 (B : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume) : F.diracOperator γ B K =
      F.diracOperator γ 0 K + B (F.jetValue K) := diracOperator_eq_add K
  rw [_root_.add_apply, _root_.add_apply, h4, h4 (_ + b), _root_.add_apply, _root_.add_apply, h3]
  simp only [ContinuousLinearMap.comp_apply, _root_.sub_apply]
  abel

variable {τ : M → ℝ} {N N' : ℝ}

/-- **Operators of Dirac type with a term of order zero** on the sections of class `L²_2`. -/
theorem IsParallelSymbol.isRegularRestriction_of_testSections (h : IsParallelSymbol F F' γ)
    (hγ : IsDiracSymbol γ) (hP : IsParallelPairing F F F' P) (hτ : IsSecondExhaustion T τ)
    (hN : F.IsCurvatureBound N) (hN' : F.forms.IsCurvatureBound N') (ha : F.IsBounded a)
    {β : F.jets →L[ℝ] F'.jets} (hβ : ∀ J, F'.jetValue (β J) = b (F.jetValue J))
    {D : F.secondJets →L[ℝ] F'.jets} (hD : ∀ w : F.testSections, F'.jetValue (D (F.testJet w))
      =ᵐ[T.volume] fun x => ∑ i, γ i (F.deriv i w.1 x) +
        (P (a x) (w.1 x) + b (F.jetValue (F.toJet (F.testJet w))) x)) :
    IsRegularRestriction F.toJet F'.jetValue
      (F.diracOperator γ (fieldMulL T.volume _ (ha.memLp P) + b)) D where
  injective_left := F.injective_toJet
  injective_right := F'.injective_jetValue
  denseRange := F'.denseRange_jetValue
  apply_eq J := F.denseRange_testJet.induction_on J (isClosed_eq (by fun_prop) (by fun_prop))
    fun w => Lp.ext ((hD w).trans
      ((isSecondJet_testJet w).fst.coeFn_diracOperator_fieldMulL γ (ha.memLp P) b).symm)
  exists_eq {J K} hJK := by
    have h1 : F'.jetValue ((pairJets hP ha + β) J) =
        (fieldMulL T.volume _ (ha.memLp P) + b) (F.jetValue J) := by
      rw [_root_.add_apply, map_add, hβ, _root_.add_apply]
      exact congrArg (· + _) (Lp.ext ((coeFn_jetValue_pairJets hP ha J).trans
        (coeFn_fieldMulL (ha.memLp P) (F.jetValue J)).symm))
    obtain ⟨L, hL, -⟩ := h.exists_secondJets_add hγ hN hN' hτ h1 hJK
    exact ⟨L, hL⟩

end FurtherProofs.InstantonKnot
