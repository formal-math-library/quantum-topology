/-
Regularity of order two for operators of Dirac type between metric bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.AdjointPair
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Density
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.ParallelMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Symbol

/-!
# Operators of Dirac type on sections of class `L²_2`

An operator of Dirac type with a parallel symbol carries sections of class `L²_2` to sections of
class `L²_1`.  Conversely, a section of class `L²_1` whose image is of class `L²_1` is of class
`L²_2`, if the curvature is bounded.

## Main definition

* `FurtherProofs.InstantonKnot.IsParallelSymbol.secondOperator`: the operator on sections of class
  `L²_2`.

## Main results

* `FurtherProofs.InstantonKnot.IsParallelSymbol.exists_secondJets`: regularity of order two, with
  an estimate.
* `FurtherProofs.InstantonKnot.IsParallelSymbol.exists_secondJets_add`: the same for operators
  with a part of order zero.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (IsDiracSymbol IsExhaustion)
open FurtherProofs.InstantonKnot.MetricBundle

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n} {τ : M → ℝ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {γ : Fin n → V →L[ℝ] W} {F : MetricBundle T V} {F' : MetricBundle T W} {N N' : ℝ}

section Gradient

/-- The symbol of the covariant derivative. -/
def gradientSymbol (n : ℕ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (i : Fin n) : V →L[ℝ] PiLp 2 fun _ : Fin n => V :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => V).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.single ℝ (fun _ : Fin n => V) i

omit [FiniteDimensional ℝ V] in
theorem symbolMap_gradientSymbol : symbolMap (gradientSymbol n V) = .id ℝ _ := by
  refine ContinuousLinearMap.ext fun a => PiLp.ext fun j => ?_
  simp [symbolMap_apply, gradientSymbol, Pi.single_apply]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The covariant derivative has a parallel symbol. -/
theorem isParallelSymbol_gradientSymbol (F : MetricBundle T V) :
    IsParallelSymbol F F.forms (gradientSymbol n V) :=
  isParallelSymbol_iff.2 <| by
    rw [symbolMap_gradientSymbol]
    exact ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem diracOperator_gradientSymbol (J : F.jets) :
    F.diracOperator (gradientSymbol n V) 0 J = F.jetGradient J := by
  refine Lp.ext ((coeFn_diracOperator_zero J).trans (ae_of_all _ fun x => ?_))
  have h := symbolMap_apply (gradientSymbol n V) (F.jetGradient J x)
  rw [symbolMap_gradientSymbol] at h
  exact h.symm

/-- The formal adjoint of the covariant derivative. -/
private theorem inner_jetGradient_jetValue [BoundarylessManifold I M] [SigmaCompactSpace M]
    [T2Space M] (J : F.jets) (L : F.forms.jets) : ⟪F.jetGradient J, F.forms.jetValue L⟫ =
      ⟪F.jetValue J, F.forms.formalAdjoint (gradientSymbol n V) 0 L⟫ := by
  rw [← diracOperator_gradientSymbol]
  exact (isParallelSymbol_gradientSymbol F).inner_diracOperator J L

end Gradient

namespace IsParallelSymbol

variable (h : IsParallelSymbol F F' γ)

/-- **The operator on sections of class `L²_2`.** -/
def secondOperator : F.secondJets →L[ℝ] F'.jets :=
  mapJets (isParallelSymbol_iff.1 h) ∘L F.gradientJet

theorem jetValue_secondOperator (J : F.secondJets) :
    F'.jetValue (h.secondOperator J) = F.diracOperator γ 0 (F.toJet J) := by
  have h1 := coeFn_jetValue_mapJets (isParallelSymbol_iff.1 h) (F.gradientJet J)
  rw [jetValue_gradientJet] at h1
  refine Lp.ext (h1.trans ?_)
  filter_upwards [coeFn_diracOperator_zero (γ := γ) (F.toJet J)] with x hx
  rw [hx]
  exact symbolMap_apply _ _

variable [BoundarylessManifold I M] {J : F.jets} {K : F'.jets} {u : M → V}
include h

section Weak

variable {R : Lp V 2 T.volume →L[ℝ] Lp (PiLp 2 fun _ : Fin n => W) 2 T.volume}
  (hR : ∀ f, R f =ᵐ[T.volume] fun x => F.symbolCurvature γ x (f x))
include hR

/-- The image of the covariant derivative of a smooth section. -/
private theorem diracOperator_formsSymbol (hJ : F.IsJet J.1 u) {G : F.forms.jets}
    (hG : F.forms.IsJet G.1 (F.gradient u)) : F.forms.diracOperator (formsSymbol γ) 0 G =
      F'.jetGradient (mapJets (isParallelSymbol_iff.1 h) G) + R (F.jetValue J) := by
  refine Lp.ext ?_
  filter_upwards [hG.coeFn_diracOperator (formsSymbol γ),
    (hG.mapJet (isParallelSymbol_iff.1 h)).snd_ae_eq, hJ.fst_ae_eq, hR (F.jetValue J),
    Lp.coeFn_add (F'.jetGradient (mapJets (isParallelSymbol_iff.1 h) G)) (R (F.jetValue J))]
    with x h1 h2 h3 h4 h5
  have h6 := h.symbolMap_gradient_gradient hJ.isSmooth x
  rw [symbolMap_apply] at h6
  rw [h5, Pi.add_apply, h4]
  exact h1.trans (h6.trans (congrArg₂ (· + ·) h2.symm
    (congrArg (F.symbolCurvature γ x) h3.symm)))

variable [SigmaCompactSpace M] [T2Space M]

/-- The covariant derivative of a smooth section is a weak solution. -/
private theorem inner_jetGradient_of_isJet (hc : HasCompactSupport u) (hJ : F.IsJet J.1 u)
    (L : F'.forms.jets) : ⟪F.jetGradient J, F'.forms.formalAdjoint (formsSymbol γ) 0 L⟫ =
      ⟪F.diracOperator γ 0 J, F'.forms.formalAdjoint (gradientSymbol n W) 0 L⟫ +
        ⟪R (F.jetValue J), F'.forms.jetValue L⟫ := by
  have hL := isParallelSymbol_iff.1 h
  obtain ⟨G, hG⟩ := (isSmooth_gradient hJ.isSmooth).exists_isJet (hasCompactSupport_gradient hc)
  have e1 : F.forms.jetValue G = F.jetGradient J := Lp.ext (hG.fst_ae_eq.trans hJ.snd_ae_eq.symm)
  have e2 : F'.jetValue (mapJets hL G) = F.diracOperator γ 0 J := by
    refine Lp.ext ((hG.mapJet hL).fst_ae_eq.trans ?_)
    filter_upwards [hJ.coeFn_diracOperator γ] with x hx
    rw [hx]
    exact symbolMap_apply _ _
  have e3 := inner_jetGradient_jetValue (mapJets hL G) L
  have e4 := h.forms.inner_diracOperator (B := 0) G L
  rw [diracOperator_formsSymbol h hR hJ hG, inner_add_left] at e4
  rw [← e1, ← e2, ← e3]
  exact e4.symm

/-- The covariant derivative is a weak solution. -/
private theorem inner_jetGradient (hJK : F.diracOperator γ 0 J = F'.jetValue K)
    (L : F'.forms.jets) : ⟪F.jetGradient J, F'.forms.formalAdjoint (formsSymbol γ) 0 L⟫ =
      ⟪F'.jetGradient K + R (F.jetValue J), F'.forms.jetValue L⟫ := by
  have c : Continuous fun J => ⟪F.diracOperator γ 0 J, F'.forms.formalAdjoint
      (gradientSymbol n W) 0 L⟫ + ⟪R (F.jetValue J), F'.forms.jetValue L⟫ :=
    ((F.diracOperator γ 0).continuous.inner continuous_const).add
      ((R.continuous.comp F.jetValue.continuous).inner continuous_const)
  have h1 := jets_induction (isClosed_eq (F.jetGradient.continuous.inner continuous_const) c)
    (fun J u hc hJ => inner_jetGradient_of_isJet h hR hc hJ L) J
  have h2 := inner_jetGradient_jetValue K L
  rw [inner_add_left, h2, ← hJK]
  exact h1

end Weak

variable [T2Space M] (hγ : IsDiracSymbol γ) (hN : F.IsCurvatureBound N)
include hγ hN

/-- The contracted curvature as an operator on square integrable sections. -/
private theorem exists_curvatureTerm :
    ∃ R : Lp V 2 T.volume →L[ℝ] Lp (PiLp 2 fun _ : Fin n => W) 2 T.volume,
      (∀ f, R f =ᵐ[T.volume] fun x => F.symbolCurvature γ x (f x)) ∧
        ∀ f, ‖R f‖ ≤ n ^ 2 * N * ‖f‖ := by
  have hm : MemLp (F.symbolCurvature γ) ∞ T.volume :=
    memLp_top_of_bound (stronglyMeasurable_field (F := F) (F' := F'.forms) fun u hu =>
      h.isSmooth_symbolCurvature hu).aestronglyMeasurable (n ^ 2 * N)
        (ae_of_all _ (hN.norm_symbolCurvature_le hγ))
  exact ⟨fieldMulL T.volume _ hm, coeFn_fieldMulL hm, fun f =>
    norm_fieldMulL_apply_le hm f (ae_of_all _ fun x _ => hN.norm_symbolCurvature_le hγ x)⟩

variable [SigmaCompactSpace M] (hN' : F.forms.IsCurvatureBound N')
include hN'

/-- The covariant derivative is a section of class `L²_1` of the bundle of one-forms. -/
private theorem exists_jetValue_eq (hτ : IsExhaustion T.frame τ)
    (hJK : F.diracOperator γ 0 J = F'.jetValue K) :
    ∃ Q : F.forms.jets, F.forms.jetValue Q = F.jetGradient J ∧
      ‖Q‖ ≤ ‖F'.jetGradient K‖ + n ^ 2 * N * ‖F.jetValue J‖ +
        (1 + n ^ 2 * N') * ‖F.jetGradient J‖ := by
  obtain ⟨R, hR, hRN⟩ := exists_curvatureTerm h hγ hN
  have hδ := isDiracSymbol_formsSymbol hγ
  obtain ⟨Q, hQ, hQ'⟩ := h.forms.adjoint.exists_jet_of_weakSolution hδ.adjoint hτ hN'
    (p := F.jetGradient J) (q := F'.jetGradient K + R (F.jetValue J))
    (B := ContinuousLinearMap.adjoint 0) fun L => by exact inner_jetGradient h hR hJK L
  have hD : F.forms.diracOperator (formsSymbol γ) 0 Q = F'.jetGradient K + R (F.jetValue J) := by
    rw [← hQ']
    simp [formalAdjoint]
  have h1 := h.forms.norm_le_diracOperator hδ hN' 0 Q
  rw [hD, hQ, ContinuousLinearMap.opNorm_zero, add_zero] at h1
  exact ⟨Q, hQ, h1.trans (add_le_add_left ((norm_add_le _ _).trans (add_le_add_right (hRN _) _)) _)⟩

variable (hτ : IsSecondExhaustion T τ)
include hτ

/-- **Regularity of order two.**  A section of class `L²_1` whose image is of class `L²_1` is of
class `L²_2`. -/
theorem exists_secondJets (hJK : F.diracOperator γ 0 J = F'.jetValue K) :
    ∃ L : F.secondJets, F.toJet L = J ∧ ‖L‖ ≤ ‖K‖ + (2 + n ^ 2 * (N + N')) * ‖J‖ := by
  obtain ⟨Q, hQ, hQJ⟩ := exists_jetValue_eq h hγ hN hN' hτ.toIsExhaustion hJK
  have hJQ : WithLp.toLp 2 (J.1, Q.1) ∈ F.secondJets := by
    rw [secondJets_eq_secondPairs hτ]
    exact ⟨J.2, Q.2, hQ⟩
  refine ⟨⟨_, hJQ⟩, rfl, ?_⟩
  have h1 : ‖WithLp.toLp 2 (J.1, Q.1)‖ ≤ ‖J‖ + ‖Q‖ := norm_le_norm_fst_add_norm_snd _
  have h2 : ‖F'.jetGradient K‖ ≤ ‖K‖ := WithLp.norm_snd_le _ K.1
  have h3 : ‖F.jetGradient J‖ ≤ ‖J‖ := WithLp.norm_snd_le _ J.1
  have h4 : ‖F.jetValue J‖ ≤ ‖J‖ := WithLp.norm_fst_le _ J.1
  have hN0 : 0 ≤ n ^ 2 * N := mul_nonneg (by positivity) hN.nonneg
  have hN0' : 0 ≤ 1 + n ^ 2 * N' := add_nonneg zero_le_one (mul_nonneg (by positivity) hN'.nonneg)
  refine h1.trans ?_
  linarith [mul_le_mul_of_nonneg_left h4 hN0, mul_le_mul_of_nonneg_left h3 hN0']

/-- **Regularity of order two** for operators with a part of order zero which carries sections of
class `L²_1` to sections of class `L²_1`. -/
theorem exists_secondJets_add {B : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume} {b : F.jets →L[ℝ] F'.jets}
    (hb : F'.jetValue (b J) = B (F.jetValue J)) (hJK : F.diracOperator γ B J = F'.jetValue K) :
    ∃ L : F.secondJets, F.toJet L = J ∧ ‖L‖ ≤ ‖K‖ + (2 + n ^ 2 * (N + N') + ‖b‖) * ‖J‖ := by
  obtain ⟨L, hL, h1⟩ := h.exists_secondJets hγ hN hN' hτ (J := J) (K := K - b J) <| by
    rw [map_sub, hb, ← hJK, diracOperator_eq_add (B := B), add_sub_cancel_right]
  refine ⟨L, hL, h1.trans ?_⟩
  linarith [norm_sub_le K (b J), b.le_opNorm J]

end IsParallelSymbol

end FurtherProofs.InstantonKnot
