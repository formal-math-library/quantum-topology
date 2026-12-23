/-
The linearised monopole equations near a constant path as operators over the cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.NearBundles
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.LimitPairs
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.RegularEstimate
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.PathTerm

/-!
# The linearised equations near a constant path

The linearised monopole equations at a field are an operator of Dirac type plus terms of order zero.
If the metric, the connection and the field are near those of a constant path, then so is this
operator.  The perturbation of the constant path is a one-form and has no derivative.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsNear.norm_diracOperator_add_sub_le`: operators of
  Dirac type with terms of order zero.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.fieldOperator_eq`: the linearised equations.
* `FurtherProofs.MonopoleKnot.SliceDatum.norm_fieldOperator_sub_le`: fields near a constant path.
-/

open scoped ContDiff ENNReal Manifold NNReal
open MeasureTheory

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot.MetricBundle.IsNear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] {n : ℕ}
  {T T' : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T' V} {δ : ℝ≥0}

/-- Operators of Dirac type with terms of order zero that are near each other. -/
theorem norm_diracOperator_add_sub_le (h : IsNear F F' δ) (γ : Fin n → V →L[ℝ] W)
    {A A' : M → V →L[ℝ] W} (hA : MemLp A ∞ T.volume) (hA' : MemLp A' ∞ T'.volume) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : ∀ x, ‖A' x - A x‖ ≤ c) (B : Lp V 2 T'.volume →L[ℝ] Lp W 2 T'.volume) :
    ‖(h.lpEquiv W).symm.toContinuousLinearMap ∘L F'.diracOperator γ (fieldMulL _ A' hA' + B) ∘L
      h.jetEquiv.toContinuousLinearMap - F.diracOperator γ (fieldMulL _ A hA)‖ ≤
        2 * ‖symbolMap γ‖ * δ + c + (1 + δ) ^ 2 * ‖B‖ := by
  have hac : T.volume ≪ T'.volume := Measure.absolutelyContinuous_of_le_smul h.volume_ge
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun J => ?_
  have hJ : ‖F.jetValue J‖ ≤ ‖J‖ := WithLp.norm_fst_le (x := J.1)
  obtain ⟨f, hf⟩ : ∃ f, f = F'.jetValue (h.jetEquiv J) := ⟨_, rfl⟩
  have hf' : f = h.lpEquiv V (F.jetValue J) := Lp.ext <| by
    rw [hf]
    exact (h.coeFn_jetEquiv J).trans (h.coeFn_lpEquiv (F.jetValue J)).symm
  have h1 : ‖(h.lpEquiv W).symm (B f)‖ ≤ (1 + δ) ^ 2 * ‖B‖ * ‖J‖ := by
    have e1 : (h.lpEquiv W).symm (B f) = h.symm.lpEquiv W (B f) := Lp.ext
      ((h.coeFn_lpEquiv_symm (B f)).trans (h.symm.coeFn_lpEquiv (B f)).symm)
    have e2 : ‖f‖ ≤ (1 + δ) * ‖J‖ := hf' ▸ (h.norm_lpEquiv_le _).trans
      (mul_le_mul_of_nonneg_left hJ (by positivity))
    rw [e1]
    refine (h.symm.norm_lpEquiv_le _).trans ?_
    refine (mul_le_mul_of_nonneg_left (B.le_opNorm_of_le e2) (by positivity)).trans_eq (by ring)
  have h2 : ‖(h.lpEquiv W).symm (fieldMulL _ A' hA' f) - fieldMulL _ A hA (F.jetValue J)‖ ≤
      c * ‖J‖ := by
    refine (Lp.norm_le_mul_norm_of_ae_le_mul (g := F.jetValue J) ?_).trans
      (mul_le_mul_of_nonneg_left hJ hc0)
    have e1 := h.coeFn_lpEquiv (F.jetValue J)
    rw [← hf'] at e1
    filter_upwards [Lp.coeFn_sub ((h.lpEquiv W).symm (fieldMulL _ A' hA' f))
      (fieldMulL _ A hA (F.jetValue J)), h.coeFn_lpEquiv_symm (fieldMulL _ A' hA' f),
      hac.ae_le (coeFn_fieldMulL hA' f), coeFn_fieldMulL hA (F.jetValue J), hac.ae_le e1]
      with x e2 e3 e4 e5 e6
    rw [e2, Pi.sub_apply, e3, e4, e5, e6, ← sub_apply]
    exact ContinuousLinearMap.le_of_opNorm_le _ (hc x) _
  have h3 := (ContinuousLinearMap.le_of_opNorm_le _ (h.norm_diracOperator_sub_le γ) J)
  have h4 : ((h.lpEquiv W).symm.toContinuousLinearMap ∘L
      F'.diracOperator γ (fieldMulL _ A' hA' + B) ∘L h.jetEquiv.toContinuousLinearMap -
        F.diracOperator γ (fieldMulL _ A hA)) J =
      ((h.lpEquiv W).symm.toContinuousLinearMap ∘L F'.diracOperator γ 0 ∘L
        h.jetEquiv.toContinuousLinearMap - F.diracOperator γ 0) J +
      ((h.lpEquiv W).symm (fieldMulL _ A' hA' f) - fieldMulL _ A hA (F.jetValue J)) +
      (h.lpEquiv W).symm (B f) := by
    have e1 : F'.diracOperator γ (fieldMulL _ A' hA' + B) (h.jetEquiv J) =
        F'.diracOperator γ 0 (h.jetEquiv J) + (fieldMulL _ A' hA' f + B f) := by
      rw [hf]
      exact diracOperator_eq_add _
    have e2 := diracOperator_eq_add (γ := γ) (B := fieldMulL _ A hA) J
    refine (congrArg₂ (· - ·) (congrArg (h.lpEquiv W).symm e1) e2).trans ?_
    have e3 (p q r s t : Lp W 2 T.volume) : p + (q + r) - (s + t) = p - s + (q - t) + r := by abel
    rw [map_add, map_add]
    exact e3 _ _ _ _ _
  rw [h4, add_mul, add_mul]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h3 h2)) h1)

end FurtherProofs.InstantonKnot.MetricBundle.IsNear

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {u : M → PairSpace}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]

/-- **The linearised equations at a field**, for the metric itself. -/
theorem SpincBundle.Family.fieldOperator_eq {P : S.Family Λ} {l : Λ} (hu : S.theory.IsField u)
    (hP : ∀ x, (P.metric l).toFun x = 1)
    {B : Lp PairSpace 2 T.volume →L[ℝ] Lp PairSpace 2 T.volume} (hB : P.IsTermDeriv l u B) :
    (P.problem fun _ _ => ()).fieldOperator (l, u) =
      S.pairs.diracOperator pairSymbol (fieldMulL T.volume _ (memLp_pairProduct hu) + B) := by
  obtain ⟨L, hL⟩ := Family.exists_isLinearization (C := fun _ _ => ())
    (S.theory.isCondition_of_contDiff contDiff_const) hu hB
  rw [hL.fieldOperator_eq hu]
  have h1 (A) (J : S.pairs.jets) : S.pairs.diracOperator pairSymbol (A + B) J =
      S.pairs.diracOperator pairSymbol A J + B (S.pairs.jetValue J) := by
    rw [MetricBundle.diracOperator_eq_add, MetricBundle.diracOperator_eq_add (B := A), add_assoc]
    rfl
  exact ContinuousLinearMap.ext fun J =>
    (Family.fst_linearization_apply hL hu (isEquationDeriv_one hu hP) hB J).trans (h1 _ J).symm

end

variable {D : SliceDatum} {x : MonopoleFloer.Field D.Slice}

/-- **The linearised equations at a constant path** for a one-form as a perturbation. -/
theorem SliceDatum.line_limitTerm_eq {c : D.Slice → Fin 3 → ℝ}
    (hc : D.perturbation = fun _ => (c, 0)) (hx : D.IsNondegenerate x)
    (hu : D.spinc.theory.IsField (D.pathEquiv (0, fun _ => x))) :
    D.line (.const ℝ (D.limitTerm hx.1.smooth)) = D.spinc.pairs.diracOperator pairSymbol
      (fieldMulL D.metric.cylinder.volume _ (SpincBundle.memLp_pairProduct hu)) := by
  have hz := hx.1.isFlowLine
  have h2 := SliceDatum.operator_pathEquiv_eq hx hx hz
    (B := .const ℝ (D.limitTerm hx.1.smooth)) fun t v => D.limitTerm_coe hx.1.smooth v
  have h3 := SliceDatum.isAsymptotic_flowLine hz hx hx
  obtain ⟨L, hL, -, -⟩ := SliceDatum.hasDimension_family (l := ()) (C := fun _ _ => ())
    (D.spinc.theory.isCondition_of_contDiff contDiff_const) hx hx h3
  have hB : (D.family Unit).IsTermDeriv () (D.pathEquiv (0, fun _ => x)) 0 := by
    intro J w hJ
    filter_upwards [Lp.coeFn_zero PairSpace 2 D.metric.cylinder.volume] with p hp
    simp only [SliceDatum.family_term, hc, zero_apply, hp]
    exact hasDerivAt_const _ _
  rw [← h2]
  refine ContinuousLinearMap.ext fun J => ?_
  rw [← SliceDatum.fst_linearization_apply hx hx h3 hL]
  refine (SpincBundle.Family.fst_linearization_apply hL hu
    (SpincBundle.isEquationDeriv_one hu fun _ => rfl) hB J).trans ?_
  exact add_zero _

variable {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × D.Slice) 4} {S : SpincBundle T}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {P : S.Family Λ}
  {l : Λ} {u : ℝ × D.Slice → PairSpace}

/-- **The linearised equations near a constant path** are near those of the constant path. -/
theorem SliceDatum.norm_fieldOperator_sub_le {c : D.Slice → Fin 3 → ℝ}
    (hc : D.perturbation = fun _ => (c, 0)) (hx : D.IsNondegenerate x) {δ : ℝ≥0}
    (h : D.spinc.pairs.IsNear S.pairs δ) (hu : S.theory.IsField u)
    (hP : ∀ p, (P.metric l).toFun p = 1)
    {B : Lp PairSpace 2 T.volume →L[ℝ] Lp PairSpace 2 T.volume} (hB : P.IsTermDeriv l u B) {η : ℝ}
    (hη : ∀ p, ‖u p - D.pathEquiv (0, fun _ => x) p‖ ≤ η) :
    ‖(h.lpEquiv PairSpace).symm.toContinuousLinearMap ∘L
      (P.problem fun _ _ => ()).fieldOperator (l, u) ∘L h.jetEquiv.toContinuousLinearMap -
        D.line (.const ℝ (D.limitTerm hx.1.smooth))‖ ≤ 2 * ‖symbolMap pairSymbol‖ * δ +
          ‖pairProduct.toContinuousBilinearMap‖ * η + (1 + δ) ^ 2 * ‖B‖ := by
  have h0 := isAsymptotic_flowLine hx.1.isFlowLine hx hx
  have h1 : D.spinc.theory.IsField (D.pathEquiv (0, fun _ => x)) :=
    ⟨h0.1, SpincBundle.exists_norm_le_of_isAsymptotic D.cylinder.isEndSystem h0.1
      (Sum.rec (fun _ => hx.1.smooth) fun _ => hx.1.smooth) h0.2⟩
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη (0, Classical.arbitrary _))
  rw [SpincBundle.Family.fieldOperator_eq hu hP hB, line_limitTerm_eq hc hx h1]
  refine h.norm_diracOperator_add_sub_le pairSymbol _ _ (by positivity) (fun p => ?_) B
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q => ?_
  have h2 := pairProduct.toContinuousBilinearMap.le_opNorm₂ (u p - D.pathEquiv (0, fun _ => x) p) q
  refine Eq.trans_le ?_ (h2.trans ?_)
  · rw [map_sub]
    rfl
  · gcongr
    exact hη p

end FurtherProofs.MonopoleKnot
