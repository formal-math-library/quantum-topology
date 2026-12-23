/-
The linearised Seiberg-Witten equations for another metric, as an operator on one space of pairs.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationProd
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Stretch
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.Equivariance
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.SliceSpaces
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.Basic

/-!
# The linearised equations for another metric

Let a Riemannian metric be changed on a compact set.  The pairs of class `L²_1` are the same for
both metrics, so the linearised Seiberg-Witten equations for the new metric are an operator of first
order on them.  It has another symbol, and its part of order zero changes on the compact set only.

## Main definition

* `FurtherProofs.MonopoleKnot.matrixMap`: a pair at a point in the frames which a matrix gives.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.isChange_stretch`: pairs for both metrics.
* `FurtherProofs.MonopoleKnot.SpincBundle.exists_isEquationDeriv_eq`: the linearised equations.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {u : M → PairSpace} {G : T.Stretch} {K : Set M} {x : M}

/-- A pair at a point in the frames which a matrix gives. -/
def matrixMap (A : Matrix (Fin 4) (Fin 4) ℝ) : PairSpace →L[ℝ] PairSpace :=
  (prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap ∘L
    (Matrix.toEuclideanCLM (𝕜 := ℝ) A).prodMap (.id ℝ ℍ[ℝ]) ∘L
      (prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap

theorem continuous_matrixMap : Continuous matrixMap :=
  continuous_clm_apply.2 fun p => (prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.comp
    (((PiLp.continuous_toLp 2 _).comp
      (continuous_id.matrix_mulVec (continuous_const (y := ofLp p.fst)))).prodMk continuous_const)

theorem matrixMap_one : matrixMap 1 = .id ℝ PairSpace := by
  rw [matrixMap, map_one]
  rfl

theorem matrixMap_mul (A B : Matrix (Fin 4) (Fin 4) ℝ) (p : PairSpace) :
    matrixMap A (matrixMap B p) = matrixMap (A * B) p := by
  rw [matrixMap, matrixMap, matrixMap, map_mul]
  rfl

omit [FiniteDimensional ℝ E] in
theorem matrixMap_apply (G : T.Stretch) (u : M → PairSpace) (x : M) :
    matrixMap (G.toFun x) (u x) = stretchPair G u x := by
  refine congrArg (fun a => toLp 2 (a, (u x).snd)) (PiLp.ext fun i => ?_)
  exact (G.components_apply (fun y => (u y).fst) x i).symm

namespace SpincBundle

/-- The covariant derivatives of pairs agree where the metric does not change. -/
private theorem deriv_stretchPair (hK : IsClosed K) (hG : ∀ y ∉ K, G.toFun y = 1) (hx : x ∉ K)
    (hu : S.pairs.IsDiffAt u x) (i : Fin 4) :
    (S.stretch G).pairs.deriv i (stretchPair G u) x = S.pairs.deriv i u x := by
  have hU := hK.isOpen_compl
  have h1 : stretchPair G u =ᶠ[𝓝 x] u := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [← matrixMap_apply, hG y hy, matrixMap_one, ContinuousLinearMap.id_apply]
  have h2 := (S.plus.isIdentification_stretch hU hG).toIsIdentification.trivial (V := ℝ)
  obtain ⟨ha, hφ⟩ := MetricBundle.isDiffAt_prod.1 hu
  have ha' : (MetricBundle.trivial (T.stretch G) ℝ).forms.IsDiffAt (fun y => (u y).fst) x :=
    (h2.forms.isDiffAt_comp_iff hx).1 ha
  have h3 : (S.stretch G).plus.deriv i (fun y => (u y).snd) x =
      S.plus.deriv i (fun y => (u y).snd) x := by
    simpa [covariant] using S.covariant_stretch (Filter.mem_of_superset (hU.mem_nhds hx) hG) 0
      (fun y => (u y).snd) i
  rw [MetricBundle.deriv_congr_of_eventuallyEq h1, MetricBundle.deriv_prod hu,
    MetricBundle.deriv_prod (MetricBundle.isDiffAt_prod.2 ⟨ha', hφ⟩), h3]
  exact congrArg (fun a => toLp 2 (a, _)) (h2.forms.deriv_comp hx ha' i).symm

omit [FiniteDimensional ℝ E] in
/-- The matrices of a metric which changes on a compact set are those of a compact set. -/
theorem exists_isCompact_mem (hK : IsCompact K) (hG : ∀ y ∉ K, G.toFun y = 1) :
    ∃ C : Set (Matrix (Fin 4) (Fin 4) ℝ), IsCompact C ∧ ∀ x, G.toFun x ∈ C := by
  obtain ⟨C, hC⟩ := G.exists_abs_le hK
  refine ⟨insert (1 : Matrix (Fin 4) (Fin 4) ℝ) (univ.pi fun _ => univ.pi fun _ => Icc (-C) C),
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).insert _, fun x => ?_⟩
  by_cases hx : x ∈ K
  · exact .inr fun i _ j _ => abs_le.1 (hC x hx i j)
  · exact .inl (hG x hx)

omit [FiniteDimensional ℝ E] in
/-- Continuous functions of the matrices of a metric are bounded. -/
private theorem exists_norm_comp_le {W : Type*} [SeminormedAddCommGroup W]
    {f : Matrix (Fin 4) (Fin 4) ℝ → W} (hf : Continuous f) (hK : IsCompact K)
    (hG : ∀ y ∉ K, G.toFun y = 1) : ∃ C : ℝ≥0, ∀ x, ‖f (G.toFun x)‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_isCompact_mem hK hG
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨B.toNNReal, fun x => (hB _ (h x)).trans (Real.le_coe_toNNReal _)⟩

omit [FiniteDimensional ℝ E] in
/-- Continuous functions of the matrices of a metric are measurable. -/
private theorem stronglyMeasurable_comp [MeasurableSpace M] [BorelSpace M] (G : T.Stretch)
    {W : Type*} [TopologicalSpace W] {f : Matrix (Fin 4) (Fin 4) ℝ → W} (hf : Continuous f) :
    StronglyMeasurable fun x => f (G.toFun x) :=
  hf.comp_stronglyMeasurable (measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
    (G.stronglyMeasurable_apply i j).measurable).stronglyMeasurable

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

variable (S) in
/-- **Pairs for another metric** which is the same off a compact set. -/
theorem isChange_stretch (hK : IsCompact K) (hG : ∀ y ∉ K, G.toFun y = 1) :
    MetricBundle.IsChange S.pairs (S.stretch G).pairs (fun x => matrixMap (G.toFun x))
      (fun x => matrixMap (G.toFun x)⁻¹)
        (fun x => MetricBundle.gradientMap (G.toFun x) (matrixMap (G.toFun x))) K := by
  have hs {u : M → PairSpace} :
      (S.stretch G).pairs.IsSmooth (fun x => matrixMap (G.toFun x) (u x)) ↔ S.pairs.IsSmooth u := by
    simp only [matrixMap_apply]
    exact MetricBundle.isSmooth_prod.trans ((and_congr_left' ((MetricBundle.trivial T
      ℝ).isSmooth_components G)).trans MetricBundle.isSmooth_prod.symm)
  have h1 (x : M) (p : PairSpace) : matrixMap (G.toFun x) (matrixMap (G.toFun x)⁻¹ p) = p := by
    rw [matrixMap_mul, Matrix.mul_nonsing_inv _ (G.det_pos x).ne'.isUnit, matrixMap_one]
    rfl
  obtain ⟨B, hB⟩ := exists_norm_comp_le (f := matrixMap) continuous_matrixMap hK hG
  obtain ⟨B', hB'⟩ := exists_norm_comp_le (G := G.inv) (f := matrixMap) continuous_matrixMap hK
    fun x hx => (congrArg (·⁻¹) (hG x hx)).trans inv_one
  refine MetricBundle.isChange_gradientMap hK hG (fun u hu => hs.2 hu) (fun v hv => ?_)
    (fun x p => ?_) h1 (stronglyMeasurable_comp G continuous_matrixMap) (B := max B B')
    (fun x _ => (hB x).trans (le_max_left _ _)) (fun x _ => (hB' x).trans (le_max_right _ _))
    fun x hx => ⟨fun p => ?_, fun u hu i => ?_⟩
  · rw [← hs]
    simpa only [h1] using hv
  · rw [matrixMap_mul, Matrix.nonsing_inv_mul _ (G.det_pos x).ne'.isUnit, matrixMap_one]
    rfl
  · rw [hG x hx, matrixMap_one]
    rfl
  · simp only [matrixMap_apply]
    rw [deriv_stretchPair hK.isClosed hG hx (hu.isDiffAt x), ← matrixMap_apply, hG x hx,
      matrixMap_one]
    rfl

private theorem continuous_pairProduct :
    Continuous fun p => (pairProduct p).toContinuousLinearMap :=
  (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ pairProduct).continuous_of_finiteDimensional

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- The bilinear part of the equations as a field of linear maps. -/
theorem memLp_pairProduct (hu : S.theory.IsField u) :
    MemLp (fun y => (pairProduct (u y)).toContinuousLinearMap) ∞ T.volume := by
  obtain ⟨hu, C, hC⟩ := hu
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : PairSpace) C).exists_bound_of_continuousOn
    (f := fun p => (pairProduct p).toContinuousLinearMap) continuous_pairProduct.continuousOn
  exact memLp_top_of_bound (E := PairSpace →L[ℝ] PairSpace)
    (continuous_pairProduct.comp_stronglyMeasurable hu.stronglyMeasurable).aestronglyMeasurable B
      (ae_of_all _ fun x => hB _ (mem_closedBall_zero_iff.2 (hC x)))

/-- The symbol of the equations for another metric is bounded. -/
theorem memLp_symbol (S : SpincBundle T) (hK : IsCompact K) (hG : ∀ y ∉ K, G.toFun y = 1) :
    MemLp (fun x => symbolMap pairSymbol ∘L
      MetricBundle.gradientMap (G.toFun x) (matrixMap (G.toFun x))) ∞ T.volume := by
  have h := S.isChange_stretch hK hG
  obtain ⟨C, hC⟩ := h.exists_norm_le
  exact memLp_top_of_bound (E := (PiLp 2 fun _ : Fin 4 => PairSpace) →L[ℝ] PairSpace)
    ((ContinuousLinearMap.compL ℝ _ _ _ (symbolMap pairSymbol)).continuous.comp_stronglyMeasurable
      h.stronglyMeasurable).aestronglyMeasurable (‖symbolMap pairSymbol‖ * C) (ae_of_all _ fun x =>
        (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr; exact hC x))

/-- **The linearised equations for another metric** are an operator on the pairs of class `L²_1`,
which differs from that for the first metric in the symbol and by a term of order zero with compact
support. -/
theorem exists_isEquationDeriv_eq (hu : S.theory.IsField u) (hK : IsCompact K)
    (hG : ∀ y ∉ K, G.toFun y = 1) : ∃ (β : M → PairSpace →L[ℝ] PairSpace) (hβ : MemLp β ∞ T.volume),
      (∀ x ∉ K, β x = 0) ∧ S.IsEquationDeriv G u
        (fieldMulL T.volume _ (S.memLp_symbol hK hG) ∘L S.pairs.jetGradient +
          fieldMulL T.volume _ (memLp_pairProduct hu) ∘L S.pairs.jetValue +
            fieldMulL T.volume β hβ ∘L S.pairs.jetValue) := by
  obtain ⟨Q, hQ, ⟨C, hC⟩, hQ0, hQ1⟩ := (S.isChange_stretch hK hG).exists_gradient_eq
  let b (p : PairSpace) : PairSpace →L[ℝ] PairSpace := (pairProduct p).toContinuousLinearMap
  let f (p : Matrix (Fin 4) (Fin 4) ℝ × PairSpace) : PairSpace →L[ℝ] PairSpace :=
    b (matrixMap p.1 p.2) ∘L matrixMap p.1 - b p.2
  have hf : Continuous f := by
    have h1 : Continuous fun p : Matrix (Fin 4) (Fin 4) ℝ × PairSpace => matrixMap p.1 :=
      continuous_matrixMap.comp continuous_fst
    exact ((continuous_pairProduct.comp (h1.clm_apply continuous_snd)).clm_comp h1).sub
      (continuous_pairProduct.comp continuous_snd)
  let β (x : M) : PairSpace →L[ℝ] PairSpace := symbolMap pairSymbol ∘L Q x + f (G.toFun x, u x)
  have hβ0 (x : M) (hx : x ∉ K) : β x = 0 := by
    simp [β, f, hQ0 x hx, hG x hx, matrixMap_one]
  have hβ : MemLp β ∞ T.volume := by
    obtain ⟨C₁, hC₁, h1⟩ := exists_isCompact_mem hK hG
    obtain ⟨C₂, hC₂⟩ := hu.2
    obtain ⟨B, hB⟩ := (hC₁.prod (isCompact_closedBall (0 : PairSpace)
      C₂)).exists_bound_of_continuousOn (f := f) hf.continuousOn
    have h3 := (ContinuousLinearMap.compL ℝ _ _ _
      (symbolMap pairSymbol)).continuous.comp_stronglyMeasurable hQ
    have h4 := hf.comp_stronglyMeasurable
      ((stronglyMeasurable_comp G continuous_id).prodMk hu.1.stronglyMeasurable)
    refine memLp_top_of_bound (E := PairSpace →L[ℝ] PairSpace) (h3.add h4).aestronglyMeasurable
      (‖symbolMap pairSymbol‖ * C + B) (ae_of_all _ fun x => ?_)
    have h2 : u x ∈ Metric.closedBall 0 C₂ := mem_closedBall_zero_iff.2 (hC₂ x)
    refine norm_add_le_of_le ((ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      gcongr
      exact hC x)) (hB (G.toFun x, u x) ⟨h1 x, h2⟩)
  refine ⟨β, hβ, hβ0, fun J w hJ => ?_⟩
  filter_upwards [hJ.fst_ae_eq, hJ.snd_ae_eq,
    Lp.coeFn_add (fieldMulL T.volume _ (S.memLp_symbol hK hG) (S.pairs.jetGradient J) +
      fieldMulL T.volume _ (memLp_pairProduct hu) (S.pairs.jetValue J))
      (fieldMulL T.volume β hβ (S.pairs.jetValue J)),
    Lp.coeFn_add (fieldMulL T.volume _ (S.memLp_symbol hK hG) (S.pairs.jetGradient J))
      (fieldMulL T.volume _ (memLp_pairProduct hu) (S.pairs.jetValue J)),
    coeFn_fieldMulL (S.memLp_symbol hK hG) (S.pairs.jetGradient J),
    coeFn_fieldMulL (memLp_pairProduct hu) (S.pairs.jetValue J),
    coeFn_fieldMulL hβ (S.pairs.jetValue J)] with x h1 h2 h3 h4 h5 h6 h7
  have h8 := hQ1 w x hJ.isSmooth
  simp only [matrixMap_apply] at h8
  have h9 : (S.stretch G).linearisation (stretchPair G u) (stretchPair G w) x =
      symbolMap pairSymbol ((S.stretch G).pairs.gradient (stretchPair G w) x) +
        pairProduct (stretchPair G u x) (stretchPair G w x) := by
    rw [symbolMap_apply]
    rfl
  have e1 : S.pairs.jetValue J x = w x := h1
  have e2 : S.pairs.jetGradient J x = S.pairs.gradient w x := h2
  refine (h3.trans (congrArg₂ (· + ·) (h4.trans (congrArg₂ (· + ·) h5 h6)) h7)).trans ?_
  rw [h9, h8, e1, e2, ← matrixMap_apply, ← matrixMap_apply, map_add]
  have h10 (a p q r : PairSpace) : a + p + (q + (r - p)) = a + q + r := by abel
  exact h10 _ _ _ _

end SpincBundle

end FurtherProofs.MonopoleKnot
