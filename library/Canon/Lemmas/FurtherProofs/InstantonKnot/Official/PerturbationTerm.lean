/-
The gradients of official perturbations are slice terms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Critical
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.CylinderTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.InnerProduct
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Linear
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Volume

/-!
# Perturbations of the Chern-Simons function

The gradient of a finite sum of cylinder functions on the connections of a marked bundle is the
gradient of a smooth slice term of the quaternion bundle.

## Main results

* `FurtherProofs.InstantonKnot.Official.exists_isSmoothTerm`: the slice term.
* `FurtherProofs.InstantonKnot.Official.hasDerivAt_eval_line`: the derivative along a one-form.
-/

open scoped Manifold ContDiff Topology Quaternion NNReal ENNReal RealInnerProductSpace Matrix
open Set Filter Manifold InstantonWeb GaugeAnalysis GaugeAnalysis.Marking GaugeAnalysis.ConvexCharts
open MeasureTheory FarTopology.Excision FarTopology.Excision.ParallelFrame InstantonWeb.FlatModel

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [T2Space M] [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M]

omit [T2Space M] in
/-- **The pairing of one-forms** as an integral in a chart. -/
theorem integral_inner_toForm {n : ℕ} {A : BifoldAtlas n I M (∅ : Set M)} (g : BifoldMetric A)
    (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A}
    {B a b : FrameOneForm A} (hB : P.IsConnection B) (ha : P.IsOneForm a) (hb : P.IsOneForm b)
    {i : A.Index} {K : Set (Coord n)} (hK : IsCompact K) (hKi : K ⊆ A.domain i)
    (h0 : ∀ j y, y ∈ A.domain j → A.chart j y ∉ A.chart i '' K → b j y = 0) :
    ∫ p, ⟪toForm (I := I) g ho hA a p, toForm (I := I) g ho hA b p⟫
        ∂(frameCover (I := I) g ho hA).toMetricFrame.volume =
      (∫ x in K, InstantonWeb.Perturbation.innerDensity g i a b x) / 4 := by
  set T := (frameCover (I := I) g ho hA).toMetricFrame
  set φ : M → ℝ := fun p => ⟪toForm (I := I) g ho hA a p, toForm (I := I) g ho hA b p⟫
  have hφ : Continuous φ := ((isSmooth_toForm g ho hA hB ha).contMDiff_inner
    (isSmooth_toForm g ho hA hB hb)).continuous
  have hφ0 (p : M) (hp : p ∉ A.chart i '' K) : φ p = 0 := by
    have h1 : toForm (I := I) g ho hA b p = 0 := by
      have hx := inv_spec (mem_baseChart (I := I) g ho hA p)
      ext j : 1
      show spinCLM (formValue b (baseChart (I := I) g ho hA p) p _) = 0
      rw [formValue_apply, h0 _ _ hx.1 (by rwa [hx.2])]
      simp
    simp only [φ, h1, inner_zero_right]
  have hD := (A.isOpen_domain i).measurableSet
  have hdet : ContinuousOn (fun x => Real.sqrt (g.gram i x).det) (A.domain i) :=
    Real.continuous_sqrt.comp_continuousOn (continuous_id.matrix_det.comp_continuousOn
      (continuousOn_pi.2 fun μ => continuousOn_pi.2 fun ν =>
        (g.contDiffOn_gram i μ ν).continuousOn))
  have hm : AEMeasurable (A.chart i) ((volume.restrict (A.domain i)).withDensity fun x =>
      ENNReal.ofReal (Real.sqrt (g.gram i x).det)) :=
    ((A.continuousOn_chart i).aemeasurable hD).mono_ac (withDensity_absolutelyContinuous _ _)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := A.chart i '' A.domain i)
    fun p hp => hφ0 p fun h => hp (image_mono hKi h), ← map_withDensity_chart g ho hA i,
    integral_map hm hφ.aestronglyMeasurable, integral_withDensity_eq_integral_toReal_smul₀
      (hdet.aemeasurable hD).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD hKi fun x hx => ?_, ← integral_div]
  · refine setIntegral_congr_fun hK.measurableSet fun x hx => ?_
    simp only [φ, inner_toForm g ho hA hB ha hb (hKi hx), InstantonWeb.Perturbation.innerDensity,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _), smul_eq_mul, mul_div_assoc]
  · rw [hφ0 (A.chart i x) fun h => hx.2 ?_, smul_zero]
    obtain ⟨y, hy, e⟩ := h
    exact injOn_chart (hA i) (fun x hx => isFree_of_mem_domain hx) (hKi hy) hx.1 e ▸ hy

variable {A : BifoldAtlas 3 I M (∅ : Set M)} (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A} {B : FrameOneForm A} {U w : Set M}
  (π : InstantonWeb.Perturbation A U w) (L : SpinLift P (U \ (∅ ∪ w)))

/-- A slice term with the function of a perturbation has the gradient of it, up to the factor of the
two products. -/
theorem isTermOf_smul (hB : P.IsConnection B)
    {S : SliceTerm (quaternionBundle (I := I) g ho hA hB)}
    (hS : ∀ a, (quaternionBundle (I := I) g ho hA hB).IsConnection a →
      S.function a = π.eval L (B + ofForm (I := I) g ho hA P a)) :
    IsTermOf g ho hA π L hB ((1 / 4 : ℝ) • S) := fun B' hB' => by
  have hd := isOneForm_sub hB' hB
  have ha := isConnection_toForm (I := I) g ho hA hB hd
  set a := toForm (I := I) g ho hA (B' - B)
  set σ := ((1 / 4 : ℝ) • S).toFun a
  have hσ : (quaternionBundle (I := I) g ho hA hB).IsConnection σ :=
    ((1 / 4 : ℝ) • S).isConnection ha
  have hν := isOneForm_ofForm g ho hA hB hσ.1
  have hσν : toForm (I := I) g ho hA (ofForm (I := I) g ho hA P σ) = σ :=
    toForm_ofForm g ho hA P hσ.2
  refine hσν.symm.trans (congrArg (toForm (I := I) g ho hA)
    (gradient_eq_of_isGradient (π := π) (L := L) (B := B') (g := g)
      ⟨hν, fun i K hK hKr _ b hb h0 => ?_⟩).symm)
  have hc := isConnection_toForm (I := I) g ho hA hB hb
  have h1 := S.hasDerivAt_function 0 (ha.line hc)
  have h2 (s : ℝ) : S.function (a + s • toForm (I := I) g ho hA b) = π.eval L (B' + s • b) := by
    rw [hS _ ((ha.line hc).isConnection s), ← toForm_smul, ← toForm_add,
      ofForm_toForm g ho hA hB (isOneForm_add hd (isOneForm_smul s hb)), ← add_assoc,
      add_sub_cancel]
  simp only [h2] at h1
  refine h1.congr_deriv ?_
  have h3 := integral_inner_toForm (I := I) g ho hA hB hν hb hK (fun x hx => (hKr x hx).1) h0
  have h4 (p : M) : deriv (fun s : ℝ => (a + s • toForm (I := I) g ho hA b) p) 0 =
      toForm (I := I) g ho hA b p := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const
      (toForm (I := I) g ho hA b p)).const_add (a p)).deriv
  have h5 (p : M) : ⟪σ p, toForm (I := I) g ho hA b p⟫ =
      1 / 4 * ⟪S.toFun a p, toForm (I := I) g ho hA b p⟫ := real_inner_smul_left _ _ _
  simp only [hσν, h5, integral_const_mul] at h3
  simp only [h4, zero_smul, add_zero]
  linarith

/-- **The gradient of a perturbation** is that of a smooth slice term.  Its majorant does not depend
on the values in a set which the solid tori avoid. -/
theorem exists_isSmoothTerm (hB : P.IsConnection B) :
    ∃ S : SliceTerm (quaternionBundle (I := I) g ho hA hB),
      (S.IsSmoothTerm ∧ ∀ K, AllAvoid π K → DependsOn S.majorant.toFun Kᶜ) ∧
        IsTermOf g ho hA π L hB S :=
  let ⟨_, hSs, hS⟩ := exists_sliceTerm_eval (I := I) g ho hA hB L π
  ⟨_, ⟨SliceTerm.isSmoothTerm_ofField (hSs.1.smul _), fun K hK _ _ hf =>
    congrArg (((1 + ‖(1 / 4 : ℝ)‖₊ : ℝ≥0) : ℝ≥0∞) • ·) (hSs.2 K hK hf)⟩,
      isTermOf_smul g ho hA π L hB hS⟩

theorem exists_isTermOf (hB : P.IsConnection B) :
    ∃ S : SliceTerm (quaternionBundle (I := I) g ho hA hB), IsTermOf g ho hA π L hB S :=
  (exists_isSmoothTerm g ho hA π L hB).imp fun _ h => h.2

/-- **The derivative of a perturbation** is the product with its gradient. -/
theorem hasDerivAt_eval_line {B' b : FrameOneForm A} (hB : P.IsConnection B)
    (hB' : P.IsConnection B') (hb : P.IsOneForm b) : HasDerivAt (fun s : ℝ => π.eval L (B' + s • b))
      (4 * ∫ p, ⟪toForm (I := I) g ho hA (π.gradient g L B') p, toForm (I := I) g ho hA b p⟫
        ∂(frameCover (I := I) g ho hA).toMetricFrame.volume) 0 := by
  obtain ⟨S, -, hS⟩ := exists_sliceTerm_eval (I := I) g ho hA hB L π
  have ha := isConnection_toForm (I := I) g ho hA hB (isOneForm_sub hB' hB)
  have hc := isConnection_toForm (I := I) g ho hA hB hb
  have h1 := S.hasDerivAt_function 0 (ha.line hc)
  have h2 (s : ℝ) : S.function (toForm (I := I) g ho hA (B' - B) + s • toForm (I := I) g ho hA b) =
      π.eval L (B' + s • b) := by
    rw [hS _ ((ha.line hc).isConnection s), ← toForm_smul, ← toForm_add, ofForm_toForm g ho hA hB
      (isOneForm_add (isOneForm_sub hB' hB) (isOneForm_smul s hb)), ← add_assoc, add_sub_cancel]
  simp only [h2] at h1
  refine h1.congr_deriv ?_
  rw [← isTermOf_smul g ho hA π L hB hS B' hB', ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  have h3 : deriv (fun s : ℝ => (toForm (I := I) g ho hA (B' - B) +
      s • toForm (I := I) g ho hA b) p) 0 = toForm (I := I) g ho hA b p := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const
      (toForm (I := I) g ho hA b p)).const_add (toForm (I := I) g ho hA (B' - B) p)).deriv
  show ⟪S.toFun _ p, _⟫ = 4 * ⟪(1 / 4 : ℝ) • S.toFun _ p, _⟫
  rw [h3, real_inner_smul_left, zero_smul, add_zero]
  ring

end FurtherProofs.InstantonKnot.Official
