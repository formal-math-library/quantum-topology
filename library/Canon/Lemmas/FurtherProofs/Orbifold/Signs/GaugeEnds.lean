/-
Gauge transformations over an orbifold which do not depend on the time far out are symmetries of the
ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ConjugateSymbol
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SquareSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.AttachedTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.CarriedPieces
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LabelAction
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.MetricClasses

/-!
# Gauge transformations over orbifolds which are constant far out

Let a gauge transformation of a four-orbifold be equal to gauge transformations of the slices far
out on the ends.  It acts on the one-forms, and carries operators of first order with given limits
at the ends to such operators, because the principal part only changes by a term of order zero.  So
it is a symmetry of the classes of operators with given limits, for each metric.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.isEndSymmetry`: **the symmetry**.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal BoundedContinuousFunction
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (approximable)
open FurtherProofs.InstantonKnot (BorderFunction ImaginaryForm IsEndSymmetry IsMultiple bracketMap
  comp_comp_mem_endClass conjugate conjugate_congr continuous_bracketMap continuous_metricSymbol
  core endClass imaginaryPart metricSymbol metricSymbol_conjugate norm_bracketMap_le
  norm_conjugate_apply toForm toForm_bracketMap toForm_conjugate)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

namespace QuaternionBundle

/-- The derivatives of the conjugation with a gauge transformation. -/
private def conjugateDeriv (g : F.gaugeGroup) (x : M) :
    ImaginaryForm 4 →L[ℝ] PiLp 2 fun _ : Fin 4 => ImaginaryForm 4 :=
  bracketMap (fun i => F.deriv i g.1 x * (g.1 x)⁻¹) (conjugate g.1 x)

/-- **The covariant derivatives of a conjugate.** -/
private theorem gradient_conjugate (g : F.gaugeGroup) {w : M → ImaginaryForm 4}
    (hw : F.imaginaryForms.IsSmooth w) (x : M) :
    F.imaginaryForms.gradient (fun y => conjugate g.1 y (w y)) x =
      WithLp.toLp 2 (fun i => conjugate g.1 x (F.imaginaryForms.gradient w x i)) +
        conjugateDeriv g x (w x) := by
  have h1 : F.forms.IsSmooth fun y => toForm (w y) := isParallel_toForm.isSmooth hw
  have h0 : F.imaginaryForms.IsSmooth fun y => conjugate g.1 y (w y) :=
    isParallel_imaginaryPart.isSmooth (isSmooth_twistForm g.2 h1)
  refine PiLp.ext fun i => toForm.injective <| PiLp.ext fun j => ?_
  have h2 : F.forms.deriv i (fun y => toForm (conjugate g.1 y (w y))) x =
      toForm (F.imaginaryForms.deriv i (fun y => conjugate g.1 y (w y)) x) :=
    isParallel_toForm.deriv (h0.isDiffAt x) i
  have h3 : F.forms.deriv i (fun y => toForm (w y)) x = toForm (F.imaginaryForms.deriv i w x) :=
    isParallel_toForm.deriv (hw.isDiffAt x) i
  have h4 := forms_deriv_twistForm g.2 (h1.isDiffAt x) i j
  simp only [toForm_conjugate] at h2
  rw [h2, h3] at h4
  rw [PiLp.add_apply, map_add, PiLp.add_apply, conjugateDeriv, toForm_bracketMap, toForm_conjugate,
    toForm_conjugate]
  exact h4

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

private theorem memLp_conjugateDeriv (g : F.boundedGaugeGroup) :
    MemLp (conjugateDeriv g.1) ∞ T.volume := by
  obtain ⟨C, hC⟩ := g.2
  borelize ℍ[ℝ]
  have h2 : StronglyMeasurable fun x => fun i => F.deriv i g.1.1 x * (g.1.1 x)⁻¹ :=
    (measurable_pi_iff.2 fun i => ((g.1.2.1.stronglyMeasurable_deriv i).mul
      (inv_mem_gaugeGroup g.1.2).1.stronglyMeasurable).measurable).stronglyMeasurable
  have h3 := continuous_bracketMap.comp_aestronglyMeasurable
    (h2.aestronglyMeasurable.prodMk (memLp_top_conjugate g.1.2).1)
  have h4 (x : M) : ‖conjugateDeriv g.1 x‖ ≤ √(4 : ℕ) * (2 * C) :=
    norm_bracketMap_le (fun i => by
      rw [norm_mul, norm_inv, g.1.2.2, inv_one, mul_one]
      exact hC x i) (norm_conjugate_apply (g.1.2.2 x))
  exact memLp_top_of_bound (E := ImaginaryForm 4 →L[ℝ] PiLp 2 fun _ : Fin 4 => ImaginaryForm 4) h3 _
    (ae_of_all _ h4)

variable [T2Space M]

/-- **The principal part at a conjugate** is the conjugate up to a term of order zero. -/
private theorem exists_metricOperator_conjugateJets (g : F.boundedGaugeGroup) (G : T.Metric) :
    ∃ B : Lp (ImaginaryForm 4) 2 T.volume →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume, ∀ K,
      F.metricOperator G (conjugateJets g K) =
        conjugateLp g.1 (F.metricOperator G K) +
          B (F.imaginaryForms.jetValue K) := by
  let B := fieldMulL T.volume _ (G.memLp continuous_metricSymbol T.volume) ∘L
    fieldMulL T.volume _ (memLp_conjugateDeriv g)
  refine ⟨B, MetricBundle.jets_induction (isClosed_eq ?_ ?_) fun K w _ hK => Lp.ext ?_⟩
  · exact (F.metricOperator G).continuous.comp (conjugateJets g).continuous
  · exact ((conjugateLp g.1).continuous.comp (F.metricOperator G).continuous).add
      (B.continuous.comp F.imaginaryForms.jetValue.continuous)
  have h1 : F.imaginaryForms.jetGradient (conjugateJets g K) =ᵐ[T.volume]
      F.imaginaryForms.gradient fun x => conjugate g.1.1 x (w x) :=
    (isJet_conjugateJets g hK).snd_ae_eq
  have h2 : F.imaginaryForms.jetGradient K =ᵐ[T.volume] F.imaginaryForms.gradient w := hK.snd_ae_eq
  have h3 : F.imaginaryForms.jetValue K =ᵐ[T.volume] w := hK.fst_ae_eq
  filter_upwards [h1, h2, h3, coeFn_fieldMulL (G.memLp continuous_metricSymbol T.volume)
      (F.imaginaryForms.jetGradient (conjugateJets g K)),
    coeFn_conjugateLp g.1 (F.metricOperator G K),
    coeFn_fieldMulL (G.memLp continuous_metricSymbol T.volume) (F.imaginaryForms.jetGradient K),
    coeFn_fieldMulL (memLp_conjugateDeriv g) (F.imaginaryForms.jetValue K),
    coeFn_fieldMulL (G.memLp continuous_metricSymbol T.volume)
      (fieldMulL T.volume _ (memLp_conjugateDeriv g) (F.imaginaryForms.jetValue K)),
    Lp.coeFn_add (conjugateLp g.1 (F.metricOperator G K))
      (B (F.imaginaryForms.jetValue K))] with x h1 h2 h3 h4 h5 h6 h7 h8 h9
  refine h4.trans (Eq.trans ?_ h9.symm)
  have h10 : B (F.imaginaryForms.jetValue K) x =
      metricSymbol (G.toFun x) (conjugateDeriv g.1 x (w x)) := h8.trans (by rw [h7, h3])
  have h11 : F.metricOperator G K x =
      metricSymbol (G.toFun x) (F.imaginaryForms.gradient w x) := h6.trans (by rw [h2])
  rw [h1, gradient_conjugate g.1 hK.isSmooth, map_add, metricSymbol_conjugate, Pi.add_apply, h5,
    h10, h11]

/-- The conjugate of the principal part is the principal part up to a term of order zero. -/
private theorem exists_conjugate_sub_eq (g : F.boundedGaugeGroup) (G : T.Metric) :
    ∃ B : Lp (ImaginaryForm 4) 2 T.volume →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume,
      (conjugateLp g.1).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        F.metricOperator G ∘L (conjugateJets g).symm.toContinuousLinearMap -
          F.metricOperator G = B ∘L F.imaginaryForms.jetValue := by
  obtain ⟨B, hB⟩ := exists_metricOperator_conjugateJets g G
  refine ⟨-B ∘L (conjugateLp g.1).symm.toContinuousLinearEquiv.toContinuousLinearMap,
    ContinuousLinearMap.ext fun K => ?_⟩
  obtain ⟨K, rfl⟩ := (conjugateJets g).surjective K
  have h1 : (conjugateLp g.1).symm (F.imaginaryForms.jetValue (conjugateJets g K)) =
      F.imaginaryForms.jetValue K := by
    rw [jetValue_conjugateJets]
    exact (conjugateLp g.1).symm_apply_apply _
  have h2 : (conjugateJets g).symm (conjugateJets g K) = K := (conjugateJets g).symm_apply_apply K
  show conjugateLp g.1 (F.metricOperator G ((conjugateJets g).symm
    (conjugateJets g K))) - F.metricOperator G (conjugateJets g K) =
      -B ((conjugateLp g.1).symm (F.imaginaryForms.jetValue (conjugateJets g K)))
  rw [h1, h2, hB, sub_add_cancel_left]

private theorem coeFn_jetValue_conjugateJets (g : F.boundedGaugeGroup)
    (K : F.imaginaryForms.jets) : F.imaginaryForms.jetValue (conjugateJets g K) =ᵐ[T.volume]
      fun x => conjugate g.1.1 x (F.imaginaryForms.jetValue K x) := by
  rw [jetValue_conjugateJets]
  exact coeFn_conjugateLp g.1 _

namespace Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Fintype κ]
  {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε) {v : ∀ k, (N k).UnitForm}

omit [Fintype κ] in
/-- The cuts of the ends are carried along. -/
private theorem eventually_isCarried (g : F.boundedGaugeGroup) (s : ∀ k, (N k).bundle.gaugeGroup)
    {R : ℝ} (hg : ∀ k t y, R < ε k * t → g.1.1 ((W.endAt k).map (t, y)) = (s k).1 y) (k : κ) :
    ∀ᶠ r in atTop, (W.pieces k r).IsCarried (W.pieces k r) (conjugateJets g)
      (conjugateLp g.1).toContinuousLinearEquiv
      ((conjugateJets g).prodCongr ((N k).conjugateJets (s k)))
      ((conjugateLp g.1).toContinuousLinearEquiv.prodCongr ((N k).conjugateLp (s k))) := by
  have := OrbifoldSpace.sigmaCompactSpace_quotient I M
  have h1 (p : ℝ × (N k).Slice) (hp : R < ε k * p.1) :
      conjugate g.1.1 ((W.endAt k).map p) = conjugate (s k).1 p.2 :=
    conjugate_congr (hg k p.1 p.2 hp)
  exact W.isEndSystem.eventually_isCarried (Φ := fun k => (W.toEnd k).toEnd) (k := k)
    (F' := (N k).bundle.cylinder.imaginaryForms)
    (fun c => ((N k).bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _)
    ((W.endAt k).isIdentification.forms.restrict _ _)
    (a := conjugateJets g) (b := (conjugateLp g.1).toContinuousLinearEquiv)
    (a₀ := (N k).conjugateJets (s k)) (b₀ := (N k).conjugateLp (s k))
    (A := conjugate g.1.1) (B := conjugate g.1.1) (A₀ := conjugate (s k).1)
    (B₀ := conjugate (s k).1) (coeFn_jetValue_conjugateJets g) (coeFn_conjugateLp g.1)
    (SliceDatum.coeFn_jetValue_conjugateJets (s k)) (SliceDatum.coeFn_conjugateLp (s k)) h1 h1

/-- Terms of order zero are limits of operators of finite rank off the ends. -/
private theorem comp_core_mem {L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    {B : Lp (ImaginaryForm 4) 2 T.volume →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    (hL : L = B ∘L F.imaginaryForms.jetValue) (r : Ioi (0 : ℝ)) : L ∘L core W.pieces r ∈
      approximable F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume) := by
  subst hL
  exact W.isEndSystem.comp_core_mem (Φ := fun k => (W.toEnd k).toEnd)
    (F' := fun k => (N k).bundle.cylinder.imaginaryForms)
    (fun k c => ((N k).bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _)
    (fun k => (W.endAt k).isIdentification.forms.restrict _ _) B r

/-- The operators with given limits are carried along. -/
private theorem conjugate_mem (g : F.boundedGaugeGroup) (s : ∀ k, (N k).bundle.gaugeGroup)
    {R : ℝ} (hg : ∀ k t y, R < ε k * t → g.1.1 ((W.endAt k).map (t, y)) = (s k).1 y)
    {D : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    {B : Lp (ImaginaryForm 4) 2 T.volume →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    (hB : (conjugateLp g.1).toContinuousLinearEquiv.toContinuousLinearMap ∘L D ∘L
      (conjugateJets g).symm.toContinuousLinearMap - D = B ∘L F.imaginaryForms.jetValue)
    {x : ∀ k, SliceDatum.Label (v k)}
    {L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    (hL : L ∈ endClass atTop W.pieces D fun k => (N k).line (.const ℝ (x k).term)) :
    (conjugateLp g.1).toContinuousLinearEquiv.toContinuousLinearMap ∘L L ∘L
      (conjugateJets g).symm.toContinuousLinearMap ∈ endClass atTop W.pieces D fun k =>
        (N k).line (.const ℝ (SliceDatum.Label.term (s k • x k))) := by
  have h1 := comp_comp_mem_endClass hL (W.eventually_isCarried g s hg)
    (.of_forall (W.comp_core_mem hB))
  have h2 : (fun k => (N k).line (.const ℝ (SliceDatum.Label.term (s k • x k)))) = fun k => _ :=
    funext fun k => SliceDatum.Label.line_smul (s k) (x k)
  rw [h2]
  exact h1

variable {G : T.Metric}
  {σ₀ : ∀ k, SliceDatum.Label (v k) → SliceDatum.Label (v k) →
    BorderFunction (N k).bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 (N k).frame.cylinder.volume)}
  {χ : (∀ k, SliceDatum.Label (v k)) → ∀ k, SliceDatum.Label (v k) → ℤ}

/-- **Gauge transformations which are constant far out** are symmetries. -/
theorem isEndSymmetry (g : F.boundedGaugeGroup) (s : ∀ k, (N k).bundle.gaugeGroup)
    (hg : ∃ R, ∀ k t y, R < ε k * t → g.1.1 ((W.endAt k).map (t, y)) = (s k).1 y)
    (hσ₀ : ∀ k (t t' : SliceDatum.Label (v k)), IsMultiple 1 ((N k).lines (ε k) t.term t'.term)
      (σ₀ k t t') ((σ₀ k (s k • t) (s k • t')).carried ((N k).conjugateJets (s k)).symm
        ((N k).conjugateLp (s k)).symm))
    (hχ : ∀ (x : ∀ k, SliceDatum.Label (v k)) k t, χ (fun k => s k • x k) k (s k • t) = χ x k t) :
    IsEndSymmetry atTop W.pieces (fun x => W.labelClass x G)
      (fun k t t' => (N k).lines (ε k) t.term t'.term) σ₀ χ (conjugateJets g)
      (conjugateLp g.1).toContinuousLinearEquiv (fun k => (N k).conjugateJets (s k))
      (fun k => (N k).conjugateLp (s k)) fun k t => s k • t where
  isCarried k := hg.elim fun _ hg => W.eventually_isCarried g s hg k
  mem {x L} hL := by
    obtain ⟨R, hg⟩ := hg
    exact (exists_conjugate_sub_eq g G).elim fun B hB => W.conjugate_mem g s hg hB hL
  mem_cylinder hK := SliceDatum.Label.conjugate_mem_lines _ hK
  isMultiple := hσ₀
  changeSign := hχ

end Ends

end QuaternionBundle

end FurtherProofs.Orbifold
