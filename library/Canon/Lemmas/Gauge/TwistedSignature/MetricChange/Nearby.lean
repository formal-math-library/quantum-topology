/-
Nearby metrics on a segment give nearby twisted operators.
-/
import Canon.Lemmas.Analysis.DiracSystem.Perturbation
import Canon.Lemmas.Gauge.TwistedSignature.MetricChange.Norm
import Canon.Lemmas.Gauge.TwistedSignature.SectionRealisation
import Canon.Lemmas.Manifold.SegmentMetric
import Canon.Lemmas.SpectralFlow.RegularNearby

/-!
# Twisted operators along a segment of metrics

The pairs of forms in the domains of two metrics are the same. Along a segment of metrics the
identification is nearly an isometry for nearby metrics and nearly intertwines the operators of
`s • Φ`, uniformly for `s` in the unit interval, relative to the graph norm.

## Main definitions

* `Gauge.pairTransfer`: the identification.

## Main results

* `Gauge.eventually_isNearIsometry_pairTransfer`: nearby metrics give nearly equal norms.
* `Gauge.eventually_norm_pairOp_sub_le`: and nearly equal operators.
-/

open Module Set Filter MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  (g g' gA gB : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x))
  (o : Manifold.Orientation (𝓡 3) M)
  (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The pairs in the domains of two metrics are the same. -/
theorem range_pairEmbed_eq :
    LinearMap.range (pairEmbed g o W) = LinearMap.range (pairEmbed g' o W) := by
  ext p
  rw [range_pairEmbed, range_pairEmbed, mem_twistedPairs_iff, mem_twistedPairs_iff]

/-- The identification of the sections of pairs of two metrics. -/
def pairTransfer : (pairCharts g o W).SmoothSection ≃ₗ[ℝ] (pairCharts g' o W).SmoothSection :=
  (LinearEquiv.ofInjective (pairEmbed g o W) pairEmbed_injective).trans
    ((LinearEquiv.ofEq _ _ (range_pairEmbed_eq g g' o W)).trans
      (LinearEquiv.ofInjective (pairEmbed g' o W) pairEmbed_injective).symm)

variable {g g' o W}

/-- The identification keeps the pair of forms. -/
theorem pairEmbed_pairTransfer (p : (pairCharts g o W).SmoothSection) :
    pairEmbed g' o W (pairTransfer g g' o W p) = pairEmbed g o W p :=
  congrArg Subtype.val
    ((LinearEquiv.ofInjective (pairEmbed g' o W) pairEmbed_injective).apply_symm_apply _)

/-- The identification keeps the family of values. -/
theorem coe_pairTransfer (p : (pairCharts g o W).SmoothSection) :
    (pairTransfer g g' o W p).1 = p.1 :=
  funext fun x => Prod.ext (congrFun (congrArg Prod.fst (pairEmbed_pairTransfer p)) x)
    (congrFun (congrArg Prod.snd (pairEmbed_pairTransfer p)) x)

/-- The inverse identification keeps the pair of forms. -/
theorem pairEmbed_pairTransfer_symm (p : (pairCharts g' o W).SmoothSection) :
    pairEmbed g o W ((pairTransfer g g' o W).symm p) = pairEmbed g' o W p := by
  conv_rhs => rw [← (pairTransfer g g' o W).apply_symm_apply p, pairEmbed_pairTransfer]

omit [FiniteDimensional ℝ W] in
/-- The reading of a section is that of its pair of forms. -/
theorem frameReading_pairEmbed (c : M) (p : (pairCharts g o W).SmoothSection) :
    frameReading g o c (pairEmbed g o W p) = (pairCharts g o W).reading c p.1 :=
  rfl

/-- **The operator of a multiple of the form, in a chart.** -/
theorem frameReading_twistedSignature_smul
    {Φ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}
    (hΦ : Manifold.IsSmoothForm (𝓡 3) Φ) (s : ℝ) (c : M) (p : twistedPairs g o W)
    {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ (extChartAt (𝓡 3) c).target) :
    frameReading g o c (twistedSignature (s • Φ) g o p) z =
      (∑ i, chartSymbol W (chartTriple g o c) i z (fderiv ℝ (frameReading g o c p.1) z
        (EuclideanSpace.basisFun (Fin 3) ℝ i))) +
        (chartZeroOrder g c (0 : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W))
            (chartTriple g o c) z +
          s • coefficientSymbol (frameValues g o Φ c z)) (frameReading g o c p.1 z) := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨q, rfl⟩ := range_pairEmbed.ge hp
  have h : pairOp g o (s • Φ) = pairOp g o 0 + s • (pairOp g o Φ - pairOp g o 0) := by
    have h' := pairOp_add_smul (g := g) (o := o) Manifold.isSmoothForm_zero hΦ s
    rwa [zero_add] at h'
  refine (congrArg (fun r => frameReading g o c r z)
    (pairEmbed_pairOp (hΦ.const_smul s) q).symm).trans ?_
  dsimp only
  rw [h, LinearMap.add_apply, LinearMap.smul_apply,
    map_add, map_smul, map_add, map_smul, Pi.add_apply, Pi.smul_apply, _root_.add_apply,
    _root_.smul_apply]
  simp only [frameReading_pairEmbed]
  rw [reading_pairOp Manifold.isSmoothForm_zero c q hz, reading_pairOp_sub hΦ c q hz]
  exact add_assoc _ _ _

variable (o) (g)

/-- The matrix of the metrics on the segment from `gA` to `gB`, in a frame of `g`, continued to
all parameters. -/
def segmentGram (c : M) (p : ℝ × EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 - p.1) • chartGram g gA o c p.2 + p.1 • chartGram g gB o c p.2

/-- The parameters and points where the continued matrix is not degenerate. -/
def segmentDomain (c : M) : Set (ℝ × EuclideanSpace ℝ (Fin 3)) :=
  (univ ×ˢ (extChartAt (𝓡 3) c).target) ∩
    (fun p => (segmentGram g gA gB o c p).det) ⁻¹' Ioi 0

variable {g o gA gB}

/-- The continued matrix is smooth. -/
theorem contDiffOn_segmentGram (c : M) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun p => segmentGram g gA gB o c p i j)
      (univ ×ˢ (extChartAt (𝓡 3) c).target) := by
  have h : ∀ h', ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
      chartGram g h' o c p.2 i j) (univ ×ˢ (extChartAt (𝓡 3) c).target) := fun h' =>
    (contDiffOn_chartGram (g := g) (g' := h') (o := o) c i j).comp contDiff_snd.contDiffOn
      fun p hp => hp.2
  exact ((contDiff_const.sub contDiff_fst).contDiffOn.mul (h gA)).add
    (contDiff_fst.contDiffOn.mul (h gB))

/-- The domain of the continued matrix is open. -/
theorem isOpen_segmentDomain (c : M) : IsOpen (segmentDomain g gA gB o c) := by
  refine ContinuousOn.isOpen_inter_preimage ?_
    (isOpen_univ.prod (isOpen_extChartAt_target (I := 𝓡 3) c)) isOpen_Ioi
  have h := fun i j => (contDiffOn_segmentGram (g := g) (gA := gA) (gB := gB) (o := o) c i
    j).continuousOn
  simp only [Matrix.det_fin_three]
  fun_prop

/-- On the segment the continued matrix is that of the metric. -/
theorem segmentGram_eq (c : M) (u : Icc (0 : ℝ) 1) (z : EuclideanSpace ℝ (Fin 3)) :
    segmentGram g gA gB o c ((u : ℝ), z) =
      chartGram g (Manifold.segmentMetric gA gB u) o c z := by
  ext i j
  rfl

/-- The segment lies in the domain. -/
theorem mem_segmentDomain {c : M} (u : Icc (0 : ℝ) 1) {z : EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ (extChartAt (𝓡 3) c).target) :
    ((u : ℝ), z) ∈ segmentDomain g gA gB o c :=
  ⟨⟨mem_univ _, hz⟩, by
    rw [mem_preimage, segmentGram_eq]
    exact chartGram_det_pos hz⟩

/-- The coefficient of a derivative along the segment of metrics. -/
def segmentSymbol (c : M) (i : Fin 3) (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    PiLp 2 (fun _ : Fin 4 => W) →L[ℝ] PiLp 2 (fun _ : Fin 4 => W) :=
  changedSymbol (segmentGram g gA gB o c p) (chartSymbol W (chartTriple g o c) i p.2)

/-- The term of order zero along the segment of metrics, for the multiple `s • Φ`. -/
def segmentZeroOrder (Φ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)) (c : M)
    (s : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    PiLp 2 (fun _ : Fin 4 => W) →L[ℝ] PiLp 2 (fun _ : Fin 4 => W) :=
  changedZeroOrder (fun i => EuclideanSpace.basisFun (Fin 3) ℝ i)
      (fun y => segmentGram g gA gB o c (p.1, y))
      (fun i => chartSymbol W (chartTriple g o c) i p.2)
      (chartZeroOrder g c (0 : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W))
        (chartTriple g o c) p.2) p.2 +
    s • changedSymbol (segmentGram g gA gB o c p) (coefficientSymbol (frameValues g o Φ c p.2))

variable {Φ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}

omit [FiniteDimensional ℝ W] in
/-- The coefficients of the derivatives are continuous on the domain. -/
theorem continuousOn_segmentSymbol (c : M) (i : Fin 3) :
    ContinuousOn (segmentSymbol (W := W) (g := g) (gA := gA) (gB := gB) (o := o) c i)
      (segmentDomain g gA gB o c) :=
  continuousOn_changedSymbol (fun i j => (contDiffOn_segmentGram c i j).mono inter_subset_left)
    (fun _ hp => hp.2)
    ((contDiffOn_chartSymbol (W := W) (contDiffOn_chartTriple g o c) i).continuousOn.comp
      continuous_snd.continuousOn fun _ hp => hp.1.2)

/-- The term of order zero is continuous on the domain, in all three variables. -/
theorem continuousOn_segmentZeroOrder (hΦ : Manifold.IsSmoothForm (𝓡 3) Φ) (c : M) :
    ContinuousOn (fun q : ℝ × (ℝ × EuclideanSpace ℝ (Fin 3)) =>
        segmentZeroOrder (g := g) (gA := gA) (gB := gB) (o := o) Φ c q.1 q.2)
      (univ ×ˢ segmentDomain g gA gB o c) := by
  have hG : ∀ i j, ContDiffOn ℝ ∞ (fun p => segmentGram g gA gB o c p i j)
      (segmentDomain g gA gB o c) := fun i j =>
    (contDiffOn_segmentGram c i j).mono inter_subset_left
  have hd : ∀ p ∈ segmentDomain g gA gB o c, 0 < (segmentGram g gA gB o c p).det :=
    fun p hp => hp.2
  have hq : MapsTo Prod.snd (segmentDomain g gA gB o c) (extChartAt (𝓡 3) c).target :=
    fun p hp => hp.1.2
  have h1 := continuousOn_changedZeroOrder (W := W) hG hd
    (isOpen_segmentDomain (g := g) (gA := gA) (gB := gB) (o := o) c)
    (fun i => EuclideanSpace.basisFun (Fin 3) ℝ i)
    (a := fun i p => chartSymbol W (chartTriple g o c) i p.2)
    (fun i => (contDiffOn_chartSymbol (W := W) (contDiffOn_chartTriple g o c) i).continuousOn.comp
      continuous_snd.continuousOn hq)
    (b := fun p => chartZeroOrder g c
      (0 : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)) (chartTriple g o c) p.2)
    ((contDiffOn_chartZeroOrder (W := W) (g := g)
      (Φ := (0 : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)))
      (contDiffOn_chartTriple g o c) Manifold.isSmoothForm_zero).continuousOn.comp
      continuous_snd.continuousOn hq)
  have h2 := continuousOn_changedSymbol (W := W) hG hd
    (a := fun p => coefficientSymbol (frameValues g o Φ c p.2))
    ((contDiffOn_coefficientSymbol_frameValues (g := g) (o := o) hΦ c).continuousOn.comp
      continuous_snd.continuousOn hq)
  obtain ⟨f1, hf1⟩ : ∃ f : ℝ × EuclideanSpace ℝ (Fin 3) → _, (fun p =>
      changedZeroOrder (W := W) (fun i => EuclideanSpace.basisFun (Fin 3) ℝ i)
        (fun y => segmentGram g gA gB o c (p.1, y))
        (fun i => chartSymbol W (chartTriple g o c) i p.2)
        (chartZeroOrder g c (0 : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W))
          (chartTriple g o c) p.2) p.2) = f := ⟨_, rfl⟩
  obtain ⟨f2, hf2⟩ : ∃ f : ℝ × EuclideanSpace ℝ (Fin 3) → _, (fun p =>
      changedSymbol (segmentGram g gA gB o c p)
        (coefficientSymbol (frameValues g o Φ c p.2))) = f := ⟨_, rfl⟩
  rw [hf1] at h1
  rw [hf2] at h2
  have e : (fun q : ℝ × (ℝ × EuclideanSpace ℝ (Fin 3)) =>
      segmentZeroOrder (g := g) (gA := gA) (gB := gB) (o := o) Φ c q.1 q.2) =
      fun q => f1 q.2 + q.1 • f2 q.2 := by
    funext q
    rw [segmentZeroOrder, ← congrFun hf1 q.2, ← congrFun hf2 q.2]
  rw [e]
  exact (h1.comp continuous_snd.continuousOn fun q hq => hq.2).add
    (continuous_fst.continuousOn.smul (h2.comp continuous_snd.continuousOn fun q hq => hq.2))

omit [FiniteDimensional ℝ W] in
/-- Continuous coefficients pulled back to two parameters in the unit interval. -/
theorem continuousOn_coefficients_comp {V V' : Type*} [TopologicalSpace V] [TopologicalSpace V']
    {fS : Fin 3 → ℝ × EuclideanSpace ℝ (Fin 3) → V}
    {fZ : ℝ → ℝ × EuclideanSpace ℝ (Fin 3) → V'}
    {D : Set (ℝ × EuclideanSpace ℝ (Fin 3))} {T : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : ∀ i, ContinuousOn (fS i) D)
    (hZ : ContinuousOn (fun q : ℝ × (ℝ × EuclideanSpace ℝ (Fin 3)) => fZ q.1 q.2) (univ ×ˢ D))
    (hD : ∀ u : Icc (0 : ℝ) 1, ∀ z ∈ T, ((u : ℝ), z) ∈ D) :
    ContinuousOn (fun q : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) × EuclideanSpace ℝ (Fin 3) =>
        ((fun i => fS i ((q.1.1 : ℝ), q.2)), fZ q.1.2 ((q.1.1 : ℝ), q.2))) (univ ×ˢ T) := by
  have hp : Continuous fun q : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) × EuclideanSpace ℝ (Fin 3) =>
      ((q.1.1 : ℝ), q.2) := by fun_prop
  exact (continuousOn_pi.2 fun i =>
    (hS i).comp hp.continuousOn fun q hq => hD q.1.1 q.2 hq.2).prodMk
    (hZ.comp ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
      hp).continuousOn fun q hq => ⟨mem_univ _, hD q.1.1 q.2 hq.2⟩)

/-- The coefficients are continuous in the metric, the multiple and the point. -/
theorem continuousOn_segmentCoefficients (hΦ : Manifold.IsSmoothForm (𝓡 3) Φ) (c : M) :
    ContinuousOn (fun q : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) × EuclideanSpace ℝ (Fin 3) =>
        ((fun i => segmentSymbol (W := W) (g := g) (gA := gA) (gB := gB) (o := o) c i
            ((q.1.1 : ℝ), q.2)),
          segmentZeroOrder (g := g) (gA := gA) (gB := gB) (o := o) Φ c q.1.2
            ((q.1.1 : ℝ), q.2)))
      (univ ×ˢ (extChartAt (𝓡 3) c).target) :=
  continuousOn_coefficients_comp (fun i => continuousOn_segmentSymbol c i)
    (continuousOn_segmentZeroOrder hΦ c) fun u _ hz => mem_segmentDomain u hz

omit [FiniteDimensional ℝ W] in
/-- The term of order zero of a sum with a multiple. -/
theorem changedZeroOrder_add_smul {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] (v : ι → E) (G : E → Matrix (Fin 3) (Fin 3) ℝ)
    (a : ι → PiLp 2 (fun _ : Fin 4 => W) →L[ℝ] PiLp 2 (fun _ : Fin 4 => W))
    (b b' : PiLp 2 (fun _ : Fin 4 => W) →L[ℝ] PiLp 2 (fun _ : Fin 4 => W)) (s : ℝ) (z : E) :
    changedZeroOrder v G a (b + s • b') z =
      changedZeroOrder v G a b z + s • changedSymbol (G z) b' := by
  simp only [changedZeroOrder, changedSymbol, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
    smul_add]
  abel

/-- **The transported operator of another metric, in a chart.** -/
theorem reading_pairTransfer_pairOp (h : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞
      (EuclideanSpace ℝ (Fin 3)) (fun x : M => TangentSpace (𝓡 3) x))
    (hΦ : Manifold.IsSmoothForm (𝓡 3) Φ) (c : M) (s : ℝ)
    (p : (pairCharts g o W).SmoothSection)
    {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ (extChartAt (𝓡 3) c).target) :
    (pairCharts g o W).reading c ((pairTransfer g h o W).symm
        (pairOp h o (s • Φ) (pairTransfer g h o W p))).1 z =
      (∑ i, changedSymbol (chartGram g h o c z) (chartSymbol W (chartTriple g o c) i z)
          (fderiv ℝ ((pairCharts g o W).reading c p.1) z
            (EuclideanSpace.basisFun (Fin 3) ℝ i))) +
        (changedZeroOrder (fun i => EuclideanSpace.basisFun (Fin 3) ℝ i) (chartGram g h o c)
            (fun i => chartSymbol W (chartTriple g o c) i z)
            (chartZeroOrder g c (0 : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W))
              (chartTriple g o c) z) z +
          s • changedSymbol (chartGram g h o c z) (coefficientSymbol (frameValues g o Φ c z)))
          ((pairCharts g o W).reading c p.1 z) := by
  have hp : pairEmbed g o W p ∈ twistedPairs g o W := range_pairEmbed.le ⟨p, rfl⟩
  have hp' : pairEmbed g o W p ∈ twistedPairs h o W :=
    range_pairEmbed.le ((range_pairEmbed_eq g h o W).le ⟨p, rfl⟩)
  have he : pairEmbed g o W ((pairTransfer g h o W).symm
      (pairOp h o (s • Φ) (pairTransfer g h o W p))) =
      twistedSignature (s • Φ) h o ⟨pairEmbed g o W p, hp'⟩ := by
    rw [pairEmbed_pairTransfer_symm, pairEmbed_pairOp (hΦ.const_smul s)]
    exact congrArg (twistedSignature (s • Φ) h o) (Subtype.ext (pairEmbed_pairTransfer p))
  rw [← changedZeroOrder_add_smul]
  obtain ⟨q, hq⟩ : ∃ q, (pairTransfer g h o W).symm
      (pairOp h o (s • Φ) (pairTransfer g h o W p)) = q := ⟨_, rfl⟩
  rw [hq] at he
  rw [hq, ← frameReading_pairEmbed, ← frameReading_pairEmbed, he]
  exact (frameReading_twistedSignature_metric_change
      (v := fun i => EuclideanSpace.basisFun (Fin 3) ℝ i)
      (a := fun i z => chartSymbol W (chartTriple g o c) i z)
      (b := fun z => chartZeroOrder g c
        (0 : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)) (chartTriple g o c) z +
        s • coefficientSymbol (frameValues g o Φ c z))
      (fun q y hy => frameReading_twistedSignature_smul hΦ s c q hy) hp hp' hz)

/-- The transported operator of a metric on the segment has the coefficients of the segment. -/
theorem reading_pairTransfer_pairOp_segment (hΦ : Manifold.IsSmoothForm (𝓡 3) Φ) (c : M)
    (u : Icc (0 : ℝ) 1) (s : ℝ) (p : (pairCharts g o W).SmoothSection)
    {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ (extChartAt (𝓡 3) c).target) :
    (pairCharts g o W).reading c ((pairTransfer g (Manifold.segmentMetric gA gB u) o W).symm
        (pairOp (Manifold.segmentMetric gA gB u) o (s • Φ)
          (pairTransfer g (Manifold.segmentMetric gA gB u) o W p))).1 z =
      (∑ i, segmentSymbol (g := g) (gA := gA) (gB := gB) (o := o) c i ((u : ℝ), z)
          (fderiv ℝ ((pairCharts g o W).reading c p.1) z
            (EuclideanSpace.basisFun (Fin 3) ℝ i))) +
        segmentZeroOrder (g := g) (gA := gA) (gB := gB) (o := o) Φ c s ((u : ℝ), z)
          ((pairCharts g o W).reading c p.1 z) := by
  have hG : (fun y => segmentGram g gA gB o c ((u : ℝ), y)) =
      chartGram g (Manifold.segmentMetric gA gB u) o c := funext (segmentGram_eq c u)
  rw [segmentZeroOrder]
  simp only [segmentSymbol]
  rw [hG, segmentGram_eq]
  have h := reading_pairTransfer_pairOp (Manifold.segmentMetric gA gB u) hΦ c s p hz
  with_reducible exact h

variable [T2Space M] [CompactSpace M] (gA gB) (o) (W)

/-- **Nearby metrics on the segment give nearly equal norms.** -/
theorem eventually_isNearIsometry_pairTransfer (u₀ : Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    letI := fun u : Icc (0 : ℝ) 1 =>
      (pairCharts (Manifold.segmentMetric gA gB u) o W).normedAddCommGroup volume
    letI := fun u : Icc (0 : ℝ) 1 =>
      (pairCharts (Manifold.segmentMetric gA gB u) o W).innerProductSpace volume
    ∀ᶠ u in 𝓝 u₀, SpectralFlow.IsNearIsometry (pairTransfer (Manifold.segmentMetric gA gB u₀)
      (Manifold.segmentMetric gA gB u) o W) ε := by
  set g := Manifold.segmentMetric gA gB u₀
  obtain ⟨η, hη⟩ : ∃ η, η = ε / (1 + ε) := ⟨_, rfl⟩
  have hη0 : 0 < η := hη ▸ div_pos hε (by linarith)
  have h1 : η * (1 + ε) = ε := by rw [hη]; field_simp
  have hev : ∀ c ∈ DiracSystem.SectionCharts.chartIndex (𝓡 3) M, ∀ᶠ u in 𝓝 u₀,
      ∀ z ∈ extChartAt (𝓡 3) c '' tsupport ((Manifold.chartPartition (𝓡 3) M).1 c),
        ‖innerChange W (chartGram g (Manifold.segmentMetric gA gB u) o c z) -
          innerChange W (chartGram g g o c z)‖ ≤ η := fun c _ => by
    have hK : IsCompact (extChartAt (𝓡 3) c '' tsupport
        ((Manifold.chartPartition (𝓡 3) M).1 c)) :=
      (isClosed_tsupport _).isCompact.image_of_continuousOn
        ((continuousOn_extChartAt (I := 𝓡 3) c).mono
          (DiracSystem.SectionCharts.tsupport_chartPartition c))
    have hKt : extChartAt (𝓡 3) c '' tsupport ((Manifold.chartPartition (𝓡 3) M).1 c) ⊆
        (extChartAt (𝓡 3) c).target := image_subset_iff.mpr fun x hx =>
      (extChartAt (𝓡 3) c).map_source (DiracSystem.SectionCharts.tsupport_chartPartition c hx)
    have hO : ContinuousOn (fun p => innerChange W (segmentGram g gA gB o c p))
        (segmentDomain g gA gB o c) := by
      have hG : ∀ i j, ContDiffOn ℝ ∞ (fun p => segmentGram g gA gB o c p i j)
          (segmentDomain g gA gB o c) := fun i j =>
        (contDiffOn_segmentGram c i j).mono inter_subset_left
      have hf := contDiffOn_changeFactor hG fun p hp => hp.2
      exact (contDiffOn_slotMap (fun i j => hf.mul (((hG _ _).mul (hG _ _)).sub
        ((hG _ _).mul (hG _ _)))) hf).continuousOn
    have hc : ContinuousOn (Function.uncurry fun (u : Icc (0 : ℝ) 1) z =>
        innerChange W (segmentGram g gA gB o c ((u : ℝ), z))) (univ ×ˢ (extChartAt (𝓡 3) c ''
          tsupport ((Manifold.chartPartition (𝓡 3) M).1 c))) :=
      hO.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousOn
        fun q hq => mem_segmentDomain q.1 (hKt hq.2)
    filter_upwards [DiracSystem.eventually_forall_norm_sub_le hK hc u₀ hη0] with u hu z hz
    have h := hu z hz
    rw [segmentGram_eq, segmentGram_eq] at h
    exact h
  filter_upwards [(eventually_all_finset _).mpr hev] with u hu p
  have h := abs_sectionInner_change_sub_le (g := g) (g' := Manifold.segmentMetric gA gB u) volume
    hu p (coe_pairTransfer p ▸ (pairTransfer g (Manifold.segmentMetric gA gB u) o W p).2)
  let _ := (pairCharts g o W).normedAddCommGroup volume
  let _ := (pairCharts g o W).innerProductSpace volume
  let _ := (pairCharts (Manifold.segmentMetric gA gB u) o W).normedAddCommGroup volume
  let _ := (pairCharts (Manifold.segmentMetric gA gB u) o W).innerProductSpace volume
  have e0 : (pairCharts g o W).sectionInner volume p.1 p.1 = ‖p‖ ^ 2 :=
    real_inner_self_eq_norm_sq p
  have e1 : (pairCharts (Manifold.segmentMetric gA gB u) o W).sectionInner volume p.1 p.1 =
      ‖pairTransfer g (Manifold.segmentMetric gA gB u) o W p‖ ^ 2 := by
    rw [← coe_pairTransfer (g' := Manifold.segmentMetric gA gB u) p]
    exact real_inner_self_eq_norm_sq (pairTransfer g (Manifold.segmentMetric gA gB u) o W p)
  rw [e0, e1, abs_sub_le_iff] at h
  obtain ⟨P, hP⟩ : ∃ P, ‖p‖ = P := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, ‖pairTransfer g (Manifold.segmentMetric gA gB u) o W p‖ = N := ⟨_, rfl⟩
  rw [hP, hN] at h
  have hP0 : 0 ≤ P := hP ▸ norm_nonneg p
  have hN0 : 0 ≤ N := hN ▸ norm_nonneg _
  have h2 : η * (1 + ε) * P ^ 2 = ε * P ^ 2 := by rw [h1]
  constructor
  · refine hN.trans_le (le_of_sq_le_sq ?_ (hP.symm ▸ mul_nonneg (by linarith) hP0))
    rw [hP]
    nlinarith [h.1, mul_nonneg (mul_nonneg hη0.le hε.le) (sq_nonneg P), sq_nonneg (ε * P),
      mul_nonneg hε.le (sq_nonneg P)]
  · refine hP.trans_le (le_of_sq_le_sq ?_ (hN.symm ▸ mul_nonneg (by linarith) hN0))
    rw [hN]
    nlinarith [mul_le_mul_of_nonneg_left h.2 (by linarith : 0 ≤ 1 + ε), sq_nonneg (ε * N),
      mul_nonneg hε.le (sq_nonneg N)]

variable {W o gA gB}

/-- **Nearby metrics on the segment give nearly equal operators**, uniformly in the multiple of
the coefficient form, relative to the graph norm. -/
theorem eventually_norm_pairOp_sub_le (hΦ : Φ ∈ skewCoefficients (𝓡 3) M W)
    (u₀ t₀ : Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    letI := (pairCharts (Manifold.segmentMetric gA gB u₀) o W).normedAddCommGroup volume
    letI := (pairCharts (Manifold.segmentMetric gA gB u₀) o W).innerProductSpace volume
    ∀ᶠ w : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 in 𝓝 (u₀, t₀),
      ∀ p : (pairCharts (Manifold.segmentMetric gA gB u₀) o W).SmoothSection,
        ‖(pairTransfer (Manifold.segmentMetric gA gB u₀) (Manifold.segmentMetric gA gB w.1)
            o W).symm (pairOp (Manifold.segmentMetric gA gB w.1) o ((w.2 : ℝ) • Φ)
              (pairTransfer (Manifold.segmentMetric gA gB u₀) (Manifold.segmentMetric gA gB w.1)
                o W p)) -
          pairOp (Manifold.segmentMetric gA gB u₀) o ((t₀ : ℝ) • Φ) p‖ ≤
        ε * (‖p‖ + ‖pairOp (Manifold.segmentMetric gA gB u₀) o ((t₀ : ℝ) • Φ) p‖) := by
  set g := Manifold.segmentMetric gA gB u₀
  let _ := (pairCharts g o W).normedAddCommGroup volume
  let _ := (pairCharts g o W).innerProductSpace volume
  have hskew : (t₀ : ℝ) • Φ ∈ skewCoefficients (𝓡 3) M W := Submodule.smul_mem _ _ hΦ
  obtain ⟨C, hC0, hC⟩ := DiracSystem.Readings.exists_norm_apply_le
    (isDirac_pairOp (g := g) (o := o) hskew)
  obtain ⟨η, hη⟩ : ∃ η, η = ε / (C + 1) := ⟨_, rfl⟩
  have hη0 : 0 < η := hη ▸ div_pos hε (by linarith)
  let f := fun (c : M) (w : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) (z : EuclideanSpace ℝ (Fin 3)) =>
    ((fun i => segmentSymbol (W := W) (g := g) (gA := gA) (gB := gB) (o := o) c i ((w.1 : ℝ), z)),
      segmentZeroOrder (g := g) (gA := gA) (gB := gB) (o := o) Φ c w.2 ((w.1 : ℝ), z))
  let X := (pairCharts g o W).readings volume
  have hev : ∀ c, ∀ᶠ w in 𝓝 (u₀, t₀), ∀ z ∈ X.core c,
      ‖f (c : M) w z - f (c : M) (u₀, t₀) z‖ ≤ η := fun c =>
    DiracSystem.eventually_forall_norm_sub_le (X.isCompact_core c)
      ((continuousOn_segmentCoefficients hΦ.1 (c : M)).mono
        (prod_mono subset_rfl (X.core_subset c))) (u₀, t₀) hη0
  filter_upwards [eventually_all.mpr hev] with w hw p
  set h := Manifold.segmentMetric gA gB w.1
  refine le_trans (hC ((pairTransfer g h o W).symm.toLinearMap ∘ₗ pairOp h o ((w.2 : ℝ) • Φ) ∘ₗ
      (pairTransfer g h o W).toLinearMap - pairOp g o ((t₀ : ℝ) • Φ))
    (fun c i z => (f c w z).1 i - (f c (u₀, t₀) z).1 i)
    (fun c z => (f c w z).2 - (f c (u₀, t₀) z).2) η hη0.le (fun c z hz => ⟨fun i => ?_, ?_⟩)
    (fun c q z hz => ?_) p) ?_
  · exact (norm_le_pi_norm ((f c w z).1 - (f c (u₀, t₀) z).1) i).trans
      ((norm_fst_le _).trans (hw c z hz))
  · exact (norm_snd_le (f c w z - f c (u₀, t₀) z)).trans (hw c z hz)
  · have hzt := X.core_subset c hz
    have hid : (pairTransfer g g o W).symm (pairOp g o ((t₀ : ℝ) • Φ)
        (pairTransfer g g o W q)) = pairOp g o ((t₀ : ℝ) • Φ) q := by
      rw [show pairTransfer g g o W q = q from Subtype.ext (coe_pairTransfer q)]
      exact pairEmbed_injective (pairEmbed_pairTransfer_symm _)
    have e1 := reading_pairTransfer_pairOp_segment (g := g) (gA := gA) (gB := gB) hΦ.1 (c : M)
      w.1 w.2 q hzt
    have e0 := reading_pairTransfer_pairOp_segment (g := g) (gA := gA) (gB := gB) hΦ.1 (c : M)
      u₀ t₀ q hzt
    rw [hid] at e0
    rw [LinearMap.sub_apply, map_sub, Pi.sub_apply]
    refine (congrArg₂ (· - ·) e1 e0).trans ?_
    have hr : ((pairCharts g o W).readings volume).read c q =
        (pairCharts g o W).reading (c : M) q.1 := rfl
    simp only [f, hr, OrthonormalBasis.coe_toBasis, _root_.sub_apply, Finset.sum_sub_distrib]
    abel
  · refine mul_le_mul_of_nonneg_right ?_ (add_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [hη, mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith

end Gauge

end
