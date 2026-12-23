/-
The coefficients in a chart of the twisted operator of a second metric.
-/
import Canon.Lemmas.Gauge.TwistedSignature.MetricChange.Identity
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# The coefficients after a change of metric

If the twisted operator of a metric is a first order system in a chart, so is that of a second
metric in the same frame. Its coefficients are computed from the matrix of the second metric and
the first derivatives of the matrix, and they are continuous in a parameter of the matrix.

## Main definitions

* `Gauge.changedSymbol`, `Gauge.changedZeroOrder`: the coefficients.

## Main results

* `Gauge.frameReading_twistedSignature_metric_change`: the operator in the chart.
* `Gauge.continuousOn_changedSymbol`, `Gauge.continuousOn_changedZeroOrder`: joint continuity.
-/

open Module Set
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}

variable (W) in
/-- The first change in a chart: the matrix of the second metric on one-forms. -/
def leadingChange (G : Matrix (Fin 3) (Fin 3) ℝ) :
    PiLp 2 (fun _ : Fin 4 => W) →L[ℝ] PiLp 2 (fun _ : Fin 4 => W) :=
  slotMap W (changeFactor G • G) 0

variable (W) in
/-- The change of three-forms in a chart. -/
def topChange (G : Matrix (Fin 3) (Fin 3) ℝ) :
    PiLp 2 (fun _ : Fin 4 => W) →L[ℝ] PiLp 2 (fun _ : Fin 4 => W) :=
  slotMap W 0 (changeFactor G)

variable (W) in
/-- The change of one-forms in a chart. -/
def cofactorChange (G : Matrix (Fin 3) (Fin 3) ℝ) :
    PiLp 2 (fun _ : Fin 4 => W) →L[ℝ] PiLp 2 (fun _ : Fin 4 => W) :=
  slotMap W (changeFactor G • cyclicCofactor G) 0

/-- A coefficient of a derivative after the change of metric. -/
def changedSymbol (G : Matrix (Fin 3) (Fin 3) ℝ)
    (a : PiLp 2 (fun _ : Fin 4 => W) →L[ℝ] PiLp 2 (fun _ : Fin 4 => W)) :
    PiLp 2 (fun _ : Fin 4 => W) →L[ℝ] PiLp 2 (fun _ : Fin 4 => W) :=
  leadingChange W G ∘L a ∘L slotMap W 1 0 + a ∘L topChange W G +
    slotMap W 0 1 ∘L a ∘L cofactorChange W G

/-- The term of order zero after the change of metric, from the matrix `G` near `z`. -/
def changedZeroOrder [Fintype ι] (v : ι → E) (G : E → Matrix (Fin 3) (Fin 3) ℝ)
    (a : ι → PiLp 2 (fun _ : Fin 4 => W) →L[ℝ] PiLp 2 (fun _ : Fin 4 => W))
    (b : PiLp 2 (fun _ : Fin 4 => W) →L[ℝ] PiLp 2 (fun _ : Fin 4 => W)) (z : E) :
    PiLp 2 (fun _ : Fin 4 => W) →L[ℝ] PiLp 2 (fun _ : Fin 4 => W) :=
  changedSymbol (G z) b +
    ∑ i, a i ∘L fderiv ℝ (fun y => topChange W (G y)) z (v i) +
    slotMap W 0 1 ∘L ∑ i, a i ∘L fderiv ℝ (fun y => cofactorChange W (G y)) z (v i)

variable {U : Set E} {G : E → Matrix (Fin 3) (Fin 3) ℝ}

/-- The first change is smooth where the determinant is positive. -/
theorem contDiffOn_leadingChange (hG : ∀ i j, ContDiffOn ℝ ∞ (fun z => G z i j) U)
    (hdet : ∀ z ∈ U, 0 < (G z).det) : ContDiffOn ℝ ∞ (fun z => leadingChange W (G z)) U :=
  contDiffOn_slotMap (fun i j => (contDiffOn_changeFactor hG hdet).mul (hG i j)) contDiffOn_const

/-- The change of three-forms is smooth where the determinant is positive. -/
theorem contDiffOn_topChange (hG : ∀ i j, ContDiffOn ℝ ∞ (fun z => G z i j) U)
    (hdet : ∀ z ∈ U, 0 < (G z).det) : ContDiffOn ℝ ∞ (fun z => topChange W (G z)) U :=
  contDiffOn_slotMap (A := fun _ => 0) (fun _ _ => contDiffOn_const)
    (contDiffOn_changeFactor hG hdet)

/-- The change of one-forms is smooth where the determinant is positive. -/
theorem contDiffOn_cofactorChange (hG : ∀ i j, ContDiffOn ℝ ∞ (fun z => G z i j) U)
    (hdet : ∀ z ∈ U, 0 < (G z).det) : ContDiffOn ℝ ∞ (fun z => cofactorChange W (G z)) U :=
  contDiffOn_slotMap (fun _ _ => (contDiffOn_changeFactor hG hdet).mul
    (((hG _ _).mul (hG _ _)).sub ((hG _ _).mul (hG _ _)))) contDiffOn_const

/-- The partial derivative in the point of a smooth function of a parameter and a point is
continuous. -/
theorem continuousOn_fderiv_snd {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {O : Set (ℝ × E)} (hO : IsOpen O) {φ : ℝ × E → V} (hφ : ContDiffOn ℝ ∞ φ O) (v : E) :
    ContinuousOn (fun p : ℝ × E => fderiv ℝ (fun y => φ (p.1, y)) p.2 v) O := by
  refine ((hφ.continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply
    (continuousOn_const (c := ((0 : ℝ), v)))).congr fun p hp => ?_
  have h : HasFDerivAt (fun y => φ (p.1, y))
      ((fderiv ℝ φ p).comp (ContinuousLinearMap.inr ℝ ℝ E)) p.2 :=
    HasFDerivAt.comp p.2
      ((hφ.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
      (hasFDerivAt_prodMk_right p.1 p.2)
  simp [h.fderiv]

variable {O : Set (ℝ × E)} {H : ℝ × E → Matrix (Fin 3) (Fin 3) ℝ}
  (hH : ∀ i j, ContDiffOn ℝ ∞ (fun p => H p i j) O) (hdet : ∀ p ∈ O, 0 < (H p).det)

include hH hdet in
/-- The coefficients of the derivatives are jointly continuous. -/
theorem continuousOn_changedSymbol
    {a : ℝ × E → PiLp 2 (fun _ : Fin 4 => W) →L[ℝ] PiLp 2 (fun _ : Fin 4 => W)}
    (ha : ContinuousOn a O) : ContinuousOn (fun p => changedSymbol (H p) (a p)) O := by
  have h1 := (contDiffOn_leadingChange (W := W) hH hdet).continuousOn
  have h3 := (contDiffOn_topChange (W := W) hH hdet).continuousOn
  have h4 := (contDiffOn_cofactorChange (W := W) hH hdet).continuousOn
  exact ((h1.clm_comp (ha.clm_comp continuousOn_const)).add (ha.clm_comp h3)).add
    (continuousOn_const.clm_comp (ha.clm_comp h4))

include hH hdet in
/-- The term of order zero is jointly continuous. -/
theorem continuousOn_changedZeroOrder [Fintype ι] (hO : IsOpen O) (v : ι → E)
    {a : ι → ℝ × E → PiLp 2 (fun _ : Fin 4 => W) →L[ℝ] PiLp 2 (fun _ : Fin 4 => W)}
    (ha : ∀ i, ContinuousOn (a i) O)
    {b : ℝ × E → PiLp 2 (fun _ : Fin 4 => W) →L[ℝ] PiLp 2 (fun _ : Fin 4 => W)}
    (hb : ContinuousOn b O) :
    ContinuousOn (fun p => changedZeroOrder v (fun y => H (p.1, y)) (fun i => a i p) (b p) p.2)
      O := by
  refine ((continuousOn_changedSymbol hH hdet hb).add ?_).add
    (continuousOn_const.clm_comp ?_)
  · exact continuousOn_finsetSum _ fun i _ => (ha i).clm_comp
      (continuousOn_fderiv_snd hO (contDiffOn_topChange (W := W) hH hdet) (v i))
  · exact continuousOn_finsetSum _ fun i _ => (ha i).clm_comp
      (continuousOn_fderiv_snd hO (contDiffOn_cofactorChange (W := W) hH hdet) (v i))

variable [FiniteDimensional ℝ W] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {g g' : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M}

/-- **The operator of a second metric in a chart.** -/
theorem frameReading_twistedSignature_metric_change [Fintype ι]
    {Φ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)} {c : M}
    {v : ι → EuclideanSpace ℝ (Fin 3)}
    {a : ι → EuclideanSpace ℝ (Fin 3) →
      PiLp 2 (fun _ : Fin 4 => W) →L[ℝ] PiLp 2 (fun _ : Fin 4 => W)}
    {b : EuclideanSpace ℝ (Fin 3) →
      PiLp 2 (fun _ : Fin 4 => W) →L[ℝ] PiLp 2 (fun _ : Fin 4 => W)}
    (hread : ∀ p : twistedPairs g o W, ∀ z ∈ (extChartAt (𝓡 3) c).target,
      frameReading g o c (twistedSignature Φ g o p) z =
        (∑ i, a i z (fderiv ℝ (frameReading g o c p.1) z (v i))) +
          b z (frameReading g o c p.1 z))
    {p : ((x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] W) ×
      ((x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] W)}
    (hp : p ∈ twistedPairs g o W) (hp' : p ∈ twistedPairs g' o W)
    {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ (extChartAt (𝓡 3) c).target) :
    frameReading g o c (twistedSignature Φ g' o ⟨p, hp'⟩) z =
      (∑ i, changedSymbol (chartGram g g' o c z) (a i z)
          (fderiv ℝ (frameReading g o c p) z (v i))) +
        changedZeroOrder v (chartGram g g' o c) (fun i => a i z) (b z) z
          (frameReading g o c p z) := by
  have hnhds := (isOpen_extChartAt_target (I := 𝓡 3) c).mem_nhds hz
  have hG := contDiffOn_chartGram (g := g) (g' := g') (o := o) c
  have hd : ∀ y ∈ (extChartAt (𝓡 3) c).target, 0 < (chartGram g g' o c y).det :=
    fun y hy => chartGram_det_pos hy
  obtain ⟨r, hr⟩ : ∃ r, frameReading g o c p = r := ⟨_, rfl⟩
  have hrd : DifferentiableAt ℝ r z :=
    hr ▸ ((contDiffOn_frameReading p hp c).contDiffAt hnhds).differentiableAt (by simp)
  have hN : ∀ {N : EuclideanSpace ℝ (Fin 3) →
      PiLp 2 (fun _ : Fin 4 => W) →L[ℝ] PiLp 2 (fun _ : Fin 4 => W)},
      ContDiffOn ℝ ∞ N (extChartAt (𝓡 3) c).target → ∀ w,
        fderiv ℝ (fun y => N y (r y)) z w = N z (fderiv ℝ r z w) + fderiv ℝ N z w (r z) :=
    fun hN w => by
      rw [fderiv_clm_apply ((hN.contDiffAt hnhds).differentiableAt (by simp)) hrd]
      rfl
  have e1 : ∀ y ∈ (extChartAt (𝓡 3) c).target,
      frameReading g o c (LinearMap.prodMap (LinearMap.id (R := ℝ)) 0 p) y = slotMap W 1 0 (r y) :=
    fun y _ => hr ▸ frameReading_prodMap_id_zero p
  have e3 : ∀ y ∈ (extChartAt (𝓡 3) c).target,
      frameReading g o c (LinearMap.prodMap 0 (topFormChange W g g' o) p) y =
        topChange W (chartGram g g' o c y) (r y) :=
    fun y hy => hr ▸ frameReading_prodMap_topFormChange hy p
  have e4 : ∀ y ∈ (extChartAt (𝓡 3) c).target,
      frameReading g o c ((oneFormChange W g g' o).prodMap 0 p) y =
        cofactorChange W (chartGram g g' o c y) (r y) :=
    fun y hy => hr ▸ frameReading_prodMap_oneFormChange hy p
  rw [twistedSignature_metric_change p hp hp', map_add, map_add, Pi.add_apply, Pi.add_apply,
    frameReading_prodMap_dualFormChange hz, frameReading_prodMap_zero_id]
  refine (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg (slotMap W (changeFactor (chartGram g g' o c z) • chartGram g g' o c z) 0)
      (hread ⟨_, prodMap_id_zero_mem_twistedPairs p hp⟩ z hz))
    (hread ⟨_, prodMap_topFormChange_mem_twistedPairs (g' := g') p hp⟩ z hz))
    (congrArg (slotMap W 0 1)
      (hread ⟨_, prodMap_oneFormChange_mem_twistedPairs (g' := g') p hp⟩ z hz))).trans ?_
  rw [Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem hnhds e1),
    Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem hnhds e3),
    Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem hnhds e4),
    e1 z hz, e3 z hz, e4 z hz, hr]
  simp only [hN (N := fun _ => slotMap W 1 0) contDiffOn_const,
    hN (contDiffOn_topChange (W := W) hG hd), hN (contDiffOn_cofactorChange (W := W) hG hd),
    fderiv_fun_const, Pi.zero_apply, zero_apply, add_zero]
  simp only [changedZeroOrder, changedSymbol, add_apply, ContinuousLinearMap.comp_apply,
    FunLike.coe_sum, Finset.sum_apply, map_add, map_sum, Finset.sum_add_distrib]
  rw [leadingChange]
  abel

end Gauge

end
