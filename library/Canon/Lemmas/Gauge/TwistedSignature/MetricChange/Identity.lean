/-
The twisted operator of a second metric through that of a first one.
-/
import Canon.Lemmas.Gauge.TwistedSignature.ChartSystem
import Canon.Lemmas.Gauge.TwistedSignature.Kernel
import Canon.Lemmas.Gauge.TwistedSignature.Space
import Canon.Lemmas.Gauge.TwistedSignature.StarChange

/-!
# A change of metric in the twisted operator

For two metrics `g` and `g'` the stars differ by three changes of order zero, read in a frame of
`g` through the matrix of `g'`. The twisted operator of `g'` is a sum of three compositions of
these changes with that of `g`.

## Main definitions

* `Gauge.slotMap`: an endomorphism of four components that respects the two slots.
* `Gauge.oneFormChange`, `Gauge.dualFormChange`, `Gauge.topFormChange`: the three changes.
* `Gauge.frameReading`: a pair of families of forms read in the frame of a chart.

## Main results

* `Gauge.twistedSignature_metric_change`: the operator of the second metric.
* `Gauge.frameReading_prodMap_oneFormChange`, `Gauge.frameReading_prodMap_dualFormChange`,
  `Gauge.frameReading_prodMap_topFormChange`: the changes in a chart.
-/

open Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- A matrix of order three and a number as a matrix of order four with two blocks. -/
def slotMatrix (A : Matrix (Fin 3) (Fin 3) ℝ) (r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of (Fin.snoc (α := fun _ => Fin 4 → ℝ) (fun i => Fin.snoc (A i) 0)
    (Fin.snoc (fun _ => 0) r))

variable (W) in
/-- The endomorphism of four components with the matrix `A` on the first three and the number `r`
on the last. -/
def slotMap (A : Matrix (Fin 3) (Fin 3) ℝ) (r : ℝ) :
    PiLp 2 (fun _ : Fin 4 => W) →L[ℝ] PiLp 2 (fun _ : Fin 4 => W) :=
  blockMap (Matrix.of fun i j => slotMatrix A r i j • (1 : W →L[ℝ] W))

/-- The entries of the upper block. -/
theorem slotMatrix_castSucc_castSucc (A : Matrix (Fin 3) (Fin 3) ℝ) (r : ℝ) (i j : Fin 3) :
    slotMatrix A r i.castSucc j.castSucc = A i j := by
  rw [slotMatrix, Matrix.of_apply, Fin.snoc_castSucc, Fin.snoc_castSucc]

/-- The entries to the right of the upper block. -/
theorem slotMatrix_castSucc_last (A : Matrix (Fin 3) (Fin 3) ℝ) (r : ℝ) (i : Fin 3) :
    slotMatrix A r i.castSucc (Fin.last 3) = 0 := by
  rw [slotMatrix, Matrix.of_apply, Fin.snoc_castSucc, Fin.snoc_last]

/-- The entries below the upper block. -/
theorem slotMatrix_last_castSucc (A : Matrix (Fin 3) (Fin 3) ℝ) (r : ℝ) (j : Fin 3) :
    slotMatrix A r (Fin.last 3) j.castSucc = 0 := by
  rw [slotMatrix, Matrix.of_apply, Fin.snoc_last, Fin.snoc_castSucc]

/-- The last entry. -/
theorem slotMatrix_last_last (A : Matrix (Fin 3) (Fin 3) ℝ) (r : ℝ) :
    slotMatrix A r (Fin.last 3) (Fin.last 3) = r := by
  rw [slotMatrix, Matrix.of_apply, Fin.snoc_last, Fin.snoc_last]

/-- The first three components of a slot endomorphism. -/
theorem slotMap_apply_castSucc (A : Matrix (Fin 3) (Fin 3) ℝ) (r : ℝ)
    (f : PiLp 2 (fun _ : Fin 4 => W)) (i : Fin 3) :
    slotMap W A r f i.castSucc = ∑ j, A i j • f j.castSucc := by
  rw [slotMap, blockMap_apply, Fin.sum_univ_castSucc (n := 3)]
  simp only [Matrix.of_apply, slotMatrix_castSucc_castSucc, slotMatrix_castSucc_last, smul_apply,
    ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, zero_smul, zero_apply, add_zero]

/-- The last component of a slot endomorphism. -/
theorem slotMap_apply_last (A : Matrix (Fin 3) (Fin 3) ℝ) (r : ℝ)
    (f : PiLp 2 (fun _ : Fin 4 => W)) :
    slotMap W A r f (Fin.last 3) = r • f (Fin.last 3) := by
  rw [slotMap, blockMap_apply, Fin.sum_univ_castSucc (n := 3)]
  simp only [Matrix.of_apply, slotMatrix_last_castSucc, slotMatrix_last_last, smul_apply,
    ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, zero_smul, zero_apply,
    Finset.sum_const_zero, zero_add]

/-- Slot endomorphisms with smooth entries are smooth. -/
theorem contDiffOn_slotMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
    {A : E → Matrix (Fin 3) (Fin 3) ℝ} {r : E → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) U) (hr : ContDiffOn ℝ ∞ r U) :
    ContDiffOn ℝ ∞ (fun z => slotMap W (A z) (r z)) U := by
  refine contDiffOn_blockMap fun i j => ContDiffOn.smul ?_ contDiffOn_const
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simpa only [slotMatrix_last_last] using hr
    | cast j => simpa only [slotMatrix_last_castSucc] using contDiffOn_const
  | cast i =>
    induction j using Fin.lastCases with
    | last => simpa only [slotMatrix_castSucc_last] using contDiffOn_const
    | cast j => simpa only [slotMatrix_castSucc_castSucc] using hA i j

/-- The factor of the three changes in the matrix of the second metric. -/
def changeFactor (G : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := (√G.det)⁻¹

/-- The factor of the changes is smooth where the determinant is positive. -/
theorem contDiffOn_changeFactor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
    {G : E → Matrix (Fin 3) (Fin 3) ℝ} (hG : ∀ i j, ContDiffOn ℝ ∞ (fun z => G z i j) U)
    (hdet : ∀ z ∈ U, 0 < (G z).det) : ContDiffOn ℝ ∞ (fun z => changeFactor (G z)) U := by
  have hd : ContDiffOn ℝ ∞ (fun z => (G z).det) U := by
    simp only [Matrix.det_fin_three]
    fun_prop
  exact (hd.sqrt fun z hz => (hdet z hz).ne').inv fun z hz => (Real.sqrt_pos.2 (hdet z hz)).ne'

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  (g g' : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x))
  (o : Manifold.Orientation (𝓡 3) M) (W)

/-- The change `⋆ ⋆'` of one-forms. -/
def oneFormChange : ((x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] W) →ₗ[ℝ]
    ((x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] W) :=
  Manifold.hodgeStar g o 1 ∘ₗ Manifold.hodgeStar g' o (k := 1) 2

/-- The change `⋆' ⋆` of one-forms. -/
def dualFormChange : ((x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] W) →ₗ[ℝ]
    ((x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] W) :=
  Manifold.hodgeStar g' o 1 ∘ₗ Manifold.hodgeStar g o (k := 1) 2

/-- The change `⋆ ⋆'` of three-forms. -/
def topFormChange : ((x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] W) →ₗ[ℝ]
    ((x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] W) :=
  Manifold.hodgeStar g o 3 ∘ₗ Manifold.hodgeStar g' o (k := 3) 0

variable {W}

/-- A pair of families of forms read in the frame of a chart. -/
def frameReading (c : M) :
    (((x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] W) ×
        ((x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] W)) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 3) → PiLp 2 (fun _ : Fin 4 => W)) where
  toFun p z := pairCoord g o c ((extChartAt (𝓡 3) c).symm z)
    (p.1 ((extChartAt (𝓡 3) c).symm z), p.2 ((extChartAt (𝓡 3) c).symm z))
  map_add' p p' := funext fun z => map_add (pairCoord g o c ((extChartAt (𝓡 3) c).symm z))
    (p.1 _, p.2 _) (p'.1 _, p'.2 _)
  map_smul' r p := funext fun z =>
    map_smul (pairCoord g o c ((extChartAt (𝓡 3) c).symm z)) r (p.1 _, p.2 _)

/-- The matrix of the second metric in the frame of a chart. -/
def chartGram (c : M) (z : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  gramMatrix g' (chartBasis g o c ((extChartAt (𝓡 3) c).symm z))

variable {g g' o}

/-- The star is an involution from one-forms to two-forms and back. -/
theorem hodgeStar_hodgeStar_one_form (a : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] W) :
    Manifold.hodgeStar g o 1 (Manifold.hodgeStar g o 2 a) = a := by
  funext x
  obtain ⟨B, hB, ho⟩ :=
    Manifold.exists_orthonormal_oriented_basis g o finrank_euclideanSpace_fin x
  ext v
  rw [show v = ![v 0] from funext fun i => by fin_cases i; rfl, apply_one_eq_sum B hB _ (v 0),
    apply_one_eq_sum B hB (a x) (v 0)]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  rw [Manifold.hodgeStar_two_form_apply_orthonormal_basis g o finrank_euclideanSpace_fin B hB ho,
    Manifold.hodgeStar_one_form_apply_orthonormal_basis g o finrank_euclideanSpace_fin B hB ho]

/-- The star is an involution from two-forms to one-forms and back. -/
theorem hodgeStar_hodgeStar_two_form (c : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] W) :
    Manifold.hodgeStar g o 2 (Manifold.hodgeStar g o 1 c) = c :=
  sub_eq_zero.mp (Manifold.eq_zero_of_hodgeStar_two_form_eq_zero g o finrank_euclideanSpace_fin
    (by rw [map_sub, hodgeStar_hodgeStar_one_form, sub_self]))

/-- The matrix of the second metric in a frame has positive determinant. -/
theorem chartGram_det_pos {c : M} {z : EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ (extChartAt (𝓡 3) c).target) : 0 < (chartGram g g' o c z).det := by
  obtain ⟨B', hB', ho'⟩ := Manifold.exists_orthonormal_oriented_basis g' o
    finrank_euclideanSpace_fin ((extChartAt (𝓡 3) c).symm z)
  obtain ⟨R, -, hpos, hG, -⟩ := exists_sqrt_det_gramMatrix _ B'
    (chartBasis_spec ((extChartAt (𝓡 3) c).map_target hz)).2.2 hB' ho'
  rw [chartGram, hG, Matrix.det_mul, Matrix.det_transpose]
  exact mul_pos hpos hpos

/-- The matrix of the second metric in a frame, through the charts. -/
theorem chartGram_apply {c : M} {z : EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ (extChartAt (𝓡 3) c).target) (i j : Fin 3) :
    chartGram g g' o c z i j =
      Manifold.metricInChart g' c z (chartTriple g o c i z) (chartTriple g o c j z) := by
  rw [chartGram, gramMatrix, Matrix.of_apply,
    (chartBasis_spec ((extChartAt (𝓡 3) c).map_target hz)).1 i,
    (chartBasis_spec ((extChartAt (𝓡 3) c).map_target hz)).1 j,
    (extChartAt (𝓡 3) c).right_inv hz]
  rfl

/-- The matrix of the second metric in a frame is smooth. -/
theorem contDiffOn_chartGram (c : M) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun z => chartGram g g' o c z i j) (extChartAt (𝓡 3) c).target :=
  (Manifold.contDiffOn_metricInChart (g := g') (contDiffOn_chartTriple g o c i)
    (contDiffOn_chartTriple g o c j)).congr fun _ hz => chartGram_apply hz i j

variable {c : M} {z : EuclideanSpace ℝ (Fin 3)}
  (hz : z ∈ (extChartAt (𝓡 3) c).target)
  (p : ((x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] W) ×
    ((x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] W))

/-- A change of the two slots that has a matrix in the frame is a slot endomorphism there. -/
theorem frameReading_prodMap_eq_slotMap
    (u : ((x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] W) →ₗ[ℝ]
      ((x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] W))
    (w : ((x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] W) →ₗ[ℝ]
      ((x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] W))
    {A : Matrix (Fin 3) (Fin 3) ℝ} {r : ℝ}
    (hu : ∀ i, u p.1 ((extChartAt (𝓡 3) c).symm z)
        ![chartBasis g o c ((extChartAt (𝓡 3) c).symm z) i] =
      ∑ j, A i j • p.1 ((extChartAt (𝓡 3) c).symm z)
        ![chartBasis g o c ((extChartAt (𝓡 3) c).symm z) j])
    (hw : (w p.2 ((extChartAt (𝓡 3) c).symm z)
        fun j => chartBasis g o c ((extChartAt (𝓡 3) c).symm z) j) =
      r • p.2 ((extChartAt (𝓡 3) c).symm z)
        fun j => chartBasis g o c ((extChartAt (𝓡 3) c).symm z) j) :
    frameReading g o c (u.prodMap w p) z = slotMap W A r (frameReading g o c p z) := by
  refine PiLp.ext fun i => ?_
  induction i using Fin.lastCases with
  | last =>
    rw [slotMap_apply_last]
    simp only [frameReading, LinearMap.coe_mk, AddHom.coe_mk, pairCoord_last,
      LinearMap.prodMap_apply]
    exact hw
  | cast i =>
    rw [slotMap_apply_castSucc]
    simp only [frameReading, LinearMap.coe_mk, AddHom.coe_mk, pairCoord_castSucc,
      LinearMap.prodMap_apply]
    exact hu i

include hz in
/-- The change of one-forms in the frame of a chart. -/
theorem frameReading_prodMap_oneFormChange :
    frameReading g o c ((oneFormChange W g g' o).prodMap 0 p) z =
      slotMap W (changeFactor (chartGram g g' o c z) • cyclicCofactor (chartGram g g' o c z)) 0
        (frameReading g o c p z) := by
  refine frameReading_prodMap_eq_slotMap p _ _ (fun i => ?_) (by simp; rfl)
  obtain ⟨-, hB, ho⟩ := chartBasis_spec (g := g) (o := o) ((extChartAt (𝓡 3) c).map_target hz)
  rw [oneFormChange, LinearMap.comp_apply,
    Manifold.hodgeStar_two_form_apply_orthonormal_basis g o finrank_euclideanSpace_fin _ hB ho,
    hodgeStar_one_form_change _ ho, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [smul_smul]; rfl

include hz in
/-- The dual change of one-forms in the frame of a chart. -/
theorem frameReading_prodMap_dualFormChange :
    frameReading g o c ((dualFormChange W g g' o).prodMap 0 p) z =
      slotMap W (changeFactor (chartGram g g' o c z) • chartGram g g' o c z) 0
        (frameReading g o c p z) := by
  refine frameReading_prodMap_eq_slotMap p _ _ (fun i => ?_) (by simp; rfl)
  obtain ⟨-, hB, ho⟩ := chartBasis_spec (g := g) (o := o) ((extChartAt (𝓡 3) c).map_target hz)
  rw [dualFormChange, LinearMap.comp_apply, hodgeStar_two_form_change _ ho, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Manifold.hodgeStar_one_form_apply_orthonormal_basis g o finrank_euclideanSpace_fin _ hB ho,
    smul_smul]
  rfl

include hz in
/-- The change of three-forms in the frame of a chart. -/
theorem frameReading_prodMap_topFormChange :
    frameReading g o c (LinearMap.prodMap 0 (topFormChange W g g' o) p) z =
      slotMap W 0 (changeFactor (chartGram g g' o c z)) (frameReading g o c p z) := by
  refine frameReading_prodMap_eq_slotMap p _ _ (fun i => by simp; rfl) ?_
  obtain ⟨-, hB, ho⟩ := chartBasis_spec (g := g) (o := o) ((extChartAt (𝓡 3) c).map_target hz)
  generalize hBB : chartBasis g o c ((extChartAt (𝓡 3) c).symm z) = B at hB ho ⊢
  rw [show (fun j => B j) = ![B 0, B 1, B 2] from funext fun j => by fin_cases j <;> rfl,
    topFormChange, LinearMap.comp_apply,
    Manifold.hodgeStar_function_apply g o finrank_euclideanSpace_fin _ _ B hB ho,
    hodgeStar_three_form_change B ho, changeFactor, chartGram, hBB]
  exact congrArg _ (congrArg _ (funext fun j => by fin_cases j <;> rfl))

/-- The identity of one-forms in the frame of a chart. -/
theorem frameReading_prodMap_id_zero :
    frameReading g o c (LinearMap.prodMap (LinearMap.id (R := ℝ)) 0 p) z =
      slotMap W 1 0 (frameReading g o c p z) :=
  frameReading_prodMap_eq_slotMap p _ _ (fun i => by simp [Matrix.one_apply]) (by simp; rfl)

/-- The identity of three-forms in the frame of a chart. -/
theorem frameReading_prodMap_zero_id :
    frameReading g o c (LinearMap.prodMap 0 (LinearMap.id (R := ℝ)) p) z =
      slotMap W 0 1 (frameReading g o c p z) :=
  frameReading_prodMap_eq_slotMap p _ _ (fun i => by simp; rfl) (by simp)

variable [FiniteDimensional ℝ W]

/-- A pair with smooth readings in the frames lies in the domain of the twisted operator. -/
theorem mem_twistedPairs_of_frameReading
    (h : ∀ c, ContDiffOn ℝ ∞ (frameReading g o c p) (extChartAt (𝓡 3) c).target) :
    p ∈ twistedPairs g o W := by
  rw [mem_twistedPairs_iff, ← mem_sections_iff g o]
  exact ⟨fun _ => Submodule.mem_top, h⟩

/-- The reading in a frame of a pair of the domain is smooth. -/
theorem contDiffOn_frameReading (hp : p ∈ twistedPairs g o W) (c : M) :
    ContDiffOn ℝ ∞ (frameReading g o c p) (extChartAt (𝓡 3) c).target :=
  ((mem_sections_iff g o p.1 p.2).2 ((mem_twistedPairs_iff g o p).1 hp)).2 c

/-- The change of one-forms keeps the domain of the twisted operator. -/
theorem prodMap_oneFormChange_mem_twistedPairs (hp : p ∈ twistedPairs g o W) :
    (oneFormChange W g g' o).prodMap 0 p ∈ twistedPairs g o W := by
  refine mem_twistedPairs_of_frameReading _ fun c => ?_
  have hG := contDiffOn_chartGram (g := g) (g' := g') (o := o) c
  have hf := contDiffOn_changeFactor hG fun z hz => chartGram_det_pos hz
  have hC : ∀ i j, ContDiffOn ℝ ∞ (fun z => cyclicCofactor (chartGram g g' o c z) i j)
      (extChartAt (𝓡 3) c).target := fun i j =>
    ((hG _ _).mul (hG _ _)).sub ((hG _ _).mul (hG _ _))
  have hS := contDiffOn_slotMap (W := W) (fun i j => hf.mul (hC i j))
    (contDiffOn_const (c := (0 : ℝ)))
  exact (hS.clm_apply (contDiffOn_frameReading p hp c)).congr fun z hz =>
    frameReading_prodMap_oneFormChange hz p

/-- The change of three-forms keeps the domain of the twisted operator. -/
theorem prodMap_topFormChange_mem_twistedPairs (hp : p ∈ twistedPairs g o W) :
    LinearMap.prodMap 0 (topFormChange W g g' o) p ∈ twistedPairs g o W := by
  refine mem_twistedPairs_of_frameReading _ fun c => ?_
  have hf := contDiffOn_changeFactor (contDiffOn_chartGram (g := g) (g' := g') (o := o) c)
    fun z hz => chartGram_det_pos hz
  have hS := contDiffOn_slotMap (W := W) (A := fun _ => 0) (fun _ _ => contDiffOn_const) hf
  exact (hS.clm_apply (contDiffOn_frameReading p hp c)).congr fun z hz =>
    frameReading_prodMap_topFormChange hz p

/-- The one-form of a pair alone is in the domain of the twisted operator. -/
theorem prodMap_id_zero_mem_twistedPairs (hp : p ∈ twistedPairs g o W) :
    LinearMap.prodMap (LinearMap.id (R := ℝ)) 0 p ∈ twistedPairs g o W :=
  (mem_twistedPairs_iff g o _).2
    ⟨((mem_twistedPairs_iff g o p).1 hp).1, Manifold.isSmoothForm_zero⟩

/-- **The operator of a second metric** through that of the first. -/
theorem twistedSignature_metric_change
    {Φ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}
    (hp : p ∈ twistedPairs g o W) (hp' : p ∈ twistedPairs g' o W) :
    twistedSignature Φ g' o ⟨p, hp'⟩ =
      (dualFormChange W g g' o).prodMap 0
          (twistedSignature Φ g o ⟨_, prodMap_id_zero_mem_twistedPairs p hp⟩) +
        twistedSignature Φ g o ⟨_, prodMap_topFormChange_mem_twistedPairs (g' := g') p hp⟩ +
        LinearMap.prodMap 0 (LinearMap.id (R := ℝ))
          (twistedSignature Φ g o ⟨_, prodMap_oneFormChange_mem_twistedPairs (g' := g') p hp⟩) := by
  change (Manifold.hodgeStar g' o 1 _ - _, _) =
    (dualFormChange W g g' o).prodMap 0 (Manifold.hodgeStar g o 1 _ - _, _) +
      (Manifold.hodgeStar g o 1 _ - _, _) +
      LinearMap.prodMap 0 (LinearMap.id (R := ℝ)) (Manifold.hodgeStar g o 1 _ - _, _)
  simp [dualFormChange, oneFormChange, topFormChange, twistedExtDeriv_zero,
    hodgeStar_hodgeStar_two_form, Manifold.hodgeStar_hodgeStar_function _ _
      finrank_euclideanSpace_fin, sub_eq_add_neg]

end Gauge

end
