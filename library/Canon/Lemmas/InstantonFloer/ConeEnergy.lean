/-
The energy density of an orbifold form is a continuous function off the surface.
-/
import Canon.Lemmas.InstantonFloer.CovDerivNatural
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Energy densities of orbifold forms

The squared length of an iterated covariant derivative of an orbifold form takes the same value
at all the points of orbifold charts over one point off the surface.  So the energy density is
that value, it is continuous off the surface, and finitely many compact sets of orbifold charts
suffice to bound it.

## Main results

* `InstantonFloer.ConeBundle.energyDensity_eq`: the energy density is the value in any chart.
* `InstantonFloer.ConeBundle.continuousOn_energyDensity`: it is continuous off the surface.
* `InstantonFloer.ConeBundle.exists_finite_compact_cover`: finitely many compact sets of
  orbifold charts cover the space.
-/

open Matrix Filter MeasureTheory Set
open scoped ContDiff Topology ENNReal

noncomputable section

namespace InstantonFloer

/-- The branched double cover is smooth. -/
theorem contDiff_branchedCover : ContDiff ℝ ∞ branchedCover := by
  have h : ∀ s : Fin 4, ContDiff ℝ ∞ fun x : Coord => x s := fun s => contDiff_apply ℝ ℝ s
  refine contDiff_pi.2 fun s => ?_
  fin_cases s <;> simp [branchedCover]
  · exact h 0
  · exact h 1
  · exact ((h 2).pow 2).sub ((h 3).pow 2)
  · exact ((contDiff_const.mul (h 2)).mul (h 3))

/-- The branched double cover is surjective. -/
theorem branchedCover_surjective : Function.Surjective branchedCover := by
  intro y
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (⟨y 2, y 3⟩ : ℂ) two_pos
  refine ⟨![y 0, y 1, w.re, w.im], ?_⟩
  have hre := congrArg Complex.re hw
  have him := congrArg Complex.im hw
  simp only [pow_two, Complex.mul_re, Complex.mul_im] at hre him
  funext s
  fin_cases s <;> simp [branchedCover, pow_two] <;> linarith

/-- The branched double cover is proper. -/
theorem isProperMap_branchedCover : IsProperMap branchedCover := by
  refine isProperMap_iff_isCompact_preimage.2 ⟨contDiff_branchedCover.continuous, fun K hK => ?_⟩
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  refine Metric.isCompact_of_isClosed_isBounded
    (hK.isClosed.preimage contDiff_branchedCover.continuous)
    (isBounded_iff_forall_norm_le.2 ⟨|R| + 2 * |R| + 1, fun x hx => ?_⟩)
  have hb : ∀ s, |branchedCover x s| ≤ |R| := fun s => by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ s).trans ((hR _ hx).trans (le_abs_self R))
  have h0 := hb 0
  have h1 := hb 1
  have h2 := abs_le.1 (hb 2)
  have h3 := abs_le.1 (hb 3)
  simp only [branchedCover, cons_val] at h0 h1 h2 h3
  have hR0 := abs_nonneg R
  have hsq : x 2 ^ 2 + x 3 ^ 2 ≤ 2 * |R| := by
    nlinarith [sq_nonneg (x 2), sq_nonneg (x 3), sq_nonneg (x 2 - x 3), sq_nonneg (x 2 + x 3)]
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro s
  rw [Real.norm_eq_abs]
  fin_cases s <;> simp
  · linarith
  · linarith
  · rw [abs_le]
    exact ⟨by nlinarith [sq_nonneg (x 3)], by nlinarith [sq_nonneg (x 3)]⟩
  · rw [abs_le]
    exact ⟨by nlinarith [sq_nonneg (x 2)], by nlinarith [sq_nonneg (x 2)]⟩

/-- The coordinates `x₂, x₃` of a point vanish exactly when those of its image do. -/
theorem branchedCover_plane_iff (x : Coord) :
    branchedCover x 2 = 0 ∧ branchedCover x 3 = 0 ↔ x 2 = 0 ∧ x 3 = 0 := by
  simp only [branchedCover, cons_val]
  constructor
  · rintro ⟨h, h'⟩
    have : (x 2 ^ 2 + x 3 ^ 2) ^ 2 = 0 := by
      linear_combination (x 2 ^ 2 - x 3 ^ 2) * h + (2 * x 2 * x 3) * h'
    have h0 := pow_eq_zero_iff two_ne_zero |>.1 this
    exact ⟨by nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)],
      by nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]⟩
  · rintro ⟨h, h'⟩
    simp [h, h']

namespace ConeBundle

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] {S : Set X}
  (B : ConeBundle X S) {p : ℕ}

/-- The domains of the orbifold charts are open. -/
theorem isOpen_coverDomain (i : B.Index) : IsOpen (B.coverDomain i) :=
  (B.isOpen_domain i).preimage contDiff_branchedCover.continuous

/-- The orbifold charts are continuous. -/
theorem continuousOn_coverChart (i : B.Index) :
    ContinuousOn (B.coverChart i) (B.coverDomain i) :=
  (B.continuousOn_chart i).comp contDiff_branchedCover.continuous.continuousOn fun _ hx => hx

/-- Every point has a representative in an orbifold chart. -/
theorem exists_rep (x : X) : ∃ i, ∃ r ∈ B.coverDomain i, B.coverChart i r = x := by
  obtain ⟨i, y, hy, rfl⟩ := B.exists_chart x
  obtain ⟨r, rfl⟩ := branchedCover_surjective y
  exact ⟨i, r, hy, rfl⟩

/-- In an orbifold chart the surface is the plane `x₂ = x₃ = 0`. -/
theorem coverChart_mem_iff {i : B.Index} {r : Coord} (hr : r ∈ B.coverDomain i) :
    B.coverChart i r ∈ S ↔ r 2 = 0 ∧ r 3 = 0 :=
  (B.chart_mem_iff i _ hr).trans (branchedCover_plane_iff r)

/-- The surface is closed. -/
theorem isClosed_surface (B : ConeBundle X S) : IsClosed S := by
  have e : Sᶜ = ⋃ i, B.chart i '' (B.domain i \ {y | y 2 = 0 ∧ y 3 = 0}) := by
    ext x
    simp only [mem_compl_iff, mem_iUnion, mem_image, Set.mem_sdiff, mem_ofPred_eq]
    constructor
    · intro hx
      obtain ⟨i, y, hy, rfl⟩ := B.exists_chart x
      exact ⟨i, y, ⟨hy, fun h => hx ((B.chart_mem_iff i y hy).2 h)⟩, rfl⟩
    · rintro ⟨i, y, ⟨hy, h⟩, rfl⟩ hS
      exact h ((B.chart_mem_iff i y hy).1 hS)
  rw [← isOpen_compl_iff, e]
  exact isOpen_iUnion fun i => B.isOpen_image i _ ((B.isOpen_domain i).sdiff
    ((isClosed_eq (continuous_apply 2) continuous_const).inter
      (isClosed_eq (continuous_apply 3) continuous_const))) Set.sdiff_subset

/-- Two points of orbifold charts over one point off the surface are matched by a change of
chart, near which the change of frames is the transition. -/
theorem exists_isChartChange {i j : B.Index} {r y : Coord} (hr : r ∈ B.coverDomain i)
    (hy : y ∈ B.coverDomain j) (he : B.coverChart i r = B.coverChart j y)
    (hS : B.coverChart i r ∉ S) :
    ∃ (U : Set Coord) (φ : Coord → Coord) (h : Coord → Matrix (Fin 3) (Fin 3) ℝ),
      IsChartChange U (B.coverDomain j) φ h (B.metric i) (B.metric j) (B.connection i)
        (B.connection j) ∧ U ⊆ B.coverDomain i ∧ r ∈ U ∧ φ r = y ∧
      ∀ x ∈ U, B.coverChart j (φ x) = B.coverChart i x ∧ B.coverChart i x ∉ S ∧
        h x = B.transition i j x (φ x) ∧ h x ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  obtain ⟨U, φ, h, hU, hrU, hUi, hφr, hm, hφ, hh, hall⟩ := B.exists_lift i j r hr y hy he
  let V := U \ {x : Coord | x 2 = 0 ∧ x 3 = 0}
  have hV : IsOpen V := hU.sdiff ((isClosed_eq (continuous_apply 2) continuous_const).inter
    (isClosed_eq (continuous_apply 3) continuous_const))
  have hVU : V ⊆ U := Set.sdiff_subset
  have hVS : ∀ x ∈ V, B.coverChart i x ∉ S := fun x hx hxS =>
    hx.2 ((B.coverChart_mem_iff (hUi hx.1)).1 hxS)
  refine ⟨V, φ, h, ⟨hV, B.isOpen_coverDomain j, hφ.mono hVU, hm.mono_left hVU,
    fun a b => (hh a b).mono hVU, B.contDiffOn_metric j, B.posDef_metric j,
    fun x hx => ((hall x (hVU hx)).2.1).ne', fun x hx => (hall x (hVU hx)).2.2.2.1,
    fun x hx => (hall x (hVU hx)).2.2.2.2⟩, hVU.trans hUi,
    ⟨hrU, fun h' => hS ((B.coverChart_mem_iff hr).2 h')⟩, hφr, fun x hx => ?_⟩
  obtain ⟨h1, -, h3, -⟩ := hall x (hVU hx)
  refine ⟨h1, hVS x hx, h3 (hVS x hx), ?_⟩
  rw [h3 (hVS x hx)]
  exact (mem_specialOrthogonalGroup_iff.1
    (B.transition_mem i j x (hUi hx.1) (φ x) (hm hx.1) h1.symm (hVS x hx))).1

variable {B}

/-- A component of a form is smooth on its chart. -/
theorem contDiffOn_form {a : B.Index → TensorField p} (ha : a ∈ B.forms p) (i : B.Index)
    (idx : Fin p → Fin 4) : ContDiffOn ℝ ∞ (fun x => a i x idx) (B.coverDomain i) :=
  contDiffOn_pi.2 (ha.1 i idx)

/-- A form is carried to itself by a change of chart off the surface. -/
theorem pullTensor_form {a : B.Index → TensorField p} (ha : a ∈ B.forms p) {i j : B.Index}
    {U : Set Coord} {φ : Coord → Coord} {h : Coord → Matrix (Fin 3) (Fin 3) ℝ}
    (hc : IsChartChange U (B.coverDomain j) φ h (B.metric i) (B.metric j) (B.connection i)
      (B.connection j)) (hUi : U ⊆ B.coverDomain i)
    (hU : ∀ x ∈ U, B.coverChart j (φ x) = B.coverChart i x ∧ B.coverChart i x ∉ S ∧
      h x = B.transition i j x (φ x) ∧ h x ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    ∀ x ∈ U, ∀ idx, pullTensor φ (a j) x idx = h x *ᵥ a i x idx := fun x hx idx => by
  rw [(hU x hx).2.2.1]
  exact ha.2.2.2 i j U φ hc.isOpen_source hUi hc.mapsTo hc.contDiffOn_map (fun r hr => (hU r hr).1)
    x hx (hU x hx).2.1 idx

variable (B)

/-- The squared length of the `l`-th covariant derivative of a field in an orbifold chart, divided
by `p!`. -/
def chartEnergy (l : ℕ) (a : B.Index → TensorField p) (i : B.Index) (r : Coord) : ℝ :=
  tensorLengthSq (B.metric i r)
    (iterCovDeriv (B.metric i) (B.connection i) (a i) l r) / p.factorial

variable {B}

/-- The squared length of a covariant derivative of a form agrees at points over one point. -/
theorem chartEnergy_eq {a : B.Index → TensorField p} (ha : a ∈ B.forms p) (l : ℕ) {i j : B.Index}
    {r y : Coord} (hr : r ∈ B.coverDomain i) (hy : y ∈ B.coverDomain j)
    (he : B.coverChart i r = B.coverChart j y) (hS : B.coverChart i r ∉ S) :
    B.chartEnergy l a i r = B.chartEnergy l a j y := by
  obtain ⟨U, φ, h, hc, hUi, hrU, rfl, hU⟩ := B.exists_isChartChange hr hy he hS
  rw [chartEnergy, chartEnergy, hc.tensorLengthSq_pullTensor hrU (hU r hrU).2.2.2
    (hc.pullTensor_iterCovDeriv (fun a b => (B.contDiffOn_metric i a b).mono hUi)
      (fun x hx => B.posDef_metric i x (hUi hx))
      (fun μ s => (B.contDiffOn_connection i μ s).mono hUi) (B.contDiffOn_connection j)
      (fun idx => (contDiffOn_form ha i idx).mono hUi) (fun idx => contDiffOn_form ha j idx)
      (pullTensor_form ha hc hUi hU) l r hrU)]

/-- The energy density of a form off the surface is the value in any chart. -/
theorem energyDensity_eq {a : B.Index → TensorField p} (ha : a ∈ B.forms p) (l : ℕ) {i : B.Index}
    {r : Coord} (hr : r ∈ B.coverDomain i) (hS : B.coverChart i r ∉ S) :
    B.energyDensity l a (B.coverChart i r) = ENNReal.ofReal (B.chartEnergy l a i r) := by
  refine le_antisymm (iSup_le fun j => iSup_le fun y => iSup_le fun hy => iSup_le fun he => ?_)
    (le_iSup_of_le i (le_iSup_of_le r (le_iSup_of_le hr (le_iSup_of_le rfl le_rfl))))
  rw [chartEnergy_eq ha l hr hy he.symm hS]
  rfl

/-- The squared length of a covariant derivative of a form is continuous on the chart. -/
theorem continuousOn_chartEnergy {a : B.Index → TensorField p} (ha : a ∈ B.forms p) (l : ℕ)
    (i : B.Index) : ContinuousOn (B.chartEnergy l a i) (B.coverDomain i) := by
  refine ContinuousOn.div_const ?_ _
  have hv := contDiffOn_iterCovDeriv (B.isOpen_coverDomain i) (B.contDiffOn_metric i)
    (B.posDef_metric i) (B.contDiffOn_connection i) (contDiffOn_form ha i) l
  exact continuousOn_finsetSum _ fun u _ => continuousOn_finsetSum _ fun w _ =>
    (continuousOn_finsetProd _ fun t _ => (contDiffOn_inv_entry (B.contDiffOn_metric i)
      (fun x hx => (B.posDef_metric i x hx).det_pos.ne') _ _).continuousOn).mul
      (continuousOn_finsetSum _ fun s _ =>
        ((contDiffOn_pi.1 (hv u) s).continuousOn).mul (contDiffOn_pi.1 (hv w) s).continuousOn)

/-- The energy density of a form is continuous off the surface. -/
theorem continuousOn_energyDensity {a : B.Index → TensorField p} (ha : a ∈ B.forms p) (l : ℕ) :
    ContinuousOn (B.energyDensity l a) Sᶜ := by
  rw [continuousOn_open_iff B.isClosed_surface.isOpen_compl]
  intro V hV
  let D : B.Index → Set Coord := fun i => B.domain i \ {y | y 2 = 0 ∧ y 3 = 0}
  have hD : ∀ i, IsOpen (D i) := fun i => (B.isOpen_domain i).sdiff
    ((isClosed_eq (continuous_apply 2) continuous_const).inter
      (isClosed_eq (continuous_apply 3) continuous_const))
  have e : Sᶜ ∩ B.energyDensity l a ⁻¹' V =
      ⋃ i, B.chart i '' (D i ∩ (fun y => B.energyDensity l a (B.chart i y)) ⁻¹' V) := by
    ext x
    simp only [mem_inter_iff, mem_compl_iff, mem_preimage, mem_iUnion, mem_image]
    constructor
    · rintro ⟨hx, hV'⟩
      obtain ⟨i, y, hy, rfl⟩ := B.exists_chart x
      exact ⟨i, y, ⟨⟨hy, fun h => hx ((B.chart_mem_iff i y hy).2 h)⟩, hV'⟩, rfl⟩
    · rintro ⟨i, y, ⟨⟨hy, h⟩, hV'⟩, rfl⟩
      exact ⟨fun hS => h ((B.chart_mem_iff i y hy).1 hS), hV'⟩
  rw [e]
  refine isOpen_iUnion fun i => B.isOpen_image i _ ?_ fun y hy => hy.1.1
  set W := D i ∩ (fun y => B.energyDensity l a (B.chart i y)) ⁻¹' V with hW
  have hpre : branchedCover ⁻¹' W = branchedCover ⁻¹' D i ∩
      (fun r => ENNReal.ofReal (B.chartEnergy l a i r)) ⁻¹' V := by
    ext r
    simp only [hW, mem_preimage, mem_inter_iff]
    refine and_congr_right fun hr => ?_
    rw [← energyDensity_eq ha l (i := i) hr.1 fun hS => hr.2 ((B.chart_mem_iff i _ hr.1).1 hS)]
    rfl
  have hopen : IsOpen (branchedCover ⁻¹' W) := by
    rw [hpre]
    exact (ENNReal.continuous_ofReal.comp_continuousOn
      ((continuousOn_chartEnergy ha l i).mono fun r hr => hr.1)).isOpen_inter_preimage
      ((hD i).preimage contDiff_branchedCover.continuous) hV
  have himage : W = (branchedCover '' (branchedCover ⁻¹' W)ᶜ)ᶜ := by
    rw [← preimage_compl, image_preimage_eq _ branchedCover_surjective, compl_compl]
  rw [himage]
  exact (isProperMap_branchedCover.isClosedMap _ hopen.isClosed_compl).isOpen_compl

/-- The energy density of a form is measurable off the surface. -/
theorem aemeasurable_energyDensity {a : B.Index → TensorField p} (ha : a ∈ B.forms p) (l : ℕ) :
    letI : MeasurableSpace X := borel X
    AEMeasurable (B.energyDensity l a) (B.volume.restrict Sᶜ) := by
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  exact (continuousOn_energyDensity ha l).aemeasurable B.isClosed_surface.measurableSet.compl

variable (B)

/-- Finitely many compact sets of orbifold charts cover the space. -/
theorem exists_finite_compact_cover : ∃ (T : Finset X) (i : X → B.Index) (K : X → Set Coord),
    (∀ t ∈ T, IsCompact (K t) ∧ K t ⊆ B.coverDomain (i t)) ∧
      ∀ x, ∃ t ∈ T, ∃ r ∈ K t, B.coverChart (i t) r = x := by
  choose i y hy hxy using B.exists_chart
  have hball : ∀ x, ∃ ε > 0, Metric.closedBall (y x) ε ⊆ B.domain (i x) := fun x =>
    Metric.nhds_basis_closedBall.mem_iff.1 ((B.isOpen_domain (i x)).mem_nhds (hy x))
  choose ε hε hsub using hball
  have hopen : ∀ x, IsOpen (B.chart (i x) '' Metric.ball (y x) (ε x)) := fun x =>
    B.isOpen_image _ _ Metric.isOpen_ball (Metric.ball_subset_closedBall.trans (hsub x))
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover _ hopen fun x _ =>
    mem_iUnion.2 ⟨x, y x, Metric.mem_ball_self (hε x), hxy x⟩
  refine ⟨T, i, fun t => branchedCover ⁻¹' Metric.closedBall (y t) (ε t), fun t _ =>
    ⟨isProperMap_branchedCover.isCompact_preimage (isCompact_closedBall _ _),
      preimage_mono (hsub t)⟩, fun x => ?_⟩
  obtain ⟨t, ht, z, hz, hzx⟩ := mem_iUnion₂.1 (hT (mem_univ x))
  obtain ⟨r, rfl⟩ := branchedCover_surjective z
  exact ⟨t, ht, r, Metric.ball_subset_closedBall hz, hzx⟩

end ConeBundle

end InstantonFloer
