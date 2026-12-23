/-
An exact two-form that is positive on the kernel of a one-form with closed transversals.
-/
import Canon.Lemmas.Manifold.Integral.Positive
import Canon.Lemmas.Manifold.LocalCohomology.ClosedDuality
import Canon.Lemmas.Manifold.LocalCohomology.Forms
import Canon.Lemmas.FurtherProofs.TautFoliation.ChartForms
import Canon.Lemmas.FurtherProofs.TautFoliation.Flux
import Canon.Lemmas.FurtherProofs.TautFoliation.Rise

/-!
# Exact forms positive on a plane field

Let `α` be a continuous one-form on a closed oriented three-manifold with a closed chain of rises
through every point.  Densities are carried along a rise by forms that are non-negative on the
kernel of `α`; a density carried along a closed chain comes back, and the form is closed.  The sum
of finitely many of these forms is positive on the kernel of `α`, and exact when closed one-forms
are exact.

## Main results

* `FurtherProofs.TautFoliation.exists_closed_isPositiveAt`
* `FurtherProofs.TautFoliation.exists_isPositiveAt_extDeriv`
-/

open Set Filter Function Module MeasureTheory Manifold.LocalCohomology GaugeAnalysis.ContactExistence
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.TautFoliation

section Support

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] {q : ℕ} {c : M}

open Classical in
/-- A smooth family with compact support in the image of a chart is the reading of a smooth
form, which is zero elsewhere. -/
private theorem exists_isSmoothForm_chartForm {θ : E → E [⋀^Fin q]→L[ℝ] ℝ} (hθ : ContDiff ℝ ∞ θ)
    {C : Set E} (hC : IsCompact C) (hCt : C ⊆ (extChartAt I c).target) (h0 : ∀ z ∉ C, θ z = 0) :
    ∃ η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ, Manifold.IsSmoothForm I η ∧
      (∀ x ∈ (extChartAt I c).source, η x = chartForm I c θ x ∧
        Manifold.extDeriv I η x = chartForm I c (extDerivWithin θ (range I)) x) ∧
      ∀ x ∉ (extChartAt I c).source, η x = 0 ∧ Manifold.extDeriv I η x = 0 := by
  set e := extChartAt I c
  set K : Set M := e.symm '' C
  have hK : IsCompact K := hC.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono hCt)
  set η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ :=
    fun x => if x ∈ e.source then chartForm I c θ x else 0
  have hz : ∀ x ∉ K, η x = 0 := fun x hx => by
    by_cases hs : x ∈ e.source
    · have hz : e x ∉ C := fun h => hx ⟨_, h, e.left_inv hs⟩
      refine (if_pos hs).trans (ContinuousAlternatingMap.ext fun v => ?_)
      show θ (e x) _ = 0
      rw [h0 _ hz]
      rfl
    · exact if_neg hs
  have hin : ∀ x ∈ e.source, ∀ᶠ y in 𝓝 x, η y = chartForm I c θ y := fun x hx =>
    eventually_of_mem ((isOpen_extChartAt_source c).mem_nhds hx) fun y hy => if_pos hy
  have hout : ∀ x ∉ e.source, ∀ᶠ y in 𝓝 x, η y = 0 := fun x hx =>
    eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds fun h => hx (by
      obtain ⟨z, hz, rfl⟩ := h
      exact e.map_target (hCt hz))) hz
  refine ⟨η, Manifold.isSmoothForm_of_forall_contDiffWithinAt fun x => ?_,
    fun x hx => ⟨if_pos hx, ?_⟩, fun x hx => ⟨if_neg hx, ?_⟩⟩
  · by_cases hx : x ∈ e.source
    · have heq := Manifold.formInChart_eventuallyEq_of_eventuallyEq (η := η)
        (η' := chartForm I c θ) x (mem_extChartAt_target x)
        (by rw [extChartAt_to_inv]; exact hin x hx)
      exact (contDiffWithinAt_chartForm hx hθ.contDiffWithinAt).congr_of_eventuallyEq heq
        (heq.self_of_nhdsWithin (mem_range_self _))
    · have heq := Manifold.formInChart_eventuallyEq_of_eventuallyEq (η := η)
        (η' := (0 : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ)) x (mem_extChartAt_target x)
        (by rw [extChartAt_to_inv]; exact hout x hx)
      refine ContDiffWithinAt.congr_of_eventuallyEq ?_ heq
        (heq.self_of_nhdsWithin (mem_range_self _))
      rw [Manifold.formInChart_zero]
      exact contDiffWithinAt_const
  · rw [Manifold.extDeriv_congr_of_eventuallyEq (hin x hx),
      extDeriv_chartForm hx hθ.contDiffWithinAt]
  · rw [Manifold.extDeriv_congr_of_eventuallyEq (hout x hx)]
    exact extDeriv_zero_apply x

omit [T2Space M] in
/-- The reading of a smooth form with compact support in a chart, extended by zero, is smooth. -/
private theorem contDiff_indicator_formInChartB [I.Boundaryless]
    {η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
    (hη : Manifold.IsSmoothForm I η) {K : Set M} (hK : IsCompact K)
    (hKc : K ⊆ (extChartAt I c).source) (h0 : ∀ x ∉ K, η x = 0) :
    ContDiff ℝ ∞ (indicator (extChartAt I c).target (Manifold.formInChartB I c η)) := by
  set e := extChartAt I c
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z ∈ e.target
  · have ht : e.target ∈ 𝓝 z := (isOpen_extChartAt_target c).mem_nhds hz
    exact ((hη c).contDiffAt ht).congr_of_eventuallyEq
      (eventually_of_mem ht fun y hy => indicator_of_mem hy _)
  · have hKe : IsCompact (e '' K) := hK.image_of_continuousOn ((continuousOn_extChartAt c).mono hKc)
    refine contDiffAt_const (c := 0) |>.congr_of_eventuallyEq (eventually_of_mem
      (hKe.isClosed.isOpen_compl.mem_nhds fun h => hz ?_) fun y hy => ?_)
    · obtain ⟨x, hx, rfl⟩ := h
      exact e.map_source (hKc hx)
    · by_cases hy' : y ∈ e.target
      · have hk : e.symm y ∉ K := fun h => hy ⟨_, h, e.right_inv hy'⟩
        refine (indicator_of_mem hy' _).trans (ContinuousAlternatingMap.ext fun v => ?_)
        rw [Manifold.formInChart_apply, h0 _ hk]
        rfl
      · exact indicator_of_notMem hy' _

end Support

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]

/-- A density near `x`: a smooth non-negative three-form, positive at `x`, which vanishes outside
a compact part of `U`. -/
structure IsDensityIn (o : Manifold.Orientation (𝓡 3) M) (U : Set M) (x : M)
    (ρ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ) : Prop where
  isSmoothForm : Manifold.IsSmoothForm (𝓡 3) ρ
  isNonnegAt : ∀ y, IsNonnegAt o ρ y
  isPositiveAt : IsPositiveAt o ρ x
  exists_support : ∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ y ∉ K, ρ y = 0

/-- Densities near `x` can be carried to densities near `y` by a form that is non-negative on the
kernel of `α`, and positive on it at `x`. -/
def IsCarried (o : Manifold.Orientation (𝓡 3) M)
    (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (x y : M) : Prop :=
  ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 y, ∀ ρ ρ', IsDensityIn o U x ρ → IsDensityIn o V y ρ' →
    ∃ σ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ, Manifold.IsSmoothForm (𝓡 3) σ ∧
      (∀ z, IsNonnegAt o (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α σ) z) ∧
      IsPositiveAt o (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α σ) x ∧
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ Manifold.extDeriv (𝓡 3) σ = a • ρ - b • ρ'

/-- The vectors near that of a rise are positive near the segment. -/
theorem exists_thickening {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : Manifold.ContinuousInCharts (𝓡 3) α) {c : M} {p q : Space3}
    (h : ∀ z ∈ segment ℝ p q, z ∈ (extChartAt (𝓡 3) c).target ∧
      0 < Manifold.formInChartB (𝓡 3) c α z fun _ => q - p) :
    ∃ δ > 0, ∃ C : Set Space3, IsCompact C ∧ Convex ℝ C ∧ C ⊆ (extChartAt (𝓡 3) c).target ∧
      Metric.ball p δ ⊆ C ∧ Metric.ball q δ ⊆ C ∧ ∀ z ∈ C, ∀ p' ∈ Metric.ball p δ,
        ∀ q' ∈ Metric.ball q δ, 0 < Manifold.formInChartB (𝓡 3) c α z fun _ => q' - p' := by
  set e := extChartAt (𝓡 3) c
  set A : Space3 → Space3 →L[ℝ] ℝ := fun z =>
    (ContinuousAlternatingMap.ofSubsingleton ℝ Space3 ℝ (0 : Fin 1)).symm
      (Manifold.formInChartB (𝓡 3) c α z)
  have hO : IsOpen ((e.target ×ˢ (univ : Set Space3)) ∩ (fun z => A z.1 z.2) ⁻¹' Ioi 0) :=
    (((continuousOn_covector hα c).comp continuousOn_fst fun z hz => hz.1).clm_apply
      continuousOn_snd).isOpen_inter_preimage
      ((isOpen_extChartAt_target c).prod isOpen_univ) isOpen_Ioi
  have hS : IsCompact (segment ℝ p q) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨δ, hδ, hsub⟩ := (hS.prod
    (isCompact_singleton (x := q - p))).exists_cthickening_subset_open hO
    (fun z hz => ⟨⟨(h z.1 hz.1).1, mem_univ _⟩, by
      rw [mem_preimage, mem_singleton_iff.1 hz.2]
      exact (h z.1 hz.1).2⟩)
  have hmem : ∀ z ∈ Metric.cthickening (δ / 2) (segment ℝ p q), ∀ v ∈ Metric.closedBall (q - p) δ,
      z ∈ e.target ∧ 0 < A z v := fun z hz v hv => by
    rw [hS.cthickening_eq_biUnion_closedBall (by linarith)] at hz
    obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 hz
    have h1 := hsub (Metric.mem_cthickening_of_dist_le (z, v) (w, q - p) δ _
      (mk_mem_prod hw (mem_singleton _)) (max_le
        ((Metric.mem_closedBall.1 hzw).trans (by linarith)) (Metric.mem_closedBall.1 hv)))
    exact ⟨h1.1.1, h1.2⟩
  refine ⟨δ / 2, by linarith, Metric.cthickening (δ / 2) (segment ℝ p q), hS.cthickening,
    (convex_segment p q).cthickening _, fun z hz => (hmem z hz _
      (Metric.mem_closedBall_self hδ.le)).1, fun z hz => ?_, fun z hz => ?_,
    fun z hz p' hp' q' hq' => (hmem z hz _ ?_).2⟩
  · exact Metric.mem_cthickening_of_dist_le z p _ _ (left_mem_segment ℝ p q)
      (Metric.mem_ball.1 hz).le
  · exact Metric.mem_cthickening_of_dist_le z q _ _ (right_mem_segment ℝ p q)
      (Metric.mem_ball.1 hz).le
  · rw [Metric.mem_closedBall]
    refine (dist_sub_sub_le _ _ _ _).trans ?_
    have := Metric.mem_ball.1 hp'
    have := Metric.mem_ball.1 hq'
    linarith

/-- A density near a point of a chart is a multiple of a constant form there. -/
theorem IsDensityIn.exists_eq_smul {o : Manifold.Orientation (𝓡 3) M} {c x : M}
    {C : Set Space3} (hCt : C ⊆ (extChartAt (𝓡 3) c).target) {δ : ℝ}
    (hδC : Metric.ball (extChartAt (𝓡 3) c x) δ ⊆ C) {ε : ℝ} (hε : ε ≠ 0)
    (hν : ∀ z ∈ C, IsPositiveAt o (chartForm (𝓡 3) c fun _ => ε • volumeForm3)
      ((extChartAt (𝓡 3) c).symm z)) (hx : x ∈ (extChartAt (𝓡 3) c).source)
    {ρ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ}
    (hρ : IsDensityIn o ((extChartAt (𝓡 3) c).source ∩ extChartAt (𝓡 3) c ⁻¹'
      Metric.ball (extChartAt (𝓡 3) c x) δ) x ρ) :
    ∃ s : Space3 → ℝ, ContDiff ℝ ∞ s ∧ HasCompactSupport s ∧ (∀ z, 0 ≤ s z) ∧
      support s ⊆ Metric.ball (extChartAt (𝓡 3) c x) δ ∧ s (extChartAt (𝓡 3) c x) ≠ 0 ∧
      (∀ y ∈ (extChartAt (𝓡 3) c).source, ρ y =
        s (extChartAt (𝓡 3) c y) • chartForm (𝓡 3) c (fun _ => ε • volumeForm3) y) ∧
      ∀ y ∉ (extChartAt (𝓡 3) c).source, ρ y = 0 := by
  set e := extChartAt (𝓡 3) c
  obtain ⟨K, hK, hKU, hK0⟩ := hρ.exists_support
  let τ : Space3 → Space3 [⋀^Fin 3]→L[ℝ] ℝ :=
    indicator e.target (Manifold.formInChartB (𝓡 3) c ρ)
  have hτ : ContDiff ℝ ∞ τ := contDiff_indicator_formInChartB hρ.isSmoothForm hK
    (hKU.trans inter_subset_left) hK0
  let s : Space3 → ℝ := fun z => ε⁻¹ * τ z (EuclideanSpace.basisFun (Fin 3) ℝ)
  have hsτ : ∀ z, τ z = s z • ε • volumeForm3 := fun z => by
    rw [smul_smul, mul_comm (s z), mul_inv_cancel_left₀ hε]
    exact eq_smul_volumeForm3 _
  have hsupp : support s ⊆ Metric.ball (e x) δ := fun z hz => by
    have h1 : τ z ≠ 0 := fun h => hz (by simp [s, h])
    have h2 : z ∈ e.target := by
      by_contra h
      exact h1 (indicator_of_notMem h _)
    have h3 : e.symm z ∈ K := by
      by_contra h
      refine h1 ((indicator_of_mem h2 _).trans (ContinuousAlternatingMap.ext fun v => ?_))
      rw [Manifold.formInChart_apply, hK0 _ h]
      rfl
    have h4 := (hKU h3).2
    rwa [mem_preimage, e.right_inv h2] at h4
  have hρs : ∀ y ∈ e.source, ρ y = s (e y) • chartForm (𝓡 3) c (fun _ => ε • volumeForm3) y :=
    fun y hy => by
      rw [← chartForm_formInChartB c ρ hy]
      have h1 : Manifold.formInChartB (𝓡 3) c ρ (e y) = s (e y) • ε • volumeForm3 :=
        (indicator_of_mem (e.map_source hy) _).symm.trans (hsτ _)
      refine ContinuousAlternatingMap.ext fun v => ?_
      exact congrArg (fun a : Space3 [⋀^Fin 3]→L[ℝ] ℝ =>
        a fun i => tangentCoordChange (𝓡 3) y c y (v i)) h1
  refine ⟨s, ?_, .of_support_subset_isCompact (isCompact_closedBall _ _)
    (hsupp.trans Metric.ball_subset_closedBall), fun z => ?_, hsupp, fun h0 => ?_, hρs,
    fun y hy => hK0 y fun h => hy (hKU h).1⟩
  · exact contDiff_const.mul ((ContinuousAlternatingMap.apply ℝ Space3 ℝ
      (EuclideanSpace.basisFun (Fin 3) ℝ)).contDiff.comp hτ)
  · by_contra! hneg
    have hz : z ∈ C := hδC (hsupp hneg.ne)
    obtain ⟨b, hb⟩ := exists_positive_basis o (e.symm z)
    have h1 := hρ.isNonnegAt (e.symm z) b hb
    rw [hρs _ (e.map_target (hCt hz)), e.right_inv (hCt hz)] at h1
    exact (mul_neg_of_neg_of_pos hneg (hν z hz b hb)).not_ge h1
  · obtain ⟨b, hb⟩ := exists_positive_basis o x
    have h1 := hρ.isPositiveAt b hb
    rw [hρs _ hx, h0, zero_smul] at h1
    exact lt_irrefl _ h1

/-- Products of forms that are read in a chart. -/
theorem wedgeOne_eq_chartForm {c y : M} (hy : y ∈ (extChartAt (𝓡 3) c).source)
    (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    {σ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ}
    {θ : Space3 → Space3 [⋀^Fin 2]→L[ℝ] ℝ} (hσ : σ y = chartForm (𝓡 3) c θ y) :
    Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α σ y =
      chartForm (𝓡 3) c (fun z => Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ)
        (Manifold.formInChartB (𝓡 3) c α z) (θ z)) y := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [Manifold.wedgeOne_apply, hσ, ← chartForm_formInChartB c α hy]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans
    (Manifold.wedgeOneAt_apply (E := Space3) (ContinuousLinearMap.mul ℝ ℝ)
      (Manifold.formInChartB (𝓡 3) c α (extChartAt (𝓡 3) c y)) (θ (extChartAt (𝓡 3) c y))
      fun i => tangentCoordChange (𝓡 3) y c y (v i)).symm
  have h : (fun j => tangentCoordChange (𝓡 3) y c y (![v i] j)) =
      ![tangentCoordChange (𝓡 3) y c y (v i)] := funext fun j => by
    rw [Subsingleton.elim j 0]
    rfl
  rw [← h]
  rfl

/-- **Along a rise densities are carried.** -/
theorem IsRise.isCarried [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : Manifold.ContinuousInCharts (𝓡 3) α) {x y : M} (h : IsRise α x y) :
    IsCarried o α x y := by
  obtain ⟨c, hx, hy, h⟩ := h
  obtain ⟨δ, hδ, C, hC, hCc, hCt, hpC, hqC, hpos⟩ := exists_thickening hα h
  obtain ⟨ε, hε, hν⟩ := exists_isPositiveAt_smul_volumeForm3 (o := o) hCc.isPreconnected hCt
  set e := extChartAt (𝓡 3) c
  have hU : ∀ x' ∈ e.source, e.source ∩ e ⁻¹' Metric.ball (e x') δ ∈ 𝓝 x' := fun x' hx' =>
    inter_mem ((isOpen_extChartAt_source c).mem_nhds hx')
      ((continuousAt_extChartAt' hx').preimage_mem_nhds (Metric.ball_mem_nhds _ hδ))
  refine ⟨_, hU x hx, _, hU y hy, fun ρ ρ' hρ hρ' => ?_⟩
  obtain ⟨s, hs, hsc, hs0, hsB, hsx, hρs, hρ0⟩ := hρ.exists_eq_smul hCt hpC hε hν hx
  obtain ⟨r, hr, hrc, hr0, hrB, hry, hρr, hρ0'⟩ := hρ'.exists_eq_smul hCt hqC hε hν hy
  obtain ⟨θ, hθ, hθ0, hθd, hθp⟩ := exists_flux (E := Space3) (n := 2) finrank_euclideanSpace_fin
    hs hr hsc hrc hs0 hr0 ⟨_, hry⟩ hCc (hsB.trans hpC) (hrB.trans hqC) (ε • volumeForm3)
  obtain ⟨σ, hσ, hin, hout⟩ := exists_isSmoothForm_chartForm (I := 𝓡 3) hθ hC hCt hθ0
  have hw : ∀ x' ∈ e.source, e x' ∈ C → ∃ t : ℝ, 0 ≤ t ∧ (s (e x') ≠ 0 → 0 < t) ∧
      Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α σ x' =
        t • chartForm (𝓡 3) c (fun _ => ε • volumeForm3) x' := fun x' hx' hC' => by
    obtain ⟨t, ht, ht', hte⟩ := hθp (e x') (Manifold.formInChartB (𝓡 3) c α (e x'))
      fun p hp q hq => hpos _ hC' p (hsB hp) q (hrB hq)
    refine ⟨t, ht, ht', (wedgeOne_eq_chartForm hx' α (hin x' hx').1).trans
      (ContinuousAlternatingMap.ext fun v => ?_)⟩
    exact congrArg (fun a : Space3 [⋀^Fin 3]→L[ℝ] ℝ =>
      a fun i => tangentCoordChange (𝓡 3) x' c x' (v i)) hte
  have hw0 : ∀ x', σ x' = 0 → ∀ v,
      Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α σ x' v = 0 := fun x' h0 v => by
    rw [Manifold.wedgeOne_apply, h0]
    simp
  refine ⟨σ, hσ, fun x' b hb => ?_, fun b hb => ?_, ∫ z, r z, ∫ z, s z,
    hr.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hrc hr0 hry,
    hs.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hsc hs0 hsx,
    funext fun x' => ?_⟩
  · by_cases hx' : x' ∈ e.source
    · by_cases hC' : e x' ∈ C
      · obtain ⟨t, ht, -, hte⟩ := hw x' hx' hC'
        have h1 := hν _ hC'
        rw [e.left_inv hx'] at h1
        rw [hte]
        exact mul_nonneg ht (h1 b hb).le
      · refine (hw0 x' ((hin x' hx').1.trans (ContinuousAlternatingMap.ext fun v => ?_)) _).ge
        exact congrArg (fun a : Space3 [⋀^Fin 2]→L[ℝ] ℝ =>
          a fun i => tangentCoordChange (𝓡 3) x' c x' (v i)) (hθ0 _ hC')
    · exact (hw0 x' (hout x' hx').1 _).ge
  · have hC' : e x ∈ C := hpC (Metric.mem_ball_self hδ)
    obtain ⟨t, -, ht, hte⟩ := hw x hx hC'
    have h1 := hν _ hC'
    rw [e.left_inv hx] at h1
    rw [hte]
    exact mul_pos (ht hsx) (h1 b hb)
  · by_cases hx' : x' ∈ e.source
    · rw [(hin x' hx').2, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, hρs x' hx', hρr x' hx',
        smul_smul, smul_smul, ← sub_smul, modelWithCornersSelf_coe, range_id, extDerivWithin_univ]
      exact ContinuousAlternatingMap.ext fun v => congrArg (fun a : Space3 [⋀^Fin 3]→L[ℝ] ℝ =>
        a fun i => tangentCoordChange (𝓡 3) x' c x' (v i)) (hθd (e x'))
    · rw [(hout x' hx').2, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, hρ0 x' hx', hρ0' x' hx',
        smul_zero, smul_zero, sub_zero]

/-- A density in a smaller set. -/
theorem IsDensityIn.mono {o : Manifold.Orientation (𝓡 3) M} {U V : Set M} (hUV : U ⊆ V) {x : M}
    {ρ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ} (h : IsDensityIn o U x ρ) :
    IsDensityIn o V x ρ :=
  ⟨h.1, h.2, h.3, let ⟨K, hK, hKU, h0⟩ := h.4; ⟨K, hK, hKU.trans hUV, h0⟩⟩

/-- Densities exist near every point. -/
theorem exists_isDensityIn [T2Space M] (o : Manifold.Orientation (𝓡 3) M) {x : M} {U : Set M}
    (hU : U ∈ 𝓝 x) : ∃ ρ, IsDensityIn o U x ρ := by
  set e := extChartAt (𝓡 3) x
  have hx : x ∈ e.source := mem_extChartAt_source x
  have h1 : ∀ᶠ z in 𝓝 (e x), z ∈ e.target ∧ e.symm z ∈ U :=
    inter_mem ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
      ((continuousAt_extChartAt_symm x).preimage_mem_nhds (by rwa [extChartAt_to_inv]))
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h1
  obtain ⟨ε, -, hν⟩ := exists_isPositiveAt_smul_volumeForm3 (o := o)
    (convex_closedBall (e x) δ).isPreconnected fun z hz => (hball hz).1
  let f : ContDiffBump (e x) := ⟨δ / 2, δ, by linarith, by linarith⟩
  have hf0 : ∀ z ∉ Metric.closedBall (e x) δ, f z = 0 := fun z hz =>
    f.zero_of_le_dist (not_le.1 fun h => hz (Metric.mem_closedBall.2 h)).le
  obtain ⟨ρ, hρ, hin, hout⟩ := exists_isSmoothForm_chartForm (I := 𝓡 3) (c := x)
    (θ := fun z => f z • ε • volumeForm3) (f.contDiff.smul contDiff_const)
    (isCompact_closedBall (e x) δ) (fun z hz => (hball hz).1)
    fun z hz => by rw [hf0 z hz, zero_smul]
  have hin' : ∀ y ∈ e.source, ρ y = f (e y) • chartForm (𝓡 3) x (fun _ => ε • volumeForm3) y :=
    fun y hy => (hin y hy).1
  refine ⟨ρ, hρ, fun y b hb => ?_, fun b hb => ?_, e.symm '' Metric.closedBall (e x) δ,
    (isCompact_closedBall _ _).image_of_continuousOn
      ((continuousOn_extChartAt_symm x).mono fun z hz => (hball hz).1),
    image_subset_iff.2 fun z hz => (hball hz).2, fun y hy => ?_⟩
  · by_cases hy : y ∈ e.source
    · rw [hin' y hy]
      by_cases hC : e y ∈ Metric.closedBall (e x) δ
      · have h2 := hν _ hC
        rw [e.left_inv hy] at h2
        exact mul_nonneg f.nonneg (h2 b hb).le
      · rw [hf0 _ hC, zero_smul]
        rfl
    · rw [(hout y hy).1]
      rfl
  · have h2 := hν _ (Metric.mem_closedBall_self hδ.le)
    rw [e.left_inv hx] at h2
    rw [hin' x hx]
    exact mul_pos (f.pos_of_mem_ball (Metric.mem_ball_self hδ)) (h2 b hb)
  · by_cases hy' : y ∈ e.source
    · rw [hin' y hy', hf0 _ fun h => hy ⟨_, h, e.left_inv hy'⟩, zero_smul]
    · exact (hout y hy').1

/-- Being carried is transitive. -/
theorem IsCarried.trans [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {x y z : M} (h₁ : IsCarried o α x y)
    (h₂ : IsCarried o α y z) : IsCarried o α x z := by
  obtain ⟨U, hU, V, hV, h₁⟩ := h₁
  obtain ⟨V', hV', W, hW, h₂⟩ := h₂
  refine ⟨U, hU, W, hW, fun ρ ρ' hρ hρ' => ?_⟩
  obtain ⟨τ, hτ⟩ := exists_isDensityIn o (inter_mem hV hV')
  obtain ⟨σ₁, hσ₁, hn₁, hp₁, a₁, b₁, ha₁, hb₁, hd₁⟩ := h₁ ρ τ hρ (hτ.mono inter_subset_left)
  obtain ⟨σ₂, hσ₂, hn₂, -, a₂, b₂, ha₂, hb₂, hd₂⟩ := h₂ τ ρ' (hτ.mono inter_subset_right) hρ'
  have hw : ∀ (x' : M) v, Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α
      (σ₁ + (b₁ / a₂) • σ₂) x' v =
      Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α σ₁ x' v +
        b₁ / a₂ * Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α σ₂ x' v := fun x' v => by
    rw [Manifold.wedgeOne_add_right, Manifold.wedgeOne_smul_right]
    rfl
  have ht : 0 < b₁ / a₂ := div_pos hb₁ ha₂
  refine ⟨σ₁ + (b₁ / a₂) • σ₂, hσ₁.add (hσ₂.const_smul _), fun x' b hb => ?_, fun b hb => ?_,
    a₁, b₁ / a₂ * b₂, ha₁, mul_pos ht hb₂, ?_⟩
  · rw [hw]
    exact add_nonneg (hn₁ x' b hb) (mul_nonneg ht.le (hn₂ x' b hb))
  · rw [hw]
    exact add_pos_of_pos_of_nonneg (hp₁ b hb) (mul_nonneg ht.le (hn₂ x b hb))
  · rw [Manifold.extDeriv_add hσ₁ (hσ₂.const_smul _), Manifold.extDeriv_smul, hd₁, hd₂, smul_sub,
      smul_smul, smul_smul, div_mul_cancel₀ _ ha₂.ne']
    abel

/-- Along a chain of rises densities are carried. -/
theorem isCarried_of_transGen [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : Manifold.ContinuousInCharts (𝓡 3) α) {x y : M} (h : Relation.TransGen (IsRise α) x y) :
    IsCarried o α x y := by
  induction h with
  | single h => exact h.isCarried hα
  | tail _ h ih => exact ih.trans (h.isCarried hα)

/-- If densities near a point are carried back to the point, there is a closed form. -/
theorem IsCarried.exists_closed [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {x : M} (h : IsCarried o α x x) :
    ∃ σ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ, Manifold.IsSmoothForm (𝓡 3) σ ∧
      Manifold.extDeriv (𝓡 3) σ = 0 ∧
      (∀ z, IsNonnegAt o (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α σ) z) ∧
      IsPositiveAt o (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α σ) x := by
  obtain ⟨U, hU, V, hV, h⟩ := h
  obtain ⟨ρ, hρ⟩ := exists_isDensityIn o (inter_mem hU hV)
  obtain ⟨σ, hσ, hn, hp, a, b, -, -, hd⟩ := h ρ ρ (hρ.mono inter_subset_left)
    (hρ.mono inter_subset_right)
  refine ⟨σ, hσ, ?_, hn, hp⟩
  rw [hd, ← sub_smul]
  by_contra hne
  have hab : a - b ≠ 0 := fun h => hne (by rw [h, zero_smul])
  have h3 : 3 = finrank ℝ Space3 := finrank_euclideanSpace_fin.symm
  have h1 : Manifold.extDeriv (𝓡 3) ((a - b)⁻¹ • σ) = ρ := by
    rw [Manifold.extDeriv_smul, hd, ← sub_smul, smul_smul, inv_mul_cancel₀ hab, one_smul]
  have h2 : ρ = 0 := Manifold.eq_zero_of_integral_eq_zero o (h3 ▸ Nat.succ_pos 2) h3
    (fun y v hv => hρ.isNonnegAt y v hv) hρ.isSmoothForm.continuousInCharts
    (h1 ▸ Manifold.integral_extDeriv_eq_zero o h3 (hσ.const_smul _))
  obtain ⟨b, hb⟩ := exists_positive_basis o x
  have h4 := hρ.isPositiveAt b hb
  rw [h2] at h4
  exact lt_irrefl _ h4

/-- The product of a continuous one-form and a smooth form has continuous values on the frames
moved by the changes of coordinates. -/
theorem continuousAt_wedgeOne {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : Manifold.ContinuousInCharts (𝓡 3) α)
    {σ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ} (hσ : Manifold.IsSmoothForm (𝓡 3) σ)
    (x : M) (v : Fin 3 → Space3) :
    ContinuousAt (fun y => Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α σ y fun i =>
      tangentCoordChange (𝓡 3) x y y (v i)) x := by
  have hs := extChartAt_source_mem_nhds (I := 𝓡 3) x
  have h1 : ∀ i, ContinuousAt (fun y => α y ![tangentCoordChange (𝓡 3) x y y (v i)]) x :=
      fun i => by
    refine ((hα x fun _ => v i).continuousAt hs).congr (Eventually.of_forall fun y => ?_)
    refine congrArg (α y) (funext fun j => ?_)
    rw [Subsingleton.elim j 0]
    rfl
  refine ContinuousAt.congr (tendsto_finsetSum Finset.univ fun (i : Fin 3) _ => ((h1 i).mul
    ((hσ.continuousInCharts (𝓡 3) x (i.removeNth v)).continuousAt hs)).const_smul
      ((-1 : ℤ) ^ (i : ℕ)))
    (Eventually.of_forall fun y => (Manifold.wedgeOne_apply (ContinuousLinearMap.mul ℝ ℝ) α σ y
      fun i => tangentCoordChange (𝓡 3) x y y (v i)).symm)

/-- **The closed form.**  If there are closed chains of rises through all points of a closed
oriented three-manifold, then some closed two-form is positive on the kernel of `α`. -/
theorem exists_closed_isPositiveAt [T2Space M] [CompactSpace M] (o : Manifold.Orientation (𝓡 3) M)
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : Manifold.ContinuousInCharts (𝓡 3) α) (hr : ∀ x, Relation.TransGen (IsRise α) x x) :
    ∃ σ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ, Manifold.IsSmoothForm (𝓡 3) σ ∧
      Manifold.extDeriv (𝓡 3) σ = 0 ∧
      ∀ x, IsPositiveAt o (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α σ) x := by
  obtain ⟨σ, hσ, hd, -, hp⟩ : ∃ σ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ,
      Manifold.IsSmoothForm (𝓡 3) σ ∧ Manifold.extDeriv (𝓡 3) σ = 0 ∧
      (∀ z, IsNonnegAt o (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α σ) z) ∧
      ∀ z ∈ (univ : Set M),
        IsPositiveAt o (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α σ) z := by
    refine isCompact_univ.induction_on ?_ ?_ ?_ ?_
    · refine ⟨0, Manifold.isSmoothForm_zero, funext extDeriv_zero_apply, fun z b _ => ?_,
        fun z hz => hz.elim⟩
      rw [Manifold.wedgeOne_apply]
      simp
    · rintro S T hST ⟨σ, hσ, hd, hn, hp⟩
      exact ⟨σ, hσ, hd, hn, fun z hz => hp z (hST hz)⟩
    · rintro S T ⟨σ, hσ, hd, hn, hp⟩ ⟨σ', hσ', hd', hn', hp'⟩
      refine ⟨σ + σ', hσ.add hσ', by rw [Manifold.extDeriv_add hσ hσ', hd, hd', add_zero],
        fun z b hb => ?_, fun z hz b hb => ?_⟩ <;> rw [Manifold.wedgeOne_add_right]
      · exact add_nonneg (hn z b hb) (hn' z b hb)
      · rcases hz with hz | hz
        · exact add_pos_of_pos_of_nonneg (hp z hz b hb) (hn' z b hb)
        · exact add_pos_of_nonneg_of_pos (hn z b hb) (hp' z hz b hb)
    · intro x _
      obtain ⟨σ, hσ, hd, hn, hp⟩ := (isCarried_of_transGen (o := o) hα (hr x)).exists_closed
      exact ⟨_, mem_nhdsWithin_of_mem_nhds
        (eventually_isPositiveAt (continuousAt_wedgeOne hα hσ x) hp), σ, hσ, hd, hn,
        fun z hz => hz⟩
  exact ⟨σ, hσ, hd, fun x => hp x (mem_univ x)⟩

/-- Closed two-forms are exact when closed one-forms are. -/
theorem exists_extDeriv_eq_two [T2Space M] [CompactSpace M] (o : Manifold.Orientation (𝓡 3) M)
    (hH : ∀ η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ, Manifold.IsSmoothForm (𝓡 3) η →
      Manifold.extDeriv (𝓡 3) η = 0 → ∃ f : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 0]→L[ℝ] ℝ,
        Manifold.IsSmoothForm (𝓡 3) f ∧ Manifold.extDeriv (𝓡 3) f = η)
    {σ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ} (hσ : Manifold.IsSmoothForm (𝓡 3) σ)
    (hd : Manifold.extDeriv (𝓡 3) σ = 0) :
    ∃ β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ,
      Manifold.IsSmoothForm (𝓡 3) β ∧ Manifold.extDeriv (𝓡 3) β = σ := by
  have hfin : 3 = finrank ℝ (EuclideanSpace ℝ (Fin 3)) := finrank_euclideanSpace_fin.symm
  have hc : σ ∈ cocyclesOn (I := 𝓡 3) unrestricted univ 2 :=
    ⟨IsSmoothForm.mem_smoothFormsOn_unrestricted hσ univ, fun x _ => congrFun hd x⟩
  have hsmooth : ∀ {q : ℕ} {θ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin q]→L[ℝ] ℝ},
      θ ∈ smoothFormsOn (I := 𝓡 3) unrestricted univ q → Manifold.IsSmoothForm (𝓡 3) θ := fun hθ =>
    Manifold.isSmoothForm_of_forall_contDiffWithinAt fun x => (hθ x (mem_univ x)).1
  obtain ⟨β, hβ, hβd⟩ := mem_coboundariesOn_of_pairing_eq_zero (q := 1)
    (isDualityDetermined_of_isCompact (o := o) isCompact_univ) hfin hc fun θ hθ => by
      obtain ⟨g, hg, hgd⟩ := hH θ (hsmooth hθ.1) (funext fun x => hθ.2 x (mem_univ x))
      exact pairing_coboundary_eq_zero (isStokesPair_unrestricted o) hfin isOpen_univ hc
        ⟨g, ⟨IsSmoothForm.mem_smoothFormsOn_unrestricted hg univ, univ, isCompact_univ, subset_rfl,
          fun x hx => absurd (mem_univ x) hx⟩, fun x => congrFun hgd x⟩
  exact ⟨β, hsmooth hβ, funext fun x => hβd x (mem_univ x)⟩

/-- **The exact form.**  If there are closed chains of rises through all points of a closed
oriented three-manifold on which closed one-forms are exact, then some exact two-form is positive
on the kernel of `α`. -/
theorem exists_isPositiveAt_extDeriv [T2Space M] [CompactSpace M]
    (o : Manifold.Orientation (𝓡 3) M)
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : Manifold.ContinuousInCharts (𝓡 3) α) (hr : ∀ x, Relation.TransGen (IsRise α) x x)
    (hH : ∀ η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ, Manifold.IsSmoothForm (𝓡 3) η →
      Manifold.extDeriv (𝓡 3) η = 0 → ∃ f : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 0]→L[ℝ] ℝ,
        Manifold.IsSmoothForm (𝓡 3) f ∧ Manifold.extDeriv (𝓡 3) f = η) :
    ∃ β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ, Manifold.IsSmoothForm (𝓡 3) β ∧
      ∀ x, IsPositiveAt o (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α
        (Manifold.extDeriv (𝓡 3) β)) x := by
  obtain ⟨σ, hσ, hd, hp⟩ := exists_closed_isPositiveAt o hα hr
  obtain ⟨β, hβ, rfl⟩ := exists_extDeriv_eq_two o hH hσ hd
  exact ⟨β, hβ, hp⟩

end FurtherProofs.TautFoliation
