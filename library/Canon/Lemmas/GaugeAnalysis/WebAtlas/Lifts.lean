/-
Changes of charts of three-dimensional bifold atlases: comparison, determinants, and metrics.
-/
import Canon.InstantonFloer.Webs.FloerComplex
import Canon.Lemmas.GaugeAnalysis.WebAtlas.Signs

/-!
# Lifts of changes of charts

Two lifts of one change of charts differ at each free point by an element of the local group, so
they have the same pulled back Euclidean Gram matrix and the same Jacobian determinant
everywhere.  Hence a change of charts has invertible Jacobian also at singular points, an atlas
whose changes preserve orientation at free points is oriented, and a finite family of bump
functions that are smooth in all charts gives a bifold metric.

## Main results

* `GaugeAnalysis.WebAtlas.det_lift_ne_zero`: lifts are immersions.
* `GaugeAnalysis.WebAtlas.isOriented_of_free`: orientation from the free points.
* `GaugeAnalysis.WebAtlas.nonempty_metric`: a metric from bump functions.
-/

open scoped ContDiff Topology Matrix Manifold
open Set Filter InstantonWeb InstantonWeb.FlatModel

noncomputable section

namespace GaugeAnalysis.WebAtlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}
  {A : BifoldAtlas 3 I M S}

theorem jacobian_comp {φ ψ : E3 → E3} {r : E3} (hφ : DifferentiableAt ℝ φ (ψ r))
    (hψ : DifferentiableAt ℝ ψ r) :
    jacobian (fun q => φ (ψ q)) r = jacobian φ (ψ r) * jacobian ψ r := by
  have key : ∀ (L : E3 →L[ℝ] E3) (v : E3) (a : Fin 3),
      L v a = ∑ c, L (EuclideanSpace.single c 1) a * v c := by
    intro L v a
    have hv : v = ∑ c, v c • EuclideanSpace.single c (1 : ℝ) := coord_ext fun k => by
      simp [Pi.single_apply]
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  ext a b
  simp only [jacobian, Matrix.of_apply, Matrix.mul_apply]
  rw [fderiv_fun_comp r hφ hψ, ContinuousLinearMap.comp_apply]
  exact key _ _ a

theorem jacobian_congr {φ ψ : E3 → E3} {r : E3} (e : φ =ᶠ[𝓝 r] ψ) :
    jacobian φ r = jacobian ψ r := by
  ext a b
  simp [jacobian, e.fderiv_eq]

theorem jacobian_fun_id (r : E3) : jacobian (fun q : E3 => q) r = 1 := FlatModel.jacobian_id r

theorem continuousOn_jacobian {ψ : E3 → E3} {U : Set E3} (hU : IsOpen U)
    (hψ : ContDiffOn ℝ ∞ ψ U) (a b : Fin 3) : ContinuousOn (fun q => jacobian ψ q a b) U :=
  (PiLp.continuous_apply 2 _ a).comp_continuousOn
    ((hψ.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const)

theorem contDiffOn_jacobian {ψ : E3 → E3} {U : Set E3} (hU : IsOpen U)
    (hψ : ContDiffOn ℝ ∞ ψ U) (a b : Fin 3) : ContDiffOn ℝ ∞ (fun q => jacobian ψ q a b) U :=
  contDiffOn_euclidean.1
    ((hψ.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const) a

section Lift

variable {i j l : A.Index} {U : Set E3} {ψ : E3 → E3} {r : E3}

theorem lift_differentiableAt (h : A.IsLift i j U ψ) (hr : r ∈ U) : DifferentiableAt ℝ ψ r :=
  ((h.2.2.2.1.differentiableOn (by simp)) r hr).differentiableAt (h.1.mem_nhds hr)

theorem isLift_mono (h : A.IsLift i j U ψ) {V : Set E3} (hV : IsOpen V) (hVU : V ⊆ U) :
    A.IsLift i j V ψ :=
  ⟨hV, hVU.trans h.2.1, fun _ hx => h.2.2.1 (hVU hx), h.2.2.2.1.mono hVU,
    fun x hx => h.2.2.2.2 x (hVU hx)⟩

theorem isLift_refl (i : A.Index) : A.IsLift i i (A.domain i) fun q => q :=
  ⟨A.isOpen_domain i, subset_rfl, fun _ h => h, contDiffOn_id, fun _ _ => rfl⟩

/-- Lifts compose. -/
theorem isLift_comp (h : A.IsLift i j U ψ) {V : Set E3} {φ : E3 → E3} (h' : A.IsLift j l V φ) :
    A.IsLift i l (U ∩ ψ ⁻¹' V) fun q => φ (ψ q) :=
  ⟨h.2.2.2.1.continuousOn.isOpen_inter_preimage h.1 h'.1, inter_subset_left.trans h.2.1,
    fun _ hx => h'.2.2.1 hx.2,
    h'.2.2.2.1.comp (h.2.2.2.1.mono inter_subset_left) fun _ hx => hx.2,
    fun x hx => (h'.2.2.2.2 (ψ x) hx.2).trans (h.2.2.2.2 x hx.1)⟩

theorem isFree_lift (h : A.IsLift i j U ψ) (hr : r ∈ U) :
    IsFree (A.axes j) (ψ r) ↔ IsFree (A.axes i) r := by
  rw [← not_iff_not, ← A.chart_mem_iff j _ (h.2.2.1 hr), ← A.chart_mem_iff i _ (h.2.1 hr),
    h.2.2.2.2 r hr]

/-- Near a free point two lifts differ by one element of the local group. -/
theorem exists_sign_of_free (h : A.IsLift i j U ψ) {φ : E3 → E3} (h' : A.IsLift i j U φ)
    (hr : r ∈ U) (hf : IsFree (A.axes i) r) :
    ∃ s ∈ signGroup (A.axes j), φ =ᶠ[𝓝 r] fun q => signAct s (ψ q) := by
  classical
  have hcs : ∀ q ∈ U, ∃ s ∈ signGroup (A.axes j), φ q = signAct s (ψ q) := fun q hq =>
    (A.chart_eq_iff j _ (h.2.2.1 hq) _ (h'.2.2.1 hq)).1
      ((h.2.2.2.2 q hq).trans (h'.2.2.2.2 q hq).symm)
  obtain ⟨s, hs, he⟩ := hcs r hr
  refine ⟨s, hs, ?_⟩
  have hne : ∀ t ∈ signGroup (A.axes j), t ≠ s → φ r ≠ signAct t (ψ r) := by
    intro t ht hts e
    have hfix : signAct (s * t) (ψ r) = ψ r := by
      rw [← signAct_signAct, ← e, he, signAct_self]
    have h1 := (isFree_lift h hr).2 hf _ (signGroup_mul hs ht) hfix
    refine hts (funext fun k => ?_)
    have := congrFun h1 k
    rcases Int.units_eq_one_or (s k) with a | a <;> rcases Int.units_eq_one_or (t k) with b | b <;>
      simp [a, b] at this ⊢
  have hev : ∀ᶠ q in 𝓝 r, ∀ t ∈ signGroup (A.axes j), t ≠ s → φ q ≠ signAct t (ψ q) := by
    simp only [eventually_all]
    intro t ht hts
    have hφ : ContinuousAt φ r := h'.2.2.2.1.continuousOn.continuousAt (h.1.mem_nhds hr)
    have hψ : ContinuousAt (fun q => signAct t (ψ q)) r :=
      (continuous_signAct t).continuousAt.comp (h.2.2.2.1.continuousOn.continuousAt (h.1.mem_nhds hr))
    exact ((hφ.sub hψ).eventually_ne (sub_ne_zero.2 (hne t ht hts))).mono fun q hq e =>
      hq (sub_eq_zero.2 e)
  filter_upwards [hev, h.1.mem_nhds hr] with q hq hqU
  obtain ⟨t, ht, hte⟩ := hcs q hqU
  by_cases hts : t = s
  · subst hts; exact hte
  · exact absurd hte (hq t ht hts)

/-- Two lifts of a change of charts have the same Gram matrix and the same determinant. -/
theorem jacobian_compare (h : A.IsLift i j U ψ) {φ : E3 → E3} (h' : A.IsLift i j U φ)
    (hr : r ∈ U) :
    (jacobian φ r)ᵀ * jacobian φ r = (jacobian ψ r)ᵀ * jacobian ψ r ∧
      (jacobian φ r).det = (jacobian ψ r).det := by
  have hfree : ∀ q ∈ U, IsFree (A.axes i) q →
      (jacobian φ q)ᵀ * jacobian φ q = (jacobian ψ q)ᵀ * jacobian ψ q ∧
        (jacobian φ q).det = (jacobian ψ q).det := by
    intro q hq hf
    obtain ⟨s, hs, e⟩ := exists_sign_of_free h h' hq hf
    rw [jacobian_congr e, jacobian_comp ((contDiff_signAct s).differentiable (by simp) _)
      (lift_differentiableAt h hq)]
    refine ⟨?_, by rw [Matrix.det_mul, det_jacobian_signAct hs, one_mul]⟩
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (jacobian ψ q),
      jacobian_signAct_orth, Matrix.one_mul]
  have hcφ := continuousOn_jacobian h.1 h'.2.2.2.1
  have hcψ := continuousOn_jacobian h.1 h.2.2.2.1
  have hcp : ∀ {f : E3 → Matrix (Fin 3) (Fin 3) ℝ},
      (∀ a b, ContinuousOn (fun q => f q a b) U) → ∀ a b,
      ContinuousOn (fun q => ((f q)ᵀ * f q) a b) U := by
    intro f hf a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact continuousOn_finsetSum _ fun c _ => (hf c a).mul (hf c b)
  have hcd : ∀ {f : E3 → Matrix (Fin 3) (Fin 3) ℝ},
      (∀ a b, ContinuousOn (fun q => f q a b) U) → ContinuousOn (fun q => (f q).det) U := by
    intro f hf
    simp only [Matrix.det_fin_three]
    fun_prop
  refine ⟨?_, eqOn_of_free h.1 (hcd hcφ) (hcd hcψ) (fun q hq hf => (hfree q hq hf).2) hr⟩
  ext a b
  exact eqOn_of_free h.1 (hcp hcφ a b) (hcp hcψ a b)
    (fun q hq hf => by rw [(hfree q hq hf).1]) hr

/-- The Jacobian of a lift is invertible, also at singular points. -/
theorem det_lift_ne_zero (h : A.IsLift i j U ψ) (hr : r ∈ U) : (jacobian ψ r).det ≠ 0 := by
  obtain ⟨V, φ, hV, hrV, hVj, -, hmap, hφ, hc⟩ :=
    A.exists_lift j i (ψ r) (h.2.2.1 hr) r (h.2.1 hr) (h.2.2.2.2 r hr)
  have h' : A.IsLift j i V φ := ⟨hV, hVj, hmap, hφ, hc⟩
  have hcomp := isLift_comp h h'
  have hid := isLift_mono (isLift_refl (A := A) i) hcomp.1 hcomp.2.1
  have e := (jacobian_compare hid hcomp ⟨hr, hrV⟩).2
  rw [jacobian_comp (lift_differentiableAt h' hrV) (lift_differentiableAt h hr),
    jacobian_fun_id, Matrix.det_one, Matrix.det_mul] at e
  intro h0
  rw [h0, mul_zero] at e
  exact zero_ne_one e

/-- An atlas whose changes of charts preserve orientation at free points is oriented. -/
theorem isOriented_of_free
    (hpos : ∀ i j U ψ, A.IsLift i j U ψ → ∀ r ∈ U, IsFree (A.axes i) r →
      0 < (jacobian ψ r).det) : A.IsOriented := by
  intro i j U ψ h r hr
  refine lt_of_le_of_ne ?_ (det_lift_ne_zero h hr).symm
  have hc : ContinuousOn (fun q => (jacobian ψ q).det) U := by
    have := continuousOn_jacobian h.1 h.2.2.2.1
    simp only [Matrix.det_fin_three]
    fun_prop
  have habs := eqOn_of_free (S := A.axes i) h.1 hc hc.abs
    (fun q hq hf => (abs_of_pos (hpos i j U ψ h q hq hf)).symm) hr
  rw [show (jacobian ψ r).det = |(jacobian ψ r).det| from habs]
  exact abs_nonneg _

end Lift

section Metric

variable (A)

/-- The Euclidean Gram matrix of the chart `j`, pulled back to the chart `i` by any lift. -/
def pulledGram (i j : A.Index) (x : E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  open Classical in
  if h : ∃ p : Set E3 × (E3 → E3), A.IsLift i j p.1 p.2 ∧ x ∈ p.1 then
    (jacobian h.choose.2 x)ᵀ * jacobian h.choose.2 x
  else 0

theorem pulledGram_eq {i j : A.Index} {U : Set E3} {ψ : E3 → E3} {x : E3}
    (h : A.IsLift i j U ψ) (hx : x ∈ U) :
    pulledGram A i j x = (jacobian ψ x)ᵀ * jacobian ψ x := by
  have he : ∃ p : Set E3 × (E3 → E3), A.IsLift i j p.1 p.2 ∧ x ∈ p.1 := ⟨(U, ψ), h, hx⟩
  rw [pulledGram, dif_pos he]
  obtain ⟨hc, hxc⟩ := he.choose_spec
  exact (jacobian_compare (isLift_mono h (h.1.inter hc.1) inter_subset_left)
    (isLift_mono hc (h.1.inter hc.1) inter_subset_right) ⟨hx, hxc⟩).1

theorem exists_isLift {i j : A.Index} {x : E3} (hx : x ∈ A.domain i)
    (h : A.chart i x ∈ A.chart j '' A.domain j) :
    ∃ U ψ, A.IsLift i j U ψ ∧ x ∈ U := by
  obtain ⟨y, hy, he⟩ := h
  obtain ⟨U, ψ, hU, hxU, hUi, -, hm, hψ, hc⟩ := A.exists_lift i j x hx y hy he.symm
  exact ⟨U, ψ, ⟨hU, hUi, hm, hψ, hc⟩, hxU⟩

/-- Non-negative functions on `M`, smooth in all the charts, supported in images of charts and
not all zero at any point, give a bifold metric: the sum of the Euclidean metrics of their
charts. -/
theorem nonempty_metric {ι : Type*} [Fintype ι] (idx : ι → A.Index) (χ : ι → M → ℝ)
    (hχ : ∀ a p, 0 ≤ χ a p) (hcov : ∀ p, ∃ a, 0 < χ a p)
    (hsupp : ∀ a, tsupport (χ a) ⊆ A.chart (idx a) '' A.domain (idx a))
    (hsm : ∀ a i, ContDiffOn ℝ ∞ (fun x => χ a (A.chart i x)) (A.domain i)) :
    Nonempty (BifoldMetric A) := by
  refine ⟨{
    gram := fun i x => ∑ a, χ a (A.chart i x) • pulledGram A i (idx a) x
    contDiffOn_gram := fun i μ ν => ?_
    posDef_gram := fun i x hx => ?_
    gram_lift := fun i j U ψ h r hr => ?_ }⟩
  · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine ContDiffOn.sum fun a _ => fun x hx => ContDiffAt.contDiffWithinAt ?_
    by_cases hmem : A.chart i x ∈ tsupport (χ a)
    · obtain ⟨U, ψ, h, hxU⟩ := exists_isLift A hx (hsupp a hmem)
      have e : (fun q => χ a (A.chart i q) * pulledGram A i (idx a) q μ ν) =ᶠ[𝓝 x]
          fun q => χ a (A.chart i q) * ((jacobian ψ q)ᵀ * jacobian ψ q) μ ν := by
        filter_upwards [h.1.mem_nhds hxU] with q hq
        rw [pulledGram_eq A h hq]
      refine ContDiffAt.congr_of_eventuallyEq ?_ e
      refine ((hsm a i).contDiffAt ((A.isOpen_domain i).mem_nhds hx)).mul ?_
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      have hj := fun c d => (contDiffOn_jacobian h.1 h.2.2.2.1 c d).contDiffAt (h.1.mem_nhds hxU)
      exact ContDiffAt.sum fun c _ => (hj c μ).mul (hj c ν)
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have hc : ContinuousAt (A.chart i) x :=
        (A.continuousOn_chart i).continuousAt ((A.isOpen_domain i).mem_nhds hx)
      filter_upwards [hc.preimage_mem_nhds ((isClosed_tsupport _).isOpen_compl.mem_nhds hmem)] with
        q hq
      rw [image_eq_zero_of_notMem_tsupport hq, zero_mul]
  · classical
    obtain ⟨a, ha⟩ := hcov (A.chart i x)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    refine Matrix.PosDef.add_posSemidef ?_ (Matrix.posSemidef_sum _ fun b _ => ?_)
    · obtain ⟨U, ψ, h, hxU⟩ := exists_isLift A hx (hsupp a (subset_tsupport _ ha.ne'))
      rw [pulledGram_eq A h hxU]
      refine Matrix.PosDef.smul ?_ ha
      have hu : IsUnit (jacobian ψ x) :=
        (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (det_lift_ne_zero h hxU))
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.PosDef.conjTranspose_mul_self (jacobian ψ x) (Matrix.mulVec_injective_iff_isUnit.2 hu)
    · refine Matrix.PosSemidef.smul ?_ (hχ b _)
      rw [pulledGram]
      split_ifs
      · simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.posSemidef_conjTranspose_mul_self (jacobian _ x)
      · exact Matrix.PosSemidef.zero
  · simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [h.2.2.2.2 r hr]
    by_cases h0 : χ a (A.chart i r) = 0
    · simp [h0]
    congr 1
    obtain ⟨V, φ, h', hV⟩ := exists_isLift A (i := j) (h.2.2.1 hr)
      (hsupp a (subset_tsupport _ (h.2.2.2.2 r hr ▸ h0)))
    rw [pulledGram_eq A h' hV, pulledGram_eq A (isLift_comp h h') ⟨hr, hV⟩,
      jacobian_comp (lift_differentiableAt h' hV) (lift_differentiableAt h hr)]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]

end Metric

end GaugeAnalysis.WebAtlas

end
