/-
The Riemannian metric of a bifold metric on a bifold without singular set.
-/
import Canon.Lemmas.GaugeAnalysis.WebElliptic.VolumeRatio
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-!
# The Riemannian metric of a bifold metric

Without singular set the Gram matrices of a bifold metric are those of one smooth Riemannian
metric of the manifold, whose volume measure has the density `√(det g_μν)` in the charts.

## Main definitions

* `GaugeAnalysis.bifoldRiemannMetric`: the metric.

## Main results

* `GaugeAnalysis.bifoldInner_chart`: its values in a chart.
* `GaugeAnalysis.pullbackDensity_bifoldRiemannMetric`: its volume density in a chart.
-/

open Bundle Filter Set InstantonWeb GaugeAnalysis.Marking
open scoped Manifold ContDiff Topology Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

variable {n : ℕ}

/-- The bilinear form of a matrix. -/
def gramForm (G : Matrix (Fin n) (Fin n) ℝ) : Coord n →L[ℝ] Coord n →L[ℝ] ℝ :=
  ∑ μ, ∑ ν, G μ ν • (EuclideanSpace.proj μ : Coord n →L[ℝ] ℝ).smulRight
    (EuclideanSpace.proj ν : Coord n →L[ℝ] ℝ)

/-- The value of the bilinear form of a matrix. -/
theorem gramForm_apply (G : Matrix (Fin n) (Fin n) ℝ) (u v : Coord n) :
    gramForm G u v = u.ofLp ⬝ᵥ (G *ᵥ v.ofLp) := by
  simp [gramForm, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_left_comm]

/-- The form of a positive definite matrix is symmetric. -/
theorem gramForm_comm {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (u v : Coord n) :
    gramForm G u v = gramForm G v u := by
  have hs : ∀ μ ν, G μ ν = G ν μ := fun μ ν => by simpa using (hG.1.apply μ ν).symm
  simp only [gramForm, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, PiLp.proj_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by rw [hs ν μ]; ring

/-- The form of a positive definite matrix is positive. -/
theorem gramForm_pos {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) {u : Coord n} (hu : u ≠ 0) :
    0 < gramForm G u u := by
  rw [gramForm_apply]
  have hu' : u.ofLp ≠ 0 := fun h => hu (WithLp.ofLp_injective 2 h)
  simpa using hG.dotProduct_mulVec_pos hu'

/-- The form of a matrix on the images of two vectors under a Jacobian. -/
theorem gramForm_fderiv (G : Matrix (Fin n) (Fin n) ℝ) (ψ : Coord n → Coord n) (x u v : Coord n) :
    gramForm G (fderiv ℝ ψ x u) (fderiv ℝ ψ x v) =
      gramForm ((jacobian ψ x)ᵀ * G * jacobian ψ x) u v := by
  have h : ∀ w : Coord n, (fderiv ℝ ψ x w).ofLp = jacobian ψ x *ᵥ w.ofLp := fun w => by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w]
    funext α
    simp [map_sum, map_smul, jacobian, Matrix.mulVec, dotProduct, mul_comm]
  simp only [gramForm_apply, h]
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec u.ofLp (jacobian ψ x)ᵀ, Matrix.vecMul_transpose]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Coord n) M] [IsManifold (𝓡 n) ∞ M]
  {A : BifoldAtlas n (𝓡 n) M (∅ : Set M)}

/-- The differential of a section as a map of the model space. -/
abbrev sectionDeriv (σ : ChartSection A) (p : M) : Coord n →L[ℝ] Coord n :=
  mfderiv (𝓡 n) (𝓡 n) σ.toFun p

/-- The differential of a chart as a map of the model space. -/
abbrev chartDeriv (i : A.Index) (x : Coord n) : Coord n →L[ℝ] Coord n :=
  mfderiv (𝓡 n) (𝓡 n) (A.chart i) x

omit [IsManifold (𝓡 n) ∞ M] in
/-- The differential of a chart is onto. -/
theorem surjective_chartDeriv {i : A.Index} {x : Coord n} (hx : x ∈ A.domain i) :
    Function.Surjective (chartDeriv (A := A) i x) :=
  (A.bijective_mfderiv i x hx (isFree_of_mem_domain hx)).2

/-- The metric in the frame of the model space, read through the chosen sections. -/
def bifoldInner (g : BifoldMetric A) (p : M) : Coord n →L[ℝ] Coord n →L[ℝ] ℝ :=
  let σ := (exists_chartSection_mem A p).choose
  (gramForm (g.gram σ.index (σ.toFun p))).bilinearComp (sectionDeriv σ p) (sectionDeriv σ p)

/-- **The metric in a chart**: its values on the images of two vectors are those of the Gram
matrix. -/
theorem bifoldInner_chart (g : BifoldMetric A) {i : A.Index} {x : Coord n} (hx : x ∈ A.domain i)
    (u v : Coord n) :
    bifoldInner g (A.chart i x) (chartDeriv i x u) (chartDeriv i x v) =
      gramForm (g.gram i x) u v := by
  have hp := (exists_chartSection_mem A (A.chart i x)).choose_spec
  unfold bifoldInner
  set σ := (exists_chartSection_mem A (A.chart i x)).choose
  have hr : x ∈ changeDomain σ i := ⟨hx, hp⟩
  have hσ : MDifferentiableAt (𝓡 n) (𝓡 n) σ.toFun (A.chart i x) :=
    (σ.contMDiffOn_toFun.contMDiffAt (σ.isOpen_baseSet.mem_nhds hp)).mdifferentiableAt (by simp)
  have hch : MDifferentiableAt (𝓡 n) (𝓡 n) (A.chart i) x :=
    (A.contMDiffAt_chart i x hx (isFree_of_mem_domain hx)).mdifferentiableAt (by simp)
  have hD : ∀ w : Coord n, sectionDeriv σ (A.chart i x)
      (chartDeriv i x w) = fderiv ℝ (chartChange σ i) x w := fun w => by
    have e := congrArg (fun L : Coord n →L[ℝ] Coord n => L w) (mfderiv_comp x hσ hch)
    simp only [mfderiv_eq_fderiv] at e
    exact e.symm
  have hlift := g.gram_lift i σ.index _ _ (isLift_chartChange σ i) x hr
  simp only [ContinuousLinearMap.bilinearComp_apply, hD]
  rw [gramForm_fderiv]
  exact congrArg (fun G => gramForm G u v) hlift

/-- The metric read through any section. -/
theorem bifoldInner_eq (g : BifoldMetric A) {σ : ChartSection A} {p : M} (hp : p ∈ σ.baseSet)
    (v w : Coord n) : bifoldInner g p v w =
      gramForm (g.gram σ.index (σ.toFun p)) (sectionDeriv σ p v) (sectionDeriv σ p w) := by
  have hi := σ.mapsTo hp
  obtain ⟨u₁, hu₁⟩ := surjective_chartDeriv hi v
  obtain ⟨u₂, hu₂⟩ := surjective_chartDeriv hi w
  have hσ : MDifferentiableAt (𝓡 n) (𝓡 n) σ.toFun (A.chart σ.index (σ.toFun p)) := by
    rw [σ.chart_toFun p hp]
    exact (σ.contMDiffOn_toFun.contMDiffAt (σ.isOpen_baseSet.mem_nhds hp)).mdifferentiableAt
      (by simp)
  have hD : ∀ u : Coord n, sectionDeriv σ p
      (chartDeriv σ.index (σ.toFun p) u) = u := fun u => by
    have h1 := mfderiv_comp (σ.toFun p) hσ
      ((A.contMDiffAt_chart _ _ hi (isFree_of_mem_domain hi)).mdifferentiableAt (by simp))
    have h2 : σ.toFun ∘ A.chart σ.index =ᶠ[𝓝 (σ.toFun p)] id := chartChange_self hp
    rw [h2.mfderiv_eq, mfderiv_id, σ.chart_toFun p hp] at h1
    exact (congrArg (fun L : Coord n →L[ℝ] Coord n => L u) h1).symm
  have key := bifoldInner_chart g hi u₁ u₂
  rw [σ.chart_toFun p hp] at key
  rw [← hu₁, ← hu₂, hD, hD]
  exact key

/-- The metric is positive. -/
theorem bifoldInner_pos (g : BifoldMetric A) (p : M) {v : Coord n} (hv : v ≠ 0) :
    0 < bifoldInner g p v v := by
  obtain ⟨i, x, hx, rfl⟩ := A.exists_chart p
  obtain ⟨u, rfl⟩ := surjective_chartDeriv hx v
  rw [bifoldInner_chart g hx]
  exact gramForm_pos (g.posDef_gram i x hx) fun h => hv (by rw [h]; exact map_zero _)

/-- The metric is symmetric. -/
theorem bifoldInner_comm (g : BifoldMetric A) (p : M) (v w : Coord n) :
    bifoldInner g p v w = bifoldInner g p w v := by
  have hp := (exists_chartSection_mem A p).choose_spec
  rw [bifoldInner_eq g hp, bifoldInner_eq g hp]
  exact gramForm_comm (g.posDef_gram _ _ (((exists_chartSection_mem A p).choose).mapsTo hp)) _ _

/-- The unit ball of a positive form is bounded. -/
theorem isVonNBounded_setOf_lt_one {Q : Coord n →L[ℝ] Coord n →L[ℝ] ℝ}
    (hQ : ∀ v, v ≠ 0 → 0 < Q v v) : Bornology.IsVonNBounded ℝ {v : Coord n | Q v v < 1} := by
  rcases subsingleton_or_nontrivial (Coord n) with hE | hE
  · exact (Bornology.isVonNBounded_singleton (0 : Coord n)).subset
      fun v _ => Subsingleton.elim v 0
  obtain ⟨v₁, hv₁, hmin⟩ := (isCompact_sphere (0 : Coord n) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one)
    (Q.continuous.clm_apply continuous_id).continuousOn
  have hm : 0 < Q v₁ v₁ := hQ v₁ fun h => by simp [h] at hv₁
  refine (NormedSpace.isVonNBounded_closedBall ℝ (Coord n) (Real.sqrt (Q v₁ v₁)⁻¹)).subset
    fun v hv => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  refine Real.le_sqrt_of_sq_le ?_
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have h := hmin (show ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Coord n) 1 by
    simp [norm_smul, inv_mul_cancel₀ hn.ne'])
  simp only [id, map_smul, smul_apply, smul_eq_mul, mem_ofPred_eq] at h hv
  rw [← one_div, le_div_iff₀ hm]
  have h' : Q v₁ v₁ * ‖v‖ ^ 2 ≤ Q v v := by
    rw [← le_div_iff₀ (by positivity)]
    calc Q v₁ v₁ ≤ _ := h
      _ = Q v v / ‖v‖ ^ 2 := by field_simp
  linarith

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The metric is smooth. -/
theorem contMDiff_bifoldInner (g : BifoldMetric A) :
    ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Coord n →L[ℝ] Coord n →L[ℝ] ℝ)) ∞ fun p : M =>
      TotalSpace.mk' (Coord n →L[ℝ] Coord n →L[ℝ] ℝ)
        (E := fun q : M => TangentSpace (𝓡 n) q →L[ℝ] TangentSpace (𝓡 n) q →L[ℝ] ℝ) p
        (bifoldInner g p :) := by
  intro p₀
  rw [contMDiffAt_section]
  set e := trivializationAt (Coord n) (TangentSpace (𝓡 n) (M := M)) p₀ with he
  obtain ⟨σ, hσ⟩ := exists_chartSection_mem A p₀
  have hs : ContMDiffAt (𝓡 n) (𝓡 n) ∞ σ.toFun p₀ :=
    σ.contMDiffOn_toFun.contMDiffAt (σ.isOpen_baseSet.mem_nhds hσ)
  let D : M → Coord n →L[ℝ] Coord n :=
    inTangentCoordinates (𝓡 n) (𝓡 n) id σ.toFun (mfderiv (𝓡 n) (𝓡 n) σ.toFun) p₀
  have hD : ContMDiffAt (𝓡 n) 𝓘(ℝ, Coord n →L[ℝ] Coord n) ∞ D p₀ := hs.mfderiv_const le_rfl
  have hG : ContMDiffAt (𝓡 n) 𝓘(ℝ, Coord n →L[ℝ] Coord n →L[ℝ] ℝ) ∞
      (fun p => gramForm (g.gram σ.index (σ.toFun p))) p₀ := by
    have h : ContDiffAt ℝ ∞ (fun y => gramForm (g.gram σ.index y)) (σ.toFun p₀) := by
      unfold gramForm
      exact ContDiffAt.sum fun μ _ => ContDiffAt.sum fun ν _ =>
        ((g.contDiffOn_gram σ.index μ ν).contDiffAt
          ((A.isOpen_domain _).mem_nhds (σ.mapsTo hσ))).smul contDiffAt_const
    exact h.contMDiffAt.comp p₀ hs
  have hflip : ContDiff ℝ ∞ (fun Q : Coord n →L[ℝ] Coord n →L[ℝ] ℝ => Q.flip) := by
    show ContDiff ℝ ∞ ⇑(ContinuousLinearMap.flipₗᵢ ℝ (Coord n) (Coord n) ℝ)
    exact LinearIsometryEquiv.contDiff _
  have hF : ContMDiffAt (𝓡 n) 𝓘(ℝ, Coord n →L[ℝ] Coord n →L[ℝ] ℝ) ∞
      (fun p => (((gramForm (g.gram σ.index (σ.toFun p))).comp (D p)).flip.comp (D p)).flip) p₀ :=
    hflip.contMDiff.contMDiffAt.comp p₀
      ((hflip.contMDiff.contMDiffAt.comp p₀ (hG.clm_comp hD)).clm_comp hD)
  refine hF.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (Coord n) p₀).open_source.mem_nhds (mem_chart_source (Coord n) p₀),
    σ.isOpen_baseSet.mem_nhds hσ] with p hp hp'
  ext v w
  simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, D, inTangentCoordinates,
    Trivialization.linearMapAt_apply, TangentSpace, hp, ← he, bifoldInner_eq g hp']

/-- The Riemannian metric of a bifold metric. -/
def bifoldRiemannMetric (g : BifoldMetric A) :
    ContMDiffRiemannianMetric (𝓡 n) ∞ (Coord n) (fun p : M => TangentSpace (𝓡 n) p) where
  inner p := (bifoldInner g p :)
  symm p v w := bifoldInner_comm g p v w
  pos p _ hv := bifoldInner_pos g p hv
  isVonNBounded p := isVonNBounded_setOf_lt_one fun _ hv => bifoldInner_pos g p hv
  contMDiff := contMDiff_bifoldInner g

/-- The Gram matrices of the metric in the charts are those of the bifold metric. -/
theorem pullbackGram_bifoldRiemannMetric (g : BifoldMetric A) {i : A.Index} {x : Coord n}
    (hx : x ∈ A.domain i) : pullbackGram (bifoldRiemannMetric g) i x = g.gram i x := by
  ext μ ν
  refine (bifoldInner_chart g hx _ _).trans ?_
  simp [gramForm_apply]

/-- The volume density of the metric in a chart is `√(det g_μν)`. -/
theorem pullbackDensity_bifoldRiemannMetric (g : BifoldMetric A) {i : A.Index} {x : Coord n}
    (hx : x ∈ A.domain i) :
    pullbackDensity (bifoldRiemannMetric g) i x = Real.sqrt (g.gram i x).det := by
  rw [pullbackDensity, pullbackGram_bifoldRiemannMetric g hx]

end GaugeAnalysis

end
