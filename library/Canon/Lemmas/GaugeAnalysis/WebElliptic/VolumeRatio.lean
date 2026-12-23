/-
The Riemannian measure of a manifold read in the charts of a bifold atlas without singular set.
-/
import Canon.Lemmas.Manifold.EllipticPatch.Volume
import Canon.Lemmas.GaugeAnalysis.WebFrameAlgebra
import Canon.Lemmas.GaugeAnalysis.WebElliptic.SectionChange

/-!
# Volume densities in the charts of a bifold

A metric of the manifold pulls back to each chart of a bifold atlas without singular set.  The
square roots of the determinants of its Gram matrices change by the absolute Jacobian, and the
Riemannian measure over an injective part of a chart is Lebesgue measure with this density.

## Main definitions

* `GaugeAnalysis.pullbackDensity`: the density in a chart.
* `GaugeAnalysis.sectionChart`: a section as a partial homeomorphism.

## Main results

* `GaugeAnalysis.pullbackDensity_lift`: the change of the density.
* `GaugeAnalysis.integral_eq_setIntegral_section`: integrals over a section.
-/

open Filter Set InstantonWeb GaugeAnalysis.Marking MeasureTheory Bundle
open scoped Manifold ContDiff Topology Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coord n) M]
  [IsManifold (𝓡 n) ∞ M]
  (G : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))
  {A : BifoldAtlas n (𝓡 n) M (∅ : Set M)}

/-- The Gram matrix of a metric of the manifold in a chart of the atlas. -/
def pullbackGram (i : A.Index) (x : Coord n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b => (G.inner (A.chart i x) : Coord n →L[ℝ] Coord n →L[ℝ] ℝ)
    (mfderiv (𝓡 n) (𝓡 n) (A.chart i) x (EuclideanSpace.single a 1))
    (mfderiv (𝓡 n) (𝓡 n) (A.chart i) x (EuclideanSpace.single b 1))

/-- The volume density of a metric of the manifold in a chart of the atlas. -/
def pullbackDensity (i : A.Index) (x : Coord n) : ℝ :=
  Real.sqrt (pullbackGram G i x).det

/-- The change of the Gram matrices. -/
theorem pullbackGram_lift {i j : A.Index} {U : Set (Coord n)} {ψ : Coord n → Coord n}
    (hl : A.IsLift i j U ψ) {r : Coord n} (hr : r ∈ U) :
    (jacobian ψ r)ᵀ * pullbackGram G j (ψ r) * jacobian ψ r = pullbackGram G i r := by
  set Gp : Coord n →L[ℝ] Coord n →L[ℝ] ℝ := G.inner (A.chart i r)
  set Dj : Coord n →L[ℝ] Coord n := mfderiv (𝓡 n) (𝓡 n) (A.chart j) (ψ r)
  have hψ : DifferentiableAt ℝ ψ r :=
    (hl.2.2.2.1.contDiffAt (hl.1.mem_nhds hr)).differentiableAt (by simp)
  have hD : ∀ a, (mfderiv (𝓡 n) (𝓡 n) (A.chart i) r (EuclideanSpace.single a 1) : Coord n) =
      ∑ ν, jacobian ψ r ν a • Dj (EuclideanSpace.single ν 1) := fun a => by
    have hj := (A.contMDiffAt_chart j (ψ r) (hl.2.2.1 hr)
      (isFree_of_mem_domain (hl.2.2.1 hr))).mdifferentiableAt (by simp)
    have he : A.chart i =ᶠ[𝓝 r] A.chart j ∘ ψ :=
      eventually_of_mem (hl.1.mem_nhds hr) fun y hy => (hl.2.2.2.2 y hy).symm
    have e : (mfderiv (𝓡 n) (𝓡 n) (A.chart i) r : Coord n →L[ℝ] Coord n) =
        Dj.comp (fderiv ℝ ψ r) := by
      rw [he.mfderiv_eq, ← mfderiv_eq_fderiv]
      exact mfderiv_comp r hj hψ.mdifferentiableAt
    rw [e]
    show Dj (fderiv ℝ ψ r (EuclideanSpace.single a 1)) = _
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr
      (fderiv ℝ ψ r (EuclideanSpace.single a 1))]
    simp [map_sum, map_smul, jacobian]
  have hj : ∀ ν κ, pullbackGram G j (ψ r) ν κ =
      Gp (Dj (EuclideanSpace.single ν 1)) (Dj (EuclideanSpace.single κ 1)) := fun ν κ => by
    have e := congrArg (fun p => (G.inner p : Coord n →L[ℝ] Coord n →L[ℝ] ℝ)
      (Dj (EuclideanSpace.single ν 1)) (Dj (EuclideanSpace.single κ 1))) (hl.2.2.2.2 r hr)
    exact e
  ext a b
  rw [show pullbackGram G i r a b = Gp (mfderiv (𝓡 n) (𝓡 n) (A.chart i) r
    (EuclideanSpace.single a 1)) (mfderiv (𝓡 n) (𝓡 n) (A.chart i) r
      (EuclideanSpace.single b 1)) from rfl, hD, hD]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hj, map_sum, map_smul, smul_eq_mul,
    sum_apply, smul_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun ν _ => by ring

/-- The change of the densities. -/
theorem pullbackDensity_lift {i j : A.Index} {U : Set (Coord n)} {ψ : Coord n → Coord n}
    (hl : A.IsLift i j U ψ) {r : Coord n} (hr : r ∈ U) :
    pullbackDensity G i r = |(jacobian ψ r).det| * pullbackDensity G j (ψ r) := by
  rw [pullbackDensity, pullbackDensity, ← pullbackGram_lift G hl hr, Matrix.det_mul,
    Matrix.det_mul, Matrix.det_transpose, show (jacobian ψ r).det *
      (pullbackGram G j (ψ r)).det * (jacobian ψ r).det =
      (jacobian ψ r).det ^ 2 * (pullbackGram G j (ψ r)).det by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- The part of a chart that a section parametrises. -/
def sectionTarget (σ : ChartSection A) : Set (Coord n) :=
  changeDomain σ σ.index ∩ {r | chartChange σ σ.index r = r}

/-- The part of a chart that a section parametrises is open. -/
theorem isOpen_sectionTarget (σ : ChartSection A) : IsOpen (sectionTarget σ) := by
  refine isOpen_iff_mem_nhds.2 fun r hr => ?_
  have e : σ.toFun (A.chart σ.index r) = r := hr.2
  have h := chartChange_self (σ := σ) hr.1.2
  rw [e] at h
  filter_upwards [(isOpen_changeDomain σ σ.index).mem_nhds hr.1, h] with y hy hy'
  exact ⟨hy, hy'⟩

/-- A section as a partial homeomorphism to its chart. -/
def sectionChart (σ : ChartSection A) : OpenPartialHomeomorph M (Coord n) where
  toFun := σ.toFun
  invFun := A.chart σ.index
  source := σ.baseSet
  target := sectionTarget σ
  map_source' p hp := ⟨toFun_mem_changeDomain hp hp,
    show σ.toFun (A.chart σ.index (σ.toFun p)) = σ.toFun p by rw [σ.chart_toFun p hp]⟩
  map_target' r hr := hr.1.2
  left_inv' p hp := σ.chart_toFun p hp
  right_inv' r hr := hr.2
  open_source := σ.isOpen_baseSet
  open_target := isOpen_sectionTarget σ
  continuousOn_toFun := σ.contMDiffOn_toFun.continuousOn
  continuousOn_invFun := (A.continuousOn_chart σ.index).mono fun _ hr => hr.1.1

/-- A section is a smooth chart. -/
theorem contMDiffOn_sectionChart (σ : ChartSection A) :
    ContMDiffOn (𝓡 n) (𝓡 n) ∞ (sectionChart σ) (sectionChart σ).source :=
  σ.contMDiffOn_toFun

/-- Its inverse is smooth. -/
theorem contMDiffOn_sectionChart_symm (σ : ChartSection A) :
    ContMDiffOn (𝓡 n) (𝓡 n) ∞ (sectionChart σ).symm (sectionChart σ).target := fun r hr =>
  (A.contMDiffAt_chart σ.index r hr.1.1 (isFree_of_mem_domain hr.1.1)).contMDiffWithinAt

/-- Over a section the density is the volume density of the section as a chart. -/
theorem pullbackDensity_eq_volDensity (σ : ChartSection A) (y : Coord n) :
    pullbackDensity G σ.index y = Riemannian.Coord.volDensity
      (Riemannian.AdmitsCompleteMetricWithCurvatureIn.chartMetric G.inner (sectionChart σ)) y := by
  unfold pullbackDensity Riemannian.Coord.volDensity
  congr 2

/-- The density is positive and smooth. -/
theorem contDiffOn_pullbackDensity (i : A.Index) :
    ContDiffOn ℝ ∞ (pullbackDensity G i) (A.domain i) ∧
      ∀ x ∈ A.domain i, 0 < pullbackDensity G i x := by
  have key : ∀ x ∈ A.domain i, ∃ V, IsOpen V ∧ x ∈ V ∧ ContDiffOn ℝ ∞ (pullbackDensity G i) V ∧
      ∀ y ∈ V, 0 < pullbackDensity G i y := fun x hx => by
    obtain ⟨σ, rfl, hp, hσx, -⟩ := exists_injOn_chartSection i hx
    have hg := Riemannian.isMetricOn_chartMetric_of_smooth G (contMDiffOn_sectionChart σ)
      (contMDiffOn_sectionChart_symm σ)
    refine ⟨sectionTarget σ, isOpen_sectionTarget σ, ⟨⟨hx, hp⟩, hσx⟩, ?_, fun y hy => ?_⟩
    · exact (Riemannian.Coord.contDiffOn_volDensity hg).congr
        fun y _ => pullbackDensity_eq_volDensity G σ y
    · rw [pullbackDensity_eq_volDensity]
      exact Riemannian.Coord.volDensity_pos hg hy
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨V, hV, hxV, h, -⟩ := key x hx
    exact (h.contDiffAt (hV.mem_nhds hxV)).contDiffWithinAt
  · obtain ⟨V, -, hxV, -, h⟩ := key x hx
    exact h x hxV

variable [MeasurableSpace M] [BorelSpace M]

/-- Integrals of functions supported over a section are integrals in its chart. -/
theorem integral_eq_setIntegral_section (σ : ChartSection A) {f : M → ℝ} (hf : Continuous f)
    (hs : Function.support f ⊆ σ.baseSet) :
    ∫ p, f p ∂Riemannian.volumeMeasure G =
      ∫ x in sectionTarget σ, pullbackDensity G σ.index x * f (A.chart σ.index x) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (sectionChart σ).source)
    fun p hp => Function.notMem_support.1 fun h => hp (hs h),
    Riemannian.volumeMeasure_restrict_source_eq G (contMDiffOn_sectionChart_symm σ),
    Riemannian.chartVolumeMeasure]
  have hT : MeasurableSet (sectionChart σ).target := (sectionChart σ).open_target.measurableSet
  rw [restrict_withDensity hT, integral_map]
  · have hm : AEMeasurable (fun y => Riemannian.chartVolumeDensity G (sectionChart σ) y)
        (volume.restrict (sectionTarget σ)) :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        ((contDiffOn_pullbackDensity G σ.index).1.continuousOn.mono
          (fun y hy => hy.1.1) |>.aemeasurable hT)
    refine (integral_withDensity_eq_integral_toReal_smul₀ hm
      (ae_of_all _ fun y => ENNReal.ofReal_lt_top) _).trans (setIntegral_congr_fun hT fun y hy => ?_)
    show (ENNReal.ofReal (pullbackDensity G σ.index y)).toReal • f (A.chart σ.index y) = _
    rw [ENNReal.toReal_ofReal ((contDiffOn_pullbackDensity G σ.index).2 y hy.1.1).le]
    rfl
  · exact ((sectionChart σ).continuousOn_symm.aemeasurable hT).mono_ac
      (withDensity_absolutelyContinuous _ _)
  · exact hf.aestronglyMeasurable

end GaugeAnalysis

end
