/-
Derivatives of functions on a complex surface in charts.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.Covers
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Derivatives in complex charts

The derivatives of real functions on a complex surface, read in its charts, which are complex linear
on the tangent spaces.

## Main definition

* `FurtherProofs.ContactClass.Stein.realDeriv f x`: the derivative on the model space.

## Main results

* `FurtherProofs.ContactClass.Stein.exists_chartDeriv`: the derivative in a chart.
* `FurtherProofs.ContactClass.Stein.exists_norm_realDeriv_chart_le`: a bound for the derivatives
  of the charts on a compact set of tangent vectors.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter

noncomputable section

namespace FurtherProofs.ContactClass.Stein

variable {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V]

/-- The derivative of a function on a complex surface, on the model space. -/
def realDeriv {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : V → W) (x : V) :
    ℂ × ℂ →L[ℝ] W :=
  mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, W) f x

/-- A tangent vector as a vector of the model space. -/
def modelVector (p : TangentBundle 𝓘(ℝ, ℂ × ℂ) V) : ℂ × ℂ :=
  p.snd

/-- A derivative over the complex numbers is one over the real numbers. -/
theorem hasMFDerivAt_restrictScalars {E E' X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [TopologicalSpace X] [ChartedSpace E X]
    [TopologicalSpace Y] [ChartedSpace E' Y] {f : X → Y} {x : X} {f' : E →L[ℂ] E'}
    (h : HasMFDerivAt 𝓘(ℂ, E) 𝓘(ℂ, E') f x f') :
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E') f x (f'.restrictScalars ℝ) := by
  have h2 : HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℂ, E) 𝓘(ℂ, E') x f) f'
      (Set.range 𝓘(ℂ, E)) (extChartAt 𝓘(ℂ, E) x x) := h.2
  exact ⟨h.1, h2.restrictScalars ℝ⟩

/-- **Derivatives in a complex chart.** -/
theorem exists_chartDeriv {φ : OpenPartialHomeomorph V (ℂ × ℂ)}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ × ℂ) ω V) {x : V} (hx : x ∈ φ.source) :
    ∃ Λ : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ), (∀ v, realDeriv φ x v = Λ v) ∧
      ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {F : V → W},
        ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, W) ∞ F →
          ∀ v, realDeriv F x v = fderiv ℝ (F ∘ φ.symm) (φ x) (Λ v) := by
  have he : φ.MDifferentiable 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp)⟩
  have h1 := hasMFDerivAt_restrictScalars (he.mdifferentiableAt hx).hasMFDerivAt
  refine ⟨he.mfderiv hx, fun v => by rw [realDeriv, h1.mfderiv]; rfl, fun {W} _ _ {F} hF v => ?_⟩
  have h2 : F =ᶠ[𝓝 x] (F ∘ φ.symm) ∘ φ := by
    filter_upwards [φ.open_source.mem_nhds hx] with y hy
    simp [φ.left_inv hy]
  have h3 : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, W) (F ∘ φ.symm) (φ x) :=
    (hF.contMDiffAt.comp _ (contMDiffAt_symm_of_mem_maximalAtlas (mem_maximalAtlas_real hφ)
      (φ.map_source hx))).mdifferentiableAt (by simp)
  have h4 := (h3.hasMFDerivAt.comp x h1).mfderiv
  rw [realDeriv, h2.mfderiv_eq, h4, mfderiv_eq_fderiv]
  rfl

/-- The derivative of a chart is continuous on the tangent bundle. -/
theorem continuousOn_realDeriv_chart [IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ V]
    {φ : OpenPartialHomeomorph V (ℂ × ℂ)} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ × ℂ) ∞ V) :
    ContinuousOn (fun p : TangentBundle 𝓘(ℝ, ℂ × ℂ) V => realDeriv φ p.proj (modelVector p))
      {p | p.proj ∈ φ.source} := by
  have h1 := (contMDiffOn_of_mem_maximalAtlas hφ).continuousOn_tangentMapWithin (by simp)
    φ.open_source.uniqueMDiffOn
  have h2 : Continuous fun q : TangentBundle 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) => (q.snd : ℂ × ℂ) :=
    continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ × ℂ)).continuous
  refine (h2.comp_continuousOn h1).congr fun p hp => ?_
  exact (congrFun (congrArg DFunLike.coe (mfderivWithin_of_isOpen φ.open_source hp)) p.snd).symm

/-- A bound for the derivatives of the charts on a compact set of tangent vectors with
`dρ (i v) < 0`. -/
theorem exists_norm_realDeriv_chart_le [T2Space V] [IsManifold 𝓘(ℂ, ℂ × ℂ) ω V] {ρ : V → ℝ} {c : ℝ}
    (hρ : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ ρ) (A : PotentialAtlas ρ c)
    {S : Set (TangentBundle 𝓘(ℝ, ℂ × ℂ) V)} (hS : IsCompact S)
    (hneg : ∀ p ∈ S, realDeriv ρ p.proj (Complex.I • modelVector p) < 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ p ∈ S, ∀ i : Fin A.card, p.proj ∈ (A.chart i).source →
      ‖A.chart i p.proj‖ ≤ 1 → ‖realDeriv (A.chart i) p.proj (modelVector p)‖ ≤
        K * -realDeriv ρ p.proj (Complex.I • modelVector p) := by
  have key : ∀ i : Fin A.card, ∃ K : ℝ, ∀ p ∈ S, p.proj ∈ (A.chart i).source →
      ‖A.chart i p.proj‖ ≤ 1 → ‖realDeriv (A.chart i) p.proj (modelVector p)‖ /
        -realDeriv ρ p.proj (Complex.I • modelVector p) ≤ K := fun i => by
    have hball : closedBall (0 : ℂ × ℂ) 1 ⊆ closedBall 0 4 :=
      closedBall_subset_closedBall (by norm_num)
    have hC : IsClosed ((A.chart i).symm '' closedBall 0 1) :=
      ((isCompact_closedBall _ _).image_of_continuousOn ((A.chart i).continuousOn_symm.mono
        (hball.trans (A.subset_target i)))).isClosed
    set S' : Set (TangentBundle 𝓘(ℝ, ℂ × ℂ) V) :=
      S ∩ {p | p.proj ∈ (A.chart i).symm '' closedBall 0 1}
    have hSi : IsCompact S' := hS.inter_right (hC.preimage (FiberBundle.continuous_proj _ _))
    have hsrc : ∀ p ∈ S',
        p.proj ∈ (A.chart i).source ∧ A.chart i p.proj ∈ closedBall (0 : ℂ × ℂ) 4 := by
      rintro p ⟨-, b, hb, hbp⟩
      rw [← hbp]
      exact ⟨(A.chart i).map_target (A.subset_target i (hball hb)), by
        rw [(A.chart i).right_inv (A.subset_target i (hball hb))]; exact hball hb⟩
    have hφ := A.mem_maximalAtlas i
    have h1 : ContinuousOn (fun p : TangentBundle 𝓘(ℝ, ℂ × ℂ) V =>
        realDeriv (A.chart i) p.proj (modelVector p)) S' :=
      (continuousOn_realDeriv_chart (mem_maximalAtlas_real hφ)).mono fun p hp => (hsrc p hp).1
    have h2 : ContinuousOn (fun p : TangentBundle 𝓘(ℝ, ℂ × ℂ) V =>
        realDeriv ρ p.proj (Complex.I • modelVector p)) S' := by
      have h3 : ContinuousOn (fun p : TangentBundle 𝓘(ℝ, ℂ × ℂ) V =>
          fderiv ℝ (ρ ∘ (A.chart i).symm) (A.chart i p.proj)) S' := fun p hp => by
        have h4 : ContinuousAt (fun p : TangentBundle 𝓘(ℝ, ℂ × ℂ) V => A.chart i p.proj) p :=
          ((A.chart i).continuousAt (hsrc p hp).1).comp
            (FiberBundle.continuous_proj _ _).continuousAt
        exact (((contDiffAt_comp_symm A hρ _ (hsrc p hp).2).fderiv_right (m := 0)
          (by simp)).continuousAt.comp (f := fun p : TangentBundle 𝓘(ℝ, ℂ × ℂ) V =>
            A.chart i p.proj) h4).continuousWithinAt
      refine (h3.clm_apply (h1.const_smul Complex.I)).congr fun p hp => ?_
      obtain ⟨Λ, hΛ, hΛ'⟩ := exists_chartDeriv hφ (hsrc p hp).1
      rw [hΛ' hρ, map_smul, ← hΛ]
      rfl
    obtain ⟨K, hK⟩ := hSi.exists_bound_of_continuousOn
      (h1.norm.div h2.neg fun p hp => (neg_pos.2 (hneg p hp.1)).ne')
    exact ⟨K, fun p hp hpi hp1 => (le_abs_self _).trans (hK p ⟨hp, _,
      mem_closedBall_zero_iff.2 hp1, (A.chart i).left_inv hpi⟩)⟩
  choose K hK using key
  refine ⟨∑ i, |K i| + 1, by positivity, fun p hp i hi hi1 => ?_⟩
  have h1 := hK i p hp hi hi1
  have h2 : 0 < -realDeriv ρ p.proj (Complex.I • modelVector p) := neg_pos.2 (hneg p hp)
  rw [div_le_iff₀ h2] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ h2.le)
  have h3 := Finset.single_le_sum (f := fun i => |K i|) (fun i _ => abs_nonneg _)
    (Finset.mem_univ i)
  linarith [le_abs_self (K i)]

end FurtherProofs.ContactClass.Stein
