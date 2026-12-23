/-
Tangent vectors of flattened subsets along the edges of a representative, and at its ends.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.Flattened
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeInterpolate
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.Representatives
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.Operator

/-!
# Tangent vectors at the ends

A subset that is `ℝ^d` in a smooth chart has tangent vectors that are real there.  So the frame of
a strip with edges in two such subsets has limits at the ends that carry only real vectors to
tangent vectors of the subsets.

## Main definitions and results

* `SeidelSmith.StripIndex.IsEndBasis`: complex bases for the tangent spaces at a common point.
* `SeidelSmith.StripIndex.mem_realVectors_of_endLimit`: the limits of a frame.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis FloerAnalysis.Orientation

noncomputable section

namespace SeidelSmith.StripIndex

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The complex linear map `B` carries `ℝ^d` to the tangent space of `Tβ` at the point `z` and,
after the rotation by the angles `θ`, to that of `Tα`. -/
structure IsEndBasis (Tα Tβ : Set X) (z : X) (B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (θ : Fin d → ℝ) : Prop where
  isUnit : IsUnit B
  commute : Commute B (Gauge.mulI d)
  isGeneric : IsGeneric θ
  snd : ∀ v ∈ realVectors d, B v ∈ tangentVectors Tβ z
  fst : ∀ v ∈ realVectors d, B (TR.endRotation θ 1 v) ∈ tangentVectors Tα z

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- The change from the preferred chart at `z` to another smooth chart. -/
theorem contDiffOn_coordChange {φ : OpenPartialHomeomorph X (Fin d → ℂ)}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) (∞ : ℕ∞ω) X) (z : X) :
    ContDiffOn ℝ ∞ ((chartAt (Fin d → ℂ) z).symm ≫ₕ φ) ((chartAt (Fin d → ℂ) z).symm ≫ₕ φ).source ∧
      ContDiffOn ℝ ∞ ((chartAt (Fin d → ℂ) z).symm ≫ₕ φ).symm
        ((chartAt (Fin d → ℂ) z).symm ≫ₕ φ).target := by
  refine ⟨contMDiffOn_iff_contDiffOn.1 ?_, contMDiffOn_iff_contDiffOn.1 ?_⟩
  · exact (contMDiffOn_of_mem_maximalAtlas hφ).comp
      ((contMDiffOn_chart_symm (I := 𝓘(ℝ, Fin d → ℂ))).mono fun z hz => hz.1) fun z hz => hz.2
  · exact (contMDiffOn_chart (I := 𝓘(ℝ, Fin d → ℂ))).comp
      ((contMDiffOn_symm_of_mem_maximalAtlas hφ).mono fun z hz => hz.1) fun z hz => hz.2

/-- A tangent vector of a subset is real in a chart that makes the subset `ℝ^d`. -/
theorem fderiv_coordChange_mem {φ : OpenPartialHomeomorph X (Fin d → ℂ)}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) (∞ : ℕ∞ω) X) {T : Set X}
    (hT : ∀ x ∈ φ.source, x ∈ T ↔ φ x ∈ realVectors d) {z q : X}
    (hz : q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) (hq : q ∈ φ.source) {v : Fin d → ℂ}
    (hv : v ∈ tangentVectors T q) :
    fderiv ℝ ((chartAt (Fin d → ℂ) z).symm ≫ₕ φ) (extChartAt 𝓘(ℝ, Fin d → ℂ) z q)
      (chartDeriv z q v) ∈ realVectors d := by
  obtain ⟨c, hc, hcT, hc0, rfl⟩ := hv
  set ψ := (chartAt (Fin d → ℂ) z).symm ≫ₕ φ with hψ
  set e := extChartAt 𝓘(ℝ, Fin d → ℂ) z with he
  have hz' : q ∈ (chartAt (Fin d → ℂ) z).source := by
    rwa [← extChartAt_source 𝓘(ℝ, Fin d → ℂ)]
  have hmem : e q ∈ ψ.source := by
    refine ⟨(chartAt (Fin d → ℂ) z).map_source hz', ?_⟩
    show (chartAt (Fin d → ℂ) z).symm (chartAt (Fin d → ℂ) z q) ∈ φ.source
    rwa [(chartAt (Fin d → ℂ) z).left_inv hz']
  have hψd : DifferentiableAt ℝ ψ (e q) :=
    ((contDiffOn_coordChange hφ z).1.contDiffAt (ψ.open_source.mem_nhds hmem)).differentiableAt
      (by simp)
  have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) c 0 := hc.mdifferentiableAt (by simp)
  have hed : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) e (c 0) := by
    rw [hc0]
    exact mdifferentiableAt_extChartAt hz'
  have h1 : HasFDerivAt (e ∘ c) ((chartDeriv z q).comp
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) c 0 : ℝ →L[ℝ] (Fin d → ℂ))) 0 := by
    have h := (hed.comp 0 hcd).hasMFDerivAt.hasFDerivAt
    rw [mfderiv_comp 0 hed hcd, hc0] at h
    exact h
  have h2 : HasFDerivAt (ψ ∘ (e ∘ c)) ((fderiv ℝ ψ (e q)).comp ((chartDeriv z q).comp
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) c 0 : ℝ →L[ℝ] (Fin d → ℂ)))) 0 := by
    refine HasFDerivAt.comp (0 : ℝ) (g := ψ) ?_ h1
    rw [Function.comp_apply, hc0]
    exact hψd.hasFDerivAt
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ψ (e (c t)) ∈ realVectors d := by
    have hcont : ContinuousAt c 0 := hc.continuous.continuousAt
    filter_upwards [hcont.eventually_mem ((chartAt (Fin d → ℂ) z).open_source.mem_nhds
        (hc0.symm ▸ hz')), hcont.eventually_mem (φ.open_source.mem_nhds (hc0.symm ▸ hq))]
      with t ht ht'
    show φ ((chartAt (Fin d → ℂ) z).symm (chartAt (Fin d → ℂ) z (c t))) ∈ _
    rw [(chartAt (Fin d → ℂ) z).left_inv ht]
    exact (hT _ ht').1 (hcT (mem_range_self t))
  intro k
  have h3 := ((Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℂ) k)
    ).hasFDerivAt (x := (ψ ∘ (e ∘ c)) 0)).comp (0 : ℝ) h2
  have h4 : HasFDerivAt (fun _ : ℝ => (0 : ℝ)) (0 : ℝ →L[ℝ] ℝ) 0 := hasFDerivAt_const _ _
  have h5 := h4.congr_of_eventuallyEq (f₁ := fun t => (ψ (e (c t)) k).im)
    (hev.mono fun t ht => ht k)
  exact DFunLike.congr_fun (h3.unique h5) 1

/-- The change to another smooth chart has an invertible derivative. -/
theorem isUnit_fderiv_coordChange {φ : OpenPartialHomeomorph X (Fin d → ℂ)}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) (∞ : ℕ∞ω) X) {z : X} (hz : z ∈ φ.source) :
    extChartAt 𝓘(ℝ, Fin d → ℂ) z z ∈ ((chartAt (Fin d → ℂ) z).symm ≫ₕ φ).source ∧
      IsUnit (fderiv ℝ ((chartAt (Fin d → ℂ) z).symm ≫ₕ φ) (extChartAt 𝓘(ℝ, Fin d → ℂ) z z)) := by
  have hmem : extChartAt 𝓘(ℝ, Fin d → ℂ) z z ∈ ((chartAt (Fin d → ℂ) z).symm ≫ₕ φ).source := by
    refine ⟨(chartAt (Fin d → ℂ) z).map_source (mem_chart_source _ z), ?_⟩
    show (chartAt (Fin d → ℂ) z).symm (chartAt (Fin d → ℂ) z z) ∈ φ.source
    rwa [(chartAt (Fin d → ℂ) z).left_inv (mem_chart_source _ z)]
  obtain ⟨h, h'⟩ := contDiffOn_coordChange hφ z
  exact ⟨hmem, Gauge.isUnit_of_injective fun v hv => by
    rw [← TorusChart.fderiv_symm_apply_fderiv h h' hmem v, hv, map_zero]⟩

/-- A function with a limit at an end has its values as limits along the lines `s = c`. -/
theorem tendsto_of_endLimit {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × ℝ → F}
    {m : ℝ → F} {σ : ℤˣ} (hf : EndLimit f m σ) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun t : ℝ => f (c, ((σ : ℤ) : ℝ) * t)) atTop (𝓝 (m c)) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨R, hR⟩ := hf.exists_norm_sub_le (half_pos hε)
  refine ⟨R, fun t ht => ?_⟩
  have hσ : ((σ : ℤ) : ℝ) * (((σ : ℤ) : ℝ) * t) = t := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  rw [dist_eq_norm]
  exact (hR (c, ((σ : ℤ) : ℝ) * t) ⟨hc, mem_univ _⟩ (by rw [hσ]; exact ht)).trans_lt
    (half_lt_self hε)

section Map

variable {r : StripRep d X} {z : X} {σ : ℤˣ} {c : ℝ}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- At an end the map tends along the lines `s = c` to the point there, in its chart. -/
theorem tendsto_map (hc : c ∈ Icc (0 : ℝ) 1)
    (hmap : EndLimit (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map q))
      (fun _ => extChartAt 𝓘(ℝ, Fin d → ℂ) z z) σ)
    (hsrc : ∃ R, ∀ q ∈ strip, R ≤ ((σ : ℤ) : ℝ) * q.2 →
      r.map q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) :
    Tendsto (fun t => r.map (c, ((σ : ℤ) : ℝ) * t)) atTop (𝓝 z) ∧
      ∀ᶠ t in atTop, r.map (c, ((σ : ℤ) : ℝ) * t) ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source := by
  obtain ⟨R, hR⟩ := hsrc
  have hsrc' : ∀ᶠ t in atTop, r.map (c, ((σ : ℤ) : ℝ) * t) ∈
      (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source := by
    filter_upwards [eventually_ge_atTop R] with t ht
    refine hR _ ⟨hc, mem_univ _⟩ ?_
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simpa using ht
  refine ⟨?_, hsrc'⟩
  have h := (continuousAt_extChartAt_symm (I := 𝓘(ℝ, Fin d → ℂ)) z).tendsto.comp
    (tendsto_of_endLimit hmap hc)
  rw [extChartAt_to_inv] at h
  exact h.congr' (hsrc'.mono fun t ht => (extChartAt 𝓘(ℝ, Fin d → ℂ) z).left_inv ht)

/-- **The limits of a frame.** The limit at an end of a frame that carries the real vectors to the
tangent vectors of a flattened subset along an edge carries only real vectors to tangent vectors
there. -/
theorem mem_realVectors_of_endLimit {T : Set X} (hflat : GLUB.IsFlattened (d := d) T)
    (hc : c ∈ Icc (0 : ℝ) 1)
    (hT : ∀ t, r.frame (c, t) '' realVectors d = tangentVectors T (r.map (c, t))) (hz : z ∈ T)
    {l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hmap : EndLimit (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map q))
      (fun _ => extChartAt 𝓘(ℝ, Fin d → ℂ) z z) σ)
    (hsrc : ∃ R, ∀ q ∈ strip, R ≤ ((σ : ℤ) : ℝ) * q.2 →
      r.map q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source)
    (hl : EndLimit (r.frameInChart z) l σ) (hlu : IsUnit (l c)) {v : Fin d → ℂ}
    (hv : l c v ∈ tangentVectors T z) : v ∈ realVectors d := by
  obtain ⟨χ, hχ, hzχ, hχT⟩ := hflat z hz
  set ψ := (chartAt (Fin d → ℂ) z).symm ≫ₕ χ with hψ
  set e := extChartAt 𝓘(ℝ, Fin d → ℂ) z with he
  obtain ⟨hmem, hu⟩ := isUnit_fderiv_coordChange hχ hzχ
  have hD : ContinuousAt (fderiv ℝ ψ) (e z) :=
    (((contDiffOn_coordChange hχ z).1.contDiffAt (ψ.open_source.mem_nhds hmem)).fderiv_right
      (m := ∞) le_rfl).continuousAt
  obtain ⟨hz', hsrc'⟩ := tendsto_map hc hmap hsrc
  have hreal : ∀ w ∈ realVectors d, fderiv ℝ ψ (e z) (l c w) ∈ realVectors d := by
    intro w hw
    have happ : ∀ {f : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {g : ℝ → Fin d → ℂ}
        {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {a : Fin d → ℂ}, Tendsto f atTop (𝓝 A) →
        Tendsto g atTop (𝓝 a) → Tendsto (fun t => f t (g t)) atTop (𝓝 (A a)) := fun hf hg =>
      ((continuous_fst.clm_apply continuous_snd).tendsto (_, _)).comp (hf.prodMk_nhds hg)
    have hclosed : IsClosed (realVectors d) := by
      rw [show realVectors d = ⋂ k, {v : Fin d → ℂ | (v k).im = 0} by ext; simp [realVectors]]
      exact isClosed_iInter fun k =>
        isClosed_eq (Complex.continuous_im.comp (continuous_apply k)) continuous_const
    refine hclosed.mem_of_tendsto (happ (hD.tendsto.comp (tendsto_of_endLimit hmap hc))
      (happ (tendsto_of_endLimit hl hc) (tendsto_const_nhds (x := w)))) ?_
    filter_upwards [hsrc', hz'.eventually_mem (χ.open_source.mem_nhds hzχ)] with t ht ht'
    exact fderiv_coordChange_mem hχ hχT ht ht' (hT _ ▸ mem_image_of_mem _ hw)
  have h2 := inverse_mem_realVectors (hu.mul hlu) hreal (v := fderiv ℝ ψ (e z) (l c v)) ?_
  · have h3 : Ring.inverse (fderiv ℝ ψ (e z) * l c) (fderiv ℝ ψ (e z) (l c v)) = v :=
      DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hu.mul hlu)) v
    rwa [h3] at h2
  · have h4 := fderiv_coordChange_mem hχ hχT (mem_extChartAt_source z) hzχ hv
    rwa [show chartDeriv z z = (1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) from mfderiv_extChartAt_self]
      at h4

end Map

end SeidelSmith.StripIndex
