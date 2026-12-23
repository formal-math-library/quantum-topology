/-
Small squares of discs that avoid a region of every component of either complement carry little
energy.
-/
import Canon.Lemmas.FloerAnalysis.CONT.TrivialisedConstant
import Canon.Lemmas.FloerAnalysis.CONT.UniformSmallEnergy

/-!
# Small energy of discs that avoid some regions

The energy bound of the library is for discs that avoid the basepoints.  It uses only that every
component of the surface without the lower circles, and every one without the upper circles, has a
region that the discs avoid.  So it holds for the discs with a fixed domain when that domain
vanishes somewhere in each of these components, even if it is positive at a basepoint.

## Main results

* `FurtherProofs.TautFoliation.exists_primitives`: primitives of the area form off the avoided
  regions.
* `FurtherProofs.TautFoliation.exists_eventually_small_energy`: the bound.
-/

noncomputable section

namespace FurtherProofs.TautFoliation

open Set Filter Function MeasureTheory Metric HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal

variable {D : PointedDiagram} (A : AnalyticData D)

/-- **Primitives off some points.**  Let the open set `N` contain finitely many points that meet
every component of the surface without the lower circles and every one without the upper circles.
Off `N` the Kähler form has primitives bounded by the metric, one killing the tangent vectors of the
lower circles and one those of the upper circles. -/
theorem exists_primitives {N F : Set D.Surface} (hN : IsOpen N) (hF : F.Finite) (hFN : F ⊆ N)
    (hl : ∀ p ∉ ⋃ k, range (D.lower k),
      (connectedComponentIn (⋃ k, range (D.lower k))ᶜ p ∩ F).Nonempty)
    (hu : ∀ p ∉ ⋃ k, range (D.upper k),
      (connectedComponentIn (⋃ k, range (D.upper k))ᶜ p ∩ F).Nonempty) :
    ∃ (O : Set D.Surface) (lamA lamB : D.Surface → ℂ →L[ℝ] ℝ) (C : ℝ), 0 < C ∧
      IsAreaPrimitive A.metric O lamA ∧ IsAreaPrimitive A.metric O lamB ∧
      (∀ p ∈ O, ∀ τ, lamA p τ ^ 2 ≤ C * metricAt A.metric p τ τ) ∧
      (∀ p ∈ O, ∀ τ, lamB p τ ^ 2 ≤ C * metricAt A.metric p τ τ) ∧
      (∀ i, ∀ (p : D.Surface) (τ : ℂ), IsTangentVector (range (D.lower i)) p τ → lamA p τ = 0) ∧
      (∀ i, ∀ (p : D.Surface) (τ : ℂ), IsTangentVector (range (D.upper i)) p τ → lamB p τ = 0) ∧
      ∀ p ∉ N, p ∈ O := by
  obtain ⟨U, hUo, hFU, hUN⟩ := normal_exists_closure_subset hF.isClosed hN hFN
  have hg := A.isInvariantI_metric
  have hsm : ∀ {a : Fin D.d → Circle → D.Surface},
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i)) →
        ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ) :=
    fun ha k => (ha k).contMDiff.comp contMDiff_circleExp
  obtain ⟨lamA, hA, hAv, hAc, -⟩ := CPT.exists_areaPrimitive hg D.isCurveFamily_lower
    (hsm D.lower_isSmoothEmbedding) hUo fun p hp => (hl p hp).mono (inter_subset_inter_right _ hFU)
  obtain ⟨lamB, hB, hBv, hBc, -⟩ := CPT.exists_areaPrimitive hg D.isCurveFamily_upper
    (hsm D.upper_isSmoothEmbedding) hUo fun p hp => (hu p hp).mono (inter_subset_inter_right _ hFU)
  obtain ⟨CA, hCA0, hCA⟩ := CPT.exists_sq_le_metricAt (g := A.metric) hA
  obtain ⟨CB, hCB0, hCB⟩ := CPT.exists_sq_le_metricAt (g := A.metric) hB
  have hprim : ∀ {lam : D.Surface → ℂ →L[ℝ] ℝ}, CPT.IsSmoothForm lam →
      (∀ (c : D.Surface), ∀ y ∈ (chartAt ℂ c).target, (chartAt ℂ c).symm y ∉ U →
        CPT.planarCurl (CPT.formPullback lam (chartAt ℂ c).symm) y = chartArea A.metric c y) →
      IsAreaPrimitive A.metric (closure U)ᶜ lam := fun hl hc =>
    ⟨isClosed_closure.isOpen_compl,
      fun c => (hl _ (IsManifold.chart_mem_maximalAtlas c)).mono inter_subset_left,
      fun c y hy => hc c y hy.1 fun h => hy.2 (subset_closure h)⟩
  refine ⟨(closure U)ᶜ, lamA, lamB, max CA CB, lt_max_of_lt_left hCA0, hprim hA hAc,
    hprim hB hBc, fun p _ τ => (hCA p τ).trans ?_, fun p _ τ => (hCB p τ).trans ?_,
    fun i p τ h => hAv.apply_eq_zero h, fun i p τ h => hBv.apply_eq_zero h,
    fun p hp h => hp (hUN h)⟩
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (inner_self_nonneg_of_metric _ p τ)
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (inner_self_nonneg_of_metric _ p τ)

/-- A domain takes the same value at a point off the curves and at a marked point of its region. -/
theorem exists_marked_eq {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {f : D.Surface → ℤ} (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f) {q : D.Surface}
    (hq : q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) :
    ∃ z ∈ A.marked, z ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) q ∧
      f z = f q := by
  have hq' : q ∉ ⋃ k, range (D.lower k) ∪ range (D.upper k) := by rwa [iUnion_union_distrib]
  obtain ⟨z, hz, hzc⟩ := A.meetsEveryRegion q hq'
  have hset : (⋃ k, (range ∘ D.lower) k ∪ (range ∘ D.upper) k)ᶜ =
      offCurves (range ∘ D.lower) (range ∘ D.upper) := by
    rw [iUnion_union_distrib]
    rfl
  refine ⟨z, hz, hset ▸ hzc, ?_⟩
  exact ((hf z (hset ▸ connectedComponentIn_subset _ _ hzc) _).1
    (CLS.hasClassMultiplicity_of_mem_connectedComponentIn (fun i => (D.isClosed_circles i).1)
      (fun i => (D.isClosed_circles i).2) hq' hzc ((hf q hq _).2 rfl))).symm

/-- **Small squares of the strips near a path carry little energy**, for the discs with a domain
that vanishes somewhere in each component of the surface without either family of circles. -/
theorem exists_eventually_small_energy {x₀ y₀ : D.Generator}
    {φ₀ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x₀.1 y₀.1}
    {f : D.Surface → ℤ} (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ₀ f)
    (hl : ∀ p ∉ ⋃ k, range (D.lower k), ∃ q ∈ connectedComponentIn (⋃ k, range (D.lower k))ᶜ p,
      q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) ∧ f q = 0)
    (hu : ∀ p ∉ ⋃ k, range (D.upper k), ∃ q ∈ connectedComponentIn (⋃ k, range (D.upper k))ᶜ p,
      q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) ∧ f q = 0)
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ₀ : A.IsPath J₀) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {e : SymmetricProductSpace D.Surface D.d → X}
    (he : ContMDiff 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, X) ∞ e) {η : ℝ} (hη : 0 < η) :
    ∃ r > (0 : ℝ),
      ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[{K | A.IsPath K}] J₀, ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1 y.1 φ, IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) u →
        ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ s ≤ r,
        ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
          ENNReal.ofReal (‖fderiv ℝ (fun w => e (stripForm u w)) w‖ ^ 2) ≤ ENNReal.ofReal η := by
  obtain ⟨J', ⟨hfin, hoff, hVo, hdiag, hBV, hT, hg⟩, -⟩ := A.exists_isNearlySymmetric
  have hmarked : ∀ z ∈ A.marked, z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
    fun z hz h => Set.disjoint_left.1 hoff hz (by rwa [iUnion_union_distrib])
  obtain ⟨m, v, -, hv⟩ := (hfin.subset (sep_subset A.marked fun z => f z = 0)).fin_param
  have hvm : ∀ i, v i ∈ A.marked ∧ f (v i) = 0 := fun i => hv.subset (mem_range_self i)
  have hF := A.isTrivialisedFamily_refl
  obtain ⟨N, hNo, hvN, hN⟩ := hF.exists_avoid_basepoints (r := 1) (subset_univ _) hg
    (fun k => (D.isClosed_circles k).1) (fun k => (D.isClosed_circles k).2) (w := v)
    (fun i h => hmarked _ (hvm i).1 (by rwa [iUnion_union_distrib] at h))
    hVo hT (empty_subset _) fun i q ⟨j, hj⟩ => hBV ⟨q, ⟨j, hj ▸ (hvm i).1⟩, rfl⟩
  have hmeet : ∀ {C : Set D.Surface}, C ⊆ curveUnion (range ∘ D.lower) ∪
      curveUnion (range ∘ D.upper) → ∀ p, (∃ q ∈ connectedComponentIn Cᶜ p,
        q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) ∧ f q = 0) →
      (connectedComponentIn Cᶜ p ∩ range v).Nonempty := by
    rintro C hC p ⟨q, hqC, hq, hq0⟩
    obtain ⟨z, hz, hzq, hfz⟩ := exists_marked_eq A hf hq
    refine ⟨z, ?_, hv.superset ⟨hz, hfz.trans hq0⟩⟩
    rw [connectedComponentIn_eq hqC]
    exact connectedComponentIn_mono _ (compl_subset_compl.2 hC) hzq
  obtain ⟨O, lamA, lamB, C, hC, hlA, hlB, hbA, hbB, htA, htB, hNO⟩ :=
    exists_primitives A hNo (finite_range v) (range_subset_iff.2 hvN)
      (fun p hp => hmeet subset_union_left p (hl p hp))
      fun p hp => hmeet subset_union_right p (hu p hp)
  have hmem : ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[{K | A.IsPath K}] J₀, A.IsPath K := eventually_mem_nhdsWithin
  have hKV : ∀ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)),
      A.IsPath K → ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ A.nearDiagonal, K s x =
        pullbackPath (Diffeomorph.refl 𝓘(ℝ, Fin D.d → ℂ)
          (SymmetricProductSpace D.Surface D.d) ∞)
          (complexStructurePath (SymmetricProductSpace D.Surface D.d)) s x :=
    fun K hK s hs x hx => by
      rw [pullbackPath_refl]
      exact ContinuousLinearMap.ext fun v => hK.2.1 s hs x hx v
  obtain ⟨r, hr, hmain⟩ := hF.exists_eventually_small_energy (B := A.marked)
    (a := range ∘ D.lower) (b := range ∘ D.upper) ⟨hVo, hdiag, hBV, hT, hg⟩ (empty_subset _) hJ₀
    (l := 𝓝[{K | A.IsPath K}] J₀) (τ := fun _ => 0) tendsto_const_nhds (K := fun K => K)
    nhdsWithin_le_nhds (hmem.mono fun _ hK => hK.1) (hmem.mono hKV)
    (fun k => (D.isClosed_circles k).1) (fun k => (D.isClosed_circles k).2) D.lower_disjoint
    D.upper_disjoint hlA hlB hC hbA hbB htA htB he hη (δ := 1) one_pos
  refine ⟨r, hr, ?_⟩
  filter_upwards [hmain, hmem] with K hK hpath x y φ hφ u hu hsm z hz
  refine hK x.1 y.1 φ u hu hsm z hz fun w hw p hp => ?_
  have hball := StripDisc.stripMap_mem_closedBall
    (w := (w.1 : ℂ) + w.2 * Complex.I) (by simpa using hw.2.1)
  rw [show stripForm u w = u ⟨_, hball⟩ from StripDisc.diskExtension_apply hball] at hp
  exact hNO p (hN 0 (mem_ball_self one_pos) K (hKV K hpath) x.1 y.1 φ (fun i n =>
    (hφ _ (hmarked _ (hvm i).1) n).trans (by rw [(hvm i).2])) u hu ⟨_, hball⟩ p hp)

end FurtherProofs.TautFoliation
