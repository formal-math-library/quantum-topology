import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.CornerRate
import Canon.Lemmas.Links2.HolomorphicPolygon.Deformations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The frame along a triangle in Euclidean space

An immersion in Euclidean space carries a frame along a triangle to a family of linear maps.  It is
smooth off the vertices, bounded above and below, and its derivative is bounded for a metric with
strip-like ends.

## Main results

* `Published2.Links.HolomorphicPolygon.contDiffOn_euclideanFrame`: it is smooth.
* `Published2.Links.HolomorphicPolygon.exists_euclideanFrame_le`: the upper bounds.
* `Published2.Links.HolomorphicPolygon.exists_le_euclideanFrame`: the lower bound.
-/

open scoped Manifold ContDiff Topology Real

open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation (EndLimit endRegion)
open HeegaardFloer hiding halfPlanePoint
open Metric Set Filter
open Complex (equivRealProdCLM)
open FarFloer.ContactIndependence (triangleStrip IsOverTriangle cornerPoint cornerRep
  cornerDerivative halfPlanePoint)
open FarFloer.Signs
open FloerTheory.RectangleSigns (isFramedOn_endRegion cornerDerivative_mul_cornerDeriv)

noncomputable section

namespace Published2.Links.HolomorphicPolygon

section Injective

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Near an injective linear map, the linear maps are bounded below by one constant. -/
theorem exists_eventually_norm_le {A : V →L[ℝ] W} (hA : Function.Injective A) :
    ∃ C : ℝ, ∀ᶠ B in 𝓝 A, ∀ w, ‖w‖ ≤ C * ‖B w‖ := by
  obtain ⟨K, hK, h⟩ := (A : V →ₗ[ℝ] W).exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hA)
  have hK' : (0 : ℝ) < K := hK
  refine ⟨2 * K, ?_⟩
  filter_upwards [ball_mem_nhds A (show 0 < (2 * (K : ℝ))⁻¹ by positivity)] with B hB w
  have h1 : ‖w‖ ≤ K * ‖A w‖ := A.bound_of_antilipschitz h w
  have h2 : ‖A w‖ ≤ ‖B w‖ + (2 * (K : ℝ))⁻¹ * ‖w‖ := by
    have h3 : ‖A w - B w‖ ≤ (2 * (K : ℝ))⁻¹ * ‖w‖ :=
      (A - B).le_of_opNorm_le (by rw [← dist_eq_norm]; exact (mem_ball'.1 hB).le) w
    linarith [norm_le_norm_add_norm_sub' (A w) (B w)]
  have h5 := h1.trans (mul_le_mul_of_nonneg_left h2 hK'.le)
  have h6 : K * (‖B w‖ + (2 * (K : ℝ))⁻¹ * ‖w‖) = K * ‖B w‖ + ‖w‖ / 2 := by field_simp
  linarith

/-- Near a compact set of injective linear maps, they are bounded below by one constant. -/
theorem exists_thickening_norm_le {S : Set (V →L[ℝ] W)} (hS : IsCompact S)
    (h : ∀ A ∈ S, Function.Injective A) :
    ∃ C : ℝ, ∃ ε > 0, ∀ B ∈ thickening ε S, ∀ w, ‖w‖ ≤ C * ‖B w‖ := by
  have key : ∃ C : ℝ, ∀ A ∈ S, ∀ᶠ B in 𝓝 A, ∀ w, ‖w‖ ≤ C * ‖B w‖ := by
    refine hS.induction_on (p := fun S => ∃ C : ℝ, ∀ A ∈ S, ∀ᶠ B in 𝓝 A,
      ∀ w : V, ‖w‖ ≤ C * ‖(B : V →L[ℝ] W) w‖)
      ⟨0, by simp⟩ (fun s t hst ⟨C, hC⟩ => ⟨C, fun A hA => hC A (hst hA)⟩) ?_ fun A hA => ?_
    · rintro s t ⟨C, hC⟩ ⟨C', hC'⟩
      refine ⟨max C C', fun A hA => ?_⟩
      rcases hA with hA | hA
      · exact (hC A hA).mono fun B hB w => (hB w).trans (by gcongr; exact le_max_left _ _)
      · exact (hC' A hA).mono fun B hB w => (hB w).trans (by gcongr; exact le_max_right _ _)
    · obtain ⟨C, hC⟩ := exists_eventually_norm_le (h A hA)
      exact ⟨_, mem_nhdsWithin_of_mem_nhds (eventually_eventually_nhds.2 hC), C, fun B hB => hB⟩
  obtain ⟨C, hC⟩ := key
  obtain ⟨U, hU, hSU, h'⟩ := eventually_nhdsSet_iff_exists.1 (eventually_nhdsSet_iff_forall.2 hC)
  obtain ⟨ε, hε, hεU⟩ := hS.exists_thickening_subset_open hU hSU
  exact ⟨C, ε, hε, fun B hB => h' B (hεU hB)⟩

/-- Linear maps with an injective limit at an end are bounded below near it. -/
theorem exists_norm_le_of_endLimit {f : ℝ × ℝ → V →L[ℝ] W} {l : ℝ → V →L[ℝ] W} {σ : ℤˣ}
    (h : EndLimit f l σ) (hl : ∀ s ∈ Icc (0 : ℝ) 1, Function.Injective (l s)) :
    ∃ C R : ℝ, ∀ q ∈ openStrip, R ≤ ((σ : ℤ) : ℝ) * q.2 → ∀ w, ‖w‖ ≤ C * ‖f q w‖ := by
  obtain ⟨C, ε, hε, hC⟩ := exists_thickening_norm_le
    (isCompact_Icc.image_of_continuousOn h.contDiffOn_limit.continuousOn) (forall_mem_image.2 hl)
  obtain ⟨k, hk, K, R, -, hR0, hK⟩ := exists_norm_sub_le_exp h
  have hlim : Tendsto (fun t : ℝ => K * Real.exp (-(k * t))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hk)).const_mul K
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually (eventually_lt_nhds hε))
  refine ⟨C, max R T, fun q hq hq2 => ?_⟩
  rw [max_le_iff] at hq2
  have hs := TR.openStrip_subset_strip hq
  refine hC _ (mem_thickening_iff.2 ⟨l q.1, mem_image_of_mem _ hs.1, ?_⟩)
  have h1 := hK q hs hq2.1
  rw [neg_mul, abs_eq_of_nonneg_end (hR0.trans hq2.1)] at h1
  rw [dist_eq_norm]
  exact h1.trans_lt (hT _ hq2.2)

end Injective

variable {d N : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The frame along the map of `r`, seen in Euclidean space through `e`. -/
def euclideanFrame (e : X → EuclideanSpace ℝ (Fin N)) (r : StripRep d X) (q : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e (r.map q) :
    (Fin d → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin N)).comp (r.frame q)

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {e : X → EuclideanSpace ℝ (Fin N)} {r : StripRep d X}
  {S : Set (ℝ × ℝ)} {x : X}

/-- The map into Euclidean space, read in the chart at `x`. -/
private def inChart (e : X → EuclideanSpace ℝ (Fin N)) (x : X) :
    (Fin d → ℂ) → EuclideanSpace ℝ (Fin N) :=
  e ∘ (extChartAt 𝓘(ℝ, Fin d → ℂ) x).symm

private theorem contDiffOn_inChart
    (he : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e) (x : X) :
    ContDiffOn ℝ ∞ (inChart e x) (extChartAt 𝓘(ℝ, Fin d → ℂ) x).target :=
  contMDiffOn_iff_contDiffOn.1 (he.comp_contMDiffOn (contMDiffOn_extChartAt_symm x))

private theorem mfderiv_eq_inChart
    (he : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e) {y : X}
    (hy : y ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x).source) :
    (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e y :
      (Fin d → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin N)) =
      (fderiv ℝ (inChart e x) (extChartAt 𝓘(ℝ, Fin d → ℂ) x y)).comp
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) x) y :
          (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) := by
  have hg : DifferentiableAt ℝ (inChart e x) (extChartAt 𝓘(ℝ, Fin d → ℂ) x y) :=
    ((contDiffOn_inChart he x).contDiffAt ((isOpen_extChartAt_target x).mem_nhds
      ((extChartAt 𝓘(ℝ, Fin d → ℂ) x).map_source hy))).differentiableAt (by simp)
  have hev : e =ᶠ[𝓝 y] inChart e x ∘ extChartAt 𝓘(ℝ, Fin d → ℂ) x := by
    filter_upwards [(isOpen_extChartAt_source x).mem_nhds hy] with z hz
    exact congrArg e ((extChartAt 𝓘(ℝ, Fin d → ℂ) x).left_inv hz).symm
  have h := mfderiv_comp y hg.mdifferentiableAt
    (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, Fin d → ℂ)) (by rwa [extChartAt_source] at hy))
  rw [mfderiv_eq_fderiv] at h
  exact hev.mfderiv_eq.trans h

private theorem euclideanFrame_eq
    (he : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e) {q : ℝ × ℝ}
    (hq : r.map q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x).source) :
    euclideanFrame e r q = (fderiv ℝ (inChart e x) (extChartAt 𝓘(ℝ, Fin d → ℂ) x (r.map q))).comp
      (r.frameInChart x q) := by
  rw [euclideanFrame, mfderiv_eq_inChart he hq]
  rfl

/-- The map of a representative with a smooth frame is smooth in a chart. -/
theorem contDiffWithinAt_extChartAt_map (hr : IsFramedOn r S) {q : ℝ × ℝ} (hq : q ∈ S)
    (hx : r.map q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x).source) :
    ContDiffWithinAt ℝ ∞ (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) x (r.map q)) S q := by
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ r.map S :=
    ((Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, Fin d → ℂ) : X → Type _)).comp_contMDiffOn
      hr.2).comp (contDiff_id.prodMk (contDiff_const (c := (0 : Fin d → ℂ)))).contMDiff.contMDiffOn
        fun q hq => ⟨hq, mem_univ _⟩
  exact contMDiffWithinAt_iff_contDiffWithinAt.1 ((contMDiffAt_extChartAt'
    (by rwa [extChartAt_source] at hx)).comp_contMDiffWithinAt q (h1 q hq))

private theorem contDiffOn_of_isFramedOn (hr : IsFramedOn r S)
    (he : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e) :
    ContDiffOn ℝ ∞ (euclideanFrame e r) S := by
  intro q hq
  have hx := mem_extChartAt_source (I := 𝓘(ℝ, Fin d → ℂ)) (r.map q)
  obtain ⟨h, hev⟩ := contDiffWithinAt_frameInChart hr hq hx
  have hg := ((contDiffOn_inChart he (r.map q)).fderiv_of_isOpen (m := ∞)
    (isOpen_extChartAt_target _) (by simp)).contDiffAt
      ((isOpen_extChartAt_target _).mem_nhds (mem_extChartAt_target (r.map q)))
  refine ((hg.comp_contDiffWithinAt q (contDiffWithinAt_extChartAt_map hr hq hx)).clm_comp
    h).congr_of_eventuallyEq ?_ (euclideanFrame_eq he hx)
  filter_upwards [hev] with p hp using euclideanFrame_eq he hp

private theorem exists_endLimit {σ : ℤˣ} {M : ℝ} (hr : IsFramedOn r (endRegion σ M))
    (h : r.HasEnd x σ) (he : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e) :
    ∃ m, EndLimit (euclideanFrame e r) m σ ∧
      ((∀ x, Function.Injective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e x)) →
        ∀ s ∈ Icc (0 : ℝ) 1, Function.Injective (m s)) := by
  obtain ⟨l, R, hl, hR, hA⟩ := exists_endLimit_frameInChart hr h
  obtain ⟨-, -, -, -, -, hmap, -, -⟩ := h
  have hz : EndLimit (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) x (r.map q))
      (fun _ => extChartAt 𝓘(ℝ, Fin d → ℂ) x x) σ :=
    Orientation.endLimit_of_convergesAtEnd (R := R) (fun q hq =>
      (contDiffWithinAt_extChartAt_map hr (hR q hq.1 hq.2.le).1 (hR q hq.1 hq.2.le).2).mono
        fun p hp => (hR p hp.1 hp.2.le).1) contDiffOn_const hmap
  refine ⟨fun s => (fderiv ℝ (inChart e x) (extChartAt 𝓘(ℝ, Fin d → ℂ) x x)).comp (l s),
    ((hz.prodMk hA).comp (Φ := fun a : ℝ × (Fin d → ℂ) × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) =>
      (fderiv ℝ (inChart e x) a.2.1).comp a.2.2)
      (V := {a | a.2.1 ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x).target})
      ((isOpen_extChartAt_target x).preimage (continuous_fst.comp continuous_snd)) ?_
      fun _ _ => mem_extChartAt_target x).congr (T₀ := R)
        fun q hq hq2 => euclideanFrame_eq he (hR q hq hq2).2, fun hinj s hs => ?_⟩
  · exact (((contDiffOn_inChart he x).fderiv_of_isOpen (m := ∞) (isOpen_extChartAt_target x)
      (by simp)).comp (contDiff_fst.comp contDiff_snd).contDiffOn fun a ha => ha.2).clm_comp
        (contDiff_snd.comp contDiff_snd).contDiffOn
  · obtain ⟨a, ha⟩ := hl s hs
    have hx := mem_extChartAt_source (I := 𝓘(ℝ, Fin d → ℂ)) x
    obtain ⟨b, hb⟩ := isInvertible_mfderiv_extChartAt hx
    have h1 : Function.Injective (fderiv ℝ (inChart e x) (extChartAt 𝓘(ℝ, Fin d → ℂ) x x)) := by
      intro v w hvw
      have h2 := mfderiv_eq_inChart he hx
      rw [← hb] at h2
      refine b.symm.injective (hinj x ?_)
      have h3 := fun v => (DFunLike.congr_fun h2 (b.symm v)).trans
        (congrArg (fderiv ℝ (inChart e x) _) (b.apply_symm_apply v))
      exact (h3 v).trans (hvw.trans (h3 w).symm)
    refine h1.comp fun v w hvw => ?_
    have h4 : ∀ v, (↑a⁻¹ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (l s v) = v := fun v =>
      ha ▸ DFunLike.congr_fun a.inv_mul v
    rw [← h4 v, ← h4 w]
    exact congrArg _ hvw

/-- A point of the open strip is in a compact set, late at an end, or early in the open strip in
the coordinates of the third end. -/
theorem openStrip_cases (R : ℝ) : ∃ K : Set (ℝ × ℝ), IsCompact K ∧ K ⊆ triangleStrip ∧
    ∀ x ∈ openStrip, x ∈ K ∨ (∃ σ : ℤˣ, R ≤ ((σ : ℤ) : ℝ) * x.2) ∨
      ∃ q ∈ openStrip, q.2 < 0 ∧ R ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * q.2 ∧ cornerPoint q = x := by
  obtain ⟨K, hK, hKs, h⟩ := triangle_cases R
  refine ⟨K, hK, hKs, fun x hx => ?_⟩
  rcases h x (FarFloer.Signs.openStrip_subset_triangleStrip hx) with h | h | ⟨q, hq, hq0, hR, rfl⟩
  · exact .inl h
  · rcases le_abs.1 h with h | h
    · exact .inr (.inl ⟨1, by simpa using h⟩)
    · exact .inr (.inl ⟨-1, by simpa using h⟩)
  · have hn := mem_ball_zero_iff.1 (stripPoint_mem_ball hx)
    rw [stripPoint_cornerPoint hq0, norm_mul, norm_neg, Complex.norm_I, one_mul,
      stripPoint_eq] at hn
    have hre : (equivRealProdCLM.symm q).re = q.1 := by
      simp [Complex.equivRealProdCLM_symm_apply]
    refine .inr (.inr ⟨q, ⟨⟨hq.1.1.lt_of_ne fun h => ?_, hq.1.2.lt_of_ne fun h => ?_⟩,
      mem_univ _⟩, hq0, by simp; linarith, rfl⟩)
    · exact hn.ne (norm_stripMap_of_re_eq_zero (hre.trans h.symm))
    · exact hn.ne (norm_stripMap_of_re_eq_one (hre.trans h))

/-- The derivative in the scale of the puncture is bounded by that in the coordinates of the third
end. -/
theorem scale_mul_norm_fderiv_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {q : ℝ × ℝ} (hq : q.2 < 0) (hf : DifferentiableAt ℝ f (cornerPoint q)) :
    Punctured.scale {0} (cornerPoint q) * ‖fderiv ℝ f (cornerPoint q)‖ ≤
      4 * ‖fderiv ℝ (f ∘ cornerPoint) q‖ := by
  set c := cornerDerivative q
  set k := cornerDeriv 0 (equivRealProdCLM.symm (cornerPoint q))
  have hc : c ≠ 0 := cornerDerivative_ne_zero hq
  have hu : ‖(halfPlanePoint q)⁻¹‖ < 1 := mem_ball_zero_iff.1 (inv_halfPlanePoint_mem_ball hq)
  have hu0 : 1 + (halfPlanePoint q)⁻¹ ≠ 0 := fun h => by
    rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one] at hu
    exact lt_irrefl _ hu
  have hck : c⁻¹ = k * (1 + (halfPlanePoint q)⁻¹) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← mul_assoc, cornerDerivative_mul_cornerDeriv hq, inv_mul_cancel₀ hu0]
  obtain ⟨hs0, -, hs⟩ := Punctured.scale_spec {0} (cornerPoint q)
  have hk : ‖k‖ ≤ Punctured.unscale {0} (cornerPoint q) :=
    Real.le_sqrt_of_sq_le (by simp [puncturedDensity, k])
  have hck' : Punctured.scale {0} (cornerPoint q) * ‖c⁻¹‖ ≤ 2 := by
    have h1 : ‖1 + (halfPlanePoint q)⁻¹‖ ≤ 2 := (norm_add_le _ _).trans (by
      rw [norm_one]; linarith)
    rw [hck, norm_mul, ← mul_assoc]
    have h2 := (mul_le_mul_of_nonneg_left hk hs0.le).trans_eq hs
    nlinarith [norm_nonneg (1 + (halfPlanePoint q)⁻¹)]
  have hd := (hf.hasFDerivAt.comp q (hasFDerivAt_cornerPoint hq)).fderiv
  have e : fderiv ℝ f (cornerPoint q) = (fderiv ℝ (f ∘ cornerPoint) q).comp (planeMul c⁻¹) := by
    refine hd ▸ ContinuousLinearMap.ext fun v => ?_
    have h : equivRealProdCLM (equivRealProdCLM.symm (planeMul c⁻¹ v) * c) = v := by
      show equivRealProdCLM (equivRealProdCLM.symm
        (equivRealProdCLM (equivRealProdCLM.symm v * c⁻¹)) * c) = v
      rw [ContinuousLinearEquiv.symm_apply_apply, inv_mul_cancel_right₀ hc,
        ContinuousLinearEquiv.apply_symm_apply]
    exact congrArg (fderiv ℝ f (cornerPoint q)) h.symm
  rw [e]
  calc _ ≤ Punctured.scale {0} (cornerPoint q) *
        (‖fderiv ℝ (f ∘ cornerPoint) q‖ * (2 * ‖c⁻¹‖)) := by
        gcongr
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (by gcongr; exact Punctured.norm_planeMul_le _)
    _ = 2 * ‖fderiv ℝ (f ∘ cornerPoint) q‖ * (Punctured.scale {0} (cornerPoint q) * ‖c⁻¹‖) := by
        ring
    _ ≤ 2 * ‖fderiv ℝ (f ∘ cornerPoint) q‖ * 2 := by gcongr
    _ = _ := by ring

variable {Tα Tβ Tγ : Set X} {y v : X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {ψ : TriangleClass Tα Tβ Tγ x y v}

/-- **The frame in Euclidean space is smooth.** -/
theorem contDiffOn_euclideanFrame (hr : IsOverTriangle r K ψ)
    (he : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e) :
    ContDiffOn ℝ ∞ (euclideanFrame e r) triangleStrip :=
  contDiffOn_of_isFramedOn (isFramedOn_triangle hr) he

private theorem exists_endLimits (hr : IsOverTriangle r K ψ)
    (he : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e) :
    (∀ σ : ℤˣ, ∃ m, EndLimit (euclideanFrame e r) m σ ∧
      ((∀ x, Function.Injective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e x)) →
        ∀ s ∈ Icc (0 : ℝ) 1, Function.Injective (m s))) ∧
    ∃ m, EndLimit (euclideanFrame e r ∘ cornerPoint) m (-1) ∧
      ((∀ x, Function.Injective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e x)) →
        ∀ s ∈ Icc (0 : ℝ) 1, Function.Injective (m s)) := by
  have hfr := isFramedOn_triangle hr
  refine ⟨fun σ => ?_, exists_endLimit (isFramedOn_cornerRep hr) hr.2.2.2.2.2.2.2 he⟩
  rcases Int.units_eq_one_or σ with rfl | rfl
  · exact exists_endLimit (M := 1) (isFramedOn_endRegion hfr 1) hr.2.2.2.2.2.2.1 he
  · exact exists_endLimit (M := 1) (isFramedOn_endRegion hfr (-1)) hr.2.2.2.2.2.1 he

/-- **The frame in Euclidean space is bounded**, and so is its derivative for a metric with
strip-like ends. -/
theorem exists_euclideanFrame_le (hr : IsOverTriangle r K ψ)
    (he : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e) :
    ∃ C : ℝ, ∀ q ∈ openStrip, ‖euclideanFrame e r q‖ ≤ C ∧
      Punctured.scale {0} q * ‖fderiv ℝ (euclideanFrame e r) q‖ ≤ C := by
  have hsm := contDiffOn_euclideanFrame hr he
  obtain ⟨hend, m, hm, -⟩ := exists_endLimits hr he
  have hend' : ∀ σ : ℤˣ, ∃ M R : ℝ, 0 ≤ M ∧ ∀ q ∈ openStrip, R ≤ ((σ : ℤ) : ℝ) * q.2 →
      ‖euclideanFrame e r q‖ ≤ M ∧ ‖fderiv ℝ (euclideanFrame e r) q‖ ≤ M := fun σ =>
    let ⟨_, h, _⟩ := hend σ
    exists_jet_le h
  choose M R hM hMR using hend'
  obtain ⟨M', R', hM', hMR'⟩ := exists_jet_le hm
  obtain ⟨S, hS, hSs, hcases⟩ := openStrip_cases (max R' (max (R 1) (R (-1))))
  obtain ⟨D, hD⟩ := hS.exists_bound_of_continuousOn (hsm.continuousOn.mono hSs)
  obtain ⟨D', hD'⟩ := hS.exists_bound_of_continuousOn
    ((hsm.continuousOn_fderivWithin FarFloer.Signs.uniqueDiffOn_triangleStrip
      (by simp)).mono hSs)
  have hscale : ∀ {q : ℝ × ℝ} {b : ℝ}, ‖fderiv ℝ (euclideanFrame e r) q‖ ≤ b →
      Punctured.scale {0} q * ‖fderiv ℝ (euclideanFrame e r) q‖ ≤ b := fun {q b} h =>
    (mul_le_of_le_one_left (ContinuousLinearMap.opNorm_nonneg _)
      (Punctured.scale_spec {0} q).2.1).trans h
  refine ⟨max (max D D') (max (4 * M') (max (M 1) (M (-1)))), fun q hq => ?_⟩
  have hnhd : triangleStrip ∈ 𝓝 q := mem_of_superset (isOpen_openStrip.mem_nhds hq)
    FarFloer.Signs.openStrip_subset_triangleStrip
  simp only [le_max_iff]
  rcases hcases q hq with h | ⟨σ, h⟩ | ⟨q, hq', hq0, h, rfl⟩
  · have h' := hD' q h
    rw [fderivWithin_of_mem_nhds hnhd] at h'
    exact ⟨.inl (.inl (hD q h)), .inl (.inr (hscale h'))⟩
  · simp only [max_le_iff] at h
    rcases Int.units_eq_one_or σ with rfl | rfl
    · obtain ⟨h1, h2⟩ := hMR 1 q hq h.2.1
      exact ⟨.inr (.inr (.inl h1)), .inr (.inr (.inl (hscale h2)))⟩
    · obtain ⟨h1, h2⟩ := hMR (-1) q hq h.2.2
      exact ⟨.inr (.inr (.inr h1)), .inr (.inr (.inr (hscale h2)))⟩
  · obtain ⟨h1, h2⟩ := hMR' q hq' ((le_max_left _ _).trans h)
    refine ⟨.inr (.inl (le_trans h1 (by linarith))), .inr (.inl ?_)⟩
    exact (scale_mul_norm_fderiv_le hq0 ((hsm.contDiffAt hnhd).differentiableAt (by simp))).trans
      (by gcongr)

/-- **The frame in Euclidean space is bounded below** if `e` is an immersion. -/
theorem exists_le_euclideanFrame (hr : IsOverTriangle r K ψ)
    (he : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e)
    (hinj : ∀ x, Function.Injective
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e x)) :
    ∃ C : ℝ, ∀ q ∈ openStrip, ∀ w, ‖w‖ ≤ C * ‖euclideanFrame e r q w‖ := by
  have hfr := isFramedOn_triangle hr
  obtain ⟨hend, m, hm, hmi⟩ := exists_endLimits hr he
  have hend' : ∀ σ : ℤˣ, ∃ C R : ℝ, ∀ q ∈ openStrip, R ≤ ((σ : ℤ) : ℝ) * q.2 →
      ∀ w, ‖w‖ ≤ C * ‖euclideanFrame e r q w‖ := fun σ =>
    let ⟨_, h, hi⟩ := hend σ
    exists_norm_le_of_endLimit h (hi hinj)
  choose M R hMR using hend'
  obtain ⟨M', R', hMR'⟩ := exists_norm_le_of_endLimit hm (hmi hinj)
  obtain ⟨S, hS, hSs, hcases⟩ := openStrip_cases (max R' (max (R 1) (R (-1))))
  obtain ⟨D, ε, hε, hD⟩ := exists_thickening_norm_le (hS.image_of_continuousOn
    ((contDiffOn_euclideanFrame hr he).continuousOn.mono hSs)) (forall_mem_image.2 fun q hq =>
      (hinj (r.map q)).comp (Function.LeftInverse.injective (hfr.coframe_frame (hSs hq))))
  have hle : ∀ {a b C : ℝ}, a ≤ C * b → 0 ≤ b → C ≤ max D (max M' (max (M 1) (M (-1)))) →
      a ≤ max D (max M' (max (M 1) (M (-1)))) * b := fun h hb hC =>
    h.trans (mul_le_mul_of_nonneg_right hC hb)
  refine ⟨max D (max M' (max (M 1) (M (-1)))), fun q hq w => ?_⟩
  rcases hcases q hq with h | ⟨σ, h⟩ | ⟨q, hq', -, h, rfl⟩
  · exact hle (hD _ (self_subset_thickening hε _ (mem_image_of_mem _ h)) w) (norm_nonneg _)
      (le_max_left _ _)
  · simp only [max_le_iff] at h
    rcases Int.units_eq_one_or σ with rfl | rfl
    · exact hle (hMR 1 q hq h.2.1 w) (norm_nonneg _) (by simp)
    · exact hle (hMR (-1) q hq h.2.2 w) (norm_nonneg _) (by simp)
  · exact hle (hMR' q hq' ((le_max_left _ _).trans h) w) (norm_nonneg _) (by simp)

end Published2.Links.HolomorphicPolygon

end
