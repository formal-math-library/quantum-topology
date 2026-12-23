import Canon.Lemmas.FloerApplications.Signs.Triangle.Realisation.TriangleSpaces
import Canon.Lemmas.Links2.HolomorphicPolygon.StripLinearization

/-!
# The operator of a triangle is the linearised equation

A frame along a holomorphic triangle turns the operator on the triangle, in the coordinates of the
strip, into the linearisation of the equation on the disk, up to an invertible factor.  As the
operator is known on good unknowns only, a smooth map is replaced near each point by one of these.

## Main results

* `Published2.Links.HolomorphicPolygon.exists_triangleSection_eventuallyEq`: near a point of the
  open strip a smooth map is a good unknown.
* `Published2.Links.HolomorphicPolygon.frame_triangleOperator`: the operator in the frame.
-/

open scoped Manifold ContDiff Topology ComplexConjugate

open FloerAnalysis hiding triangleStrip
open HeegaardFloer hiding halfPlanePoint
open Metric Set Filter
open Complex (equivRealProdCLM)
open FarFloer.ContactIndependence (scaleBy triangleStrip triangleWeight triangleSections
  triangleTargets triangleOperator IsOverTriangle IsTriangleLinearization
  contDiffAt_frameInChart_triangle triangleOperator_congr)
open FarFloer.Signs

noncomputable section

namespace Published2.Links.HolomorphicPolygon

open Published2.HolomorphicPolygon

variable {d : ℕ}

/-- A smooth map with compact support in the open strip, times a function that is smooth there, is
smooth. -/
theorem contDiff_smul_of_tsupport {g : ℝ × ℝ → Fin d → ℂ} (hg : ContDiff ℝ ∞ g)
    (hs : tsupport g ⊆ openStrip) {w : ℝ × ℝ → ℝ} (hw : ∀ x ∈ openStrip, ContDiffAt ℝ ∞ w x) :
    ContDiff ℝ ∞ fun x => w x • g x := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ tsupport g
  · exact (hw x (hs hx)).smul hg.contDiffAt
  · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hx] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, smul_zero]

/-- A smooth map with compact support in the open strip is a good unknown of the triangle. -/
theorem mem_triangleSections_of_tsupport {g : ℝ × ℝ → Fin d → ℂ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (hs : tsupport g ⊆ openStrip) : g ∈ triangleSections d := by
  have h0 : ∀ x ∉ openStrip, g x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hs h)
  refine ⟨?_, fun t => ⟨?_, ?_⟩⟩
  · have h := indicator_weight_smul_mem_targets (g := fun x => (triangleWeight x)⁻¹ • g x)
      (hc.mono fun x hx h => hx (show (triangleWeight x)⁻¹ • g x = 0 by rw [h, smul_zero]))
      (contDiff_smul_of_tsupport hg hs fun x hx =>
        (contDiffAt_triangleWeight (openStrip_subset_triangleStrip hx).2).inv
          (triangleWeight_pos (openStrip_subset_triangleStrip hx).2).ne')
    have e : triangleStrip.indicator
        (fun x => triangleWeight x • (triangleWeight x)⁻¹ • g x) = g := by
      funext x
      by_cases hx : x ∈ triangleStrip
      · rw [indicator_of_mem hx, smul_inv_smul₀ (triangleWeight_pos hx.2).ne']
      · rw [indicator_of_notMem hx, h0 x fun h => hx (openStrip_subset_triangleStrip h)]
    rwa [e] at h
  · rw [h0 _ fun h => by simpa using h.1.1]
    exact fun _ => rfl
  · rw [h0 _ fun h => by simpa using h.1.2]
    exact fun _ => rfl

/-- Near a point of the open strip a smooth map is a good unknown. -/
theorem exists_triangleSection_eventuallyEq {ζ : ℝ × ℝ → Fin d → ℂ}
    (hζ : ContDiffOn ℝ ∞ ζ openStrip) {p : ℝ × ℝ} (hp : p ∈ openStrip) :
    ∃ ζ' ∈ triangleSections d, ζ' =ᶠ[𝓝 p] ζ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_openStrip p hp
  let χ : ContDiffBump p := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hts : tsupport (fun x => χ x • ζ x) ⊆ closedBall p (ε / 2) :=
    (closure_mono (Function.support_smul_subset_left _ _)).trans_eq χ.tsupport_eq
  have hcl : closedBall p (ε / 2) ⊆ openStrip :=
    (closedBall_subset_ball (by linarith)).trans hball
  refine ⟨fun x => χ x • ζ x, mem_triangleSections_of_tsupport ?_ ?_ (hts.trans hcl), ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ closedBall p (ε / 2)
    · exact χ.contDiffAt.smul (hζ.contDiffAt (isOpen_openStrip.mem_nhds (hcl hx)))
    · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
      exact image_eq_zero_of_notMem_tsupport (f := fun x => χ x • ζ x) fun h => hy (hts h)
  · exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall p (ε / 2))
      (subset_closure.trans hts)
  · filter_upwards [χ.eventuallyEq_one] with x hx
    rw [hx, Pi.one_apply, one_smul]

/-- The derivative of the map of the strip to the disc. -/
def stripRate (p : ℝ × ℝ) : ℂ :=
  deriv stripMap (equivRealProdCLM.symm p)

/-- The points of the open strip as complex numbers. -/
theorem re_symm_mem {p : ℝ × ℝ} (hp : p ∈ openStrip) :
    (equivRealProdCLM.symm p).re ∈ Ioo (0 : ℝ) 1 := by
  simpa [Complex.equivRealProdCLM_symm_apply] using hp.1

/-- The point of the disk of a point of the strip. -/
theorem stripPoint_eq (p : ℝ × ℝ) : stripPoint p = stripMap (equivRealProdCLM.symm p) := by
  rw [FloerAnalysis.Orientation.stripPoint_eq_stripMap, Complex.equivRealProdCLM_symm_apply]

/-- The derivative of the map of the strip to the disk is complex linear. -/
theorem hasFDerivAt_stripPoint {p : ℝ × ℝ} (hp : p ∈ openStrip) :
    HasFDerivAt stripPoint ((ContinuousLinearMap.mul ℝ ℂ (stripRate p)).comp
      (equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)) p := by
  have hre := re_symm_mem hp
  have hg := (hasDerivAt_stripMap
    (exp_pi_I_mul_add_I_ne_zero hre.1.le hre.2.le)).differentiableAt.hasDerivAt
  have h := (hg.hasFDerivAt.restrictScalars ℝ).comp p equivRealProdCLM.symm.hasFDerivAt
  refine (h.congr_of_eventuallyEq (Eventually.of_forall stripPoint_eq)).congr_fderiv ?_
  ext <;> simp [stripRate, mul_comm]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- **The operator in the frame.**  Where the vector field `ξ` is the unknown `ζ` in the frame, the
operator of `ζ` in the frame is the linearised equation of `ξ`, up to an invertible factor. -/
theorem frame_triangleOperator {Tα Tβ Tγ : Set X} {x y v : X} {r : StripRep d X}
    {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {ψ : TriangleClass Tα Tβ Tγ x y v}
    (hr : IsOverTriangle r K ψ) (hlin : IsTriangleLinearization r K)
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ)
    (hmap : ∀ q ∈ triangleStrip, r.map q = diskExtension u (stripPoint q))
    (hsq : ∀ z ∈ puncturedTriangle, ∀ q w, K z q (K z q w) = -w)
    {ζ : ℝ × ℝ → Fin d → ℂ} (hζ : ContDiffOn ℝ ∞ ζ openStrip)
    {ξ : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (diskExtension u z)}
    (hξ : ∀ q ∈ openStrip, (show Fin d → ℂ from ξ (stripPoint q)) = r.frame q (ζ q)) {p : ℝ × ℝ}
    (hp : p ∈ openStrip) :
    r.frame p (triangleOperator r K ζ p) = triangleWeight p •
      scaleBy (conj (stripRate p)) (K (stripPoint p) (diskExtension u (stripPoint p)))
        (linearization K (diskExtension u) ξ (stripPoint p)) := by
  obtain ⟨ζ', hζ', heq⟩ := exists_triangleSection_eventuallyEq hζ hp
  have hpt : p ∈ triangleStrip := openStrip_subset_triangleStrip hp
  have hO : openStrip ∈ 𝓝 p := isOpen_openStrip.mem_nhds hp
  have hre := re_symm_mem hp
  have hball : stripPoint p ∈ ball (0 : ℂ) 1 := by
    rw [stripPoint_eq]
    exact FloerAnalysis.StripDisc.stripMap_mem_ball hre
  have hpunct : stripPoint p ∈ puncturedTriangle := by
    rw [FloerAnalysis.Orientation.stripPoint_eq_stripMap]
    exact FloerAnalysis.trianglePoint_mem hpt
  obtain ⟨-, -, hs, he⟩ := id hu
  have hmp : r.map p = diskExtension u (stripPoint p) := hmap p hpt
  -- the field, read in the chart at the point
  have hread : ∀ q ∈ openStrip, readField (diskExtension u) ξ (diskExtension u (stripPoint p))
      (stripPoint q) = r.frameInChart (r.map p) q (ζ q) := fun q hq => by
    rw [readField, StripRep.frameInChart, ← hmp, hmap q (openStrip_subset_triangleStrip hq)]
    exact congrArg _ (hξ q hq)
  have hF : DifferentiableAt ℝ (fun q => r.frameInChart (r.map p) q (ζ q)) p :=
    ((contDiffAt_frameInChart_triangle hr hp
      (mem_extChartAt_source (r.map p))).1.differentiableAt (by simp)).clm_apply
      ((hζ.contDiffAt hO).differentiableAt (by simp))
  have hdiff : DifferentiableAt ℝ (readField (diskExtension u) ξ (diskExtension u (stripPoint p)))
      (stripPoint p) := by
    have hI : equivRealProdCLM (stripInv (stripPoint p)) = p := by
      rw [stripPoint_eq, FloerAnalysis.stripInv_stripMap (Ioo_subset_Icc_self hre)]
      exact equivRealProdCLM.apply_symm_apply p
    have hi : DifferentiableAt ℝ (fun w => equivRealProdCLM (stripInv w)) (stripPoint p) :=
      equivRealProdCLM.differentiableAt.comp _
        ((HeegaardFloer.differentiableOn_stripInv.differentiableAt
          (isOpen_ball.mem_nhds hball)).restrictScalars ℝ)
    refine (DifferentiableAt.comp (stripPoint p) (f := fun w => equivRealProdCLM (stripInv w))
      (g := fun q => r.frameInChart (r.map p) q (ζ q)) (by rwa [hI]) hi).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hball] with w hw
    have hw' := mem_ball_zero_iff.1 hw
    have hq : equivRealProdCLM (stripInv w) ∈ openStrip :=
      ⟨⟨HeegaardFloer.re_stripInv_pos hw', HeegaardFloer.re_stripInv_lt_one hw'⟩, mem_univ _⟩
    have e : stripPoint (equivRealProdCLM (stripInv w)) = w := by
      rw [stripPoint_eq, ContinuousLinearEquiv.symm_apply_apply,
        HeegaardFloer.stripMap_stripInv hw']
    rw [Function.comp_apply, ← hread _ hq, e]
  have key := linearization_comp (J := K) (u := diskExtension u) (ξ := ξ) (c := stripRate p)
    (hasFDerivAt_stripPoint hp) (by simp [Complex.equivRealProdCLM_symm_apply])
    (by simp [Complex.equivRealProdCLM_symm_apply, mul_comm]) (hsq _ hpunct)
    ((hs.contMDiffAt (isOpen_ball.mem_nhds hball)).mdifferentiableAt (by simp)) (he _ hball) hdiff
  have h1 : (fun q => readField (diskExtension u) ξ (diskExtension u (stripPoint p))
      (stripPoint q)) =ᶠ[𝓝 p] fun q => r.frameInChart (r.map p) q (ζ' q) := by
    filter_upwards [hO, heq] with q hq hq'
    rw [hread q hq, hq']
  have h2 : (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) (diskExtension u (stripPoint p))
      (diskExtension u (stripPoint q))) =ᶠ[𝓝 p]
      fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map q) := by
    filter_upwards [hO] with q hq
    rw [hmap q (openStrip_subset_triangleStrip hq), hmp]
  have h3 : (show Fin d → ℂ from ξ (stripPoint p)) = r.frame p (ζ' p) := by
    rw [hξ p hp, heq.self_of_nhds]
  rw [← key, ← triangleOperator_congr r K heq, hlin ζ' hζ' p hp,
    h1.fderiv_eq, h2.fderiv_eq, ← h3, hmp]

end Published2.Links.HolomorphicPolygon

end
