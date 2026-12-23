/-
Gauges and signs of representatives carried by a partial biholomorphism.
-/
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.NeckScaling
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Count.FramedPullback

/-!
# Signs of carried representatives

Let a partial biholomorphism carry a representative over a class to one over another class, with
its frame and its potential, and the frames and angles of framed tori at the points of the tori it
is defined at.  Then a gauge of the representative is a gauge of the carried one, with the same
potential, and for corresponding paths the two have the same orientation signs.

## Main results

* `FarFloer.Sutured.isGauge_push`: gauges are carried.
* `FarFloer.Sutured.orientationSign_push_of_isTamedPath`: the signs for corresponding tamed paths
  are the same.
* `FarFloer.Sutured.orientationSign_push`: so are the signs at the complex structure.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open FarFloer.Signs (pushDeriv)

noncomputable section

namespace FarFloer.Sutured

variable {d : ℕ} {X' X : Type*} [TopologicalSpace X'] [ChartedSpace (Fin d → ℂ) X']
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X']
  [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]

/-- The representative `r₂` is `r` carried by `Θ` with its frame and its potential, and `Θ`
carries the framed tori `F'` to `F` at its points. -/
structure IsCarried (Θ : OpenPartialHomeomorph X' X) {Tα' Tβ' : Set X'} {Tα Tβ : Set X}
    (F' : FramedTori (d := d) Tα' Tβ') (F : FramedTori (d := d) Tα Tβ) (r : StripRep d X')
    (r₂ : StripRep d X) : Prop where
  holomorphic : Θ.MDifferentiable 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ)
  contMDiffOn : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ Θ Θ.source
  mem_source : ∀ p ∈ HeegaardFloer.strip, r.map p ∈ Θ.source
  map_eq : ∀ p ∈ HeegaardFloer.strip, r₂.map p = Θ (r.map p)
  frame_eq : ∀ p ∈ HeegaardFloer.strip, r₂.frame p = (pushDeriv Θ (r.map p)).comp (r.frame p)
  potential_eq : ∀ p ∈ HeegaardFloer.strip, r₂.potential p = r.potential p
  frameα_eq : ∀ z ∈ Tα' ∩ Θ.source, ∀ v, pushDeriv Θ z (F'.frameα z v) = F.frameα (Θ z) v
  frameβ_eq : ∀ z ∈ Tβ' ∩ Θ.source, ∀ v, pushDeriv Θ z (F'.frameβ z v) = F.frameβ (Θ z) v
  angle_eq : ∀ z ∈ Tα' ∩ Tβ' ∩ Θ.source, F'.angle z = F.angle (Θ z)

variable {Θ : OpenPartialHomeomorph X' X} {Tα' Tβ' : Set X'} {Tα Tβ : Set X}
  {F' : FramedTori (d := d) Tα' Tβ'} {F : FramedTori (d := d) Tα Tβ}
  {r : StripRep d X'} {r₂ : StripRep d X} {x y : X'} {φ' : WhitneyClass Tα' Tβ' x y}
  {φ : WhitneyClass Tα Tβ (Θ x) (Θ y)}

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X'] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The carried representative reads a carried endomorphism in the same frame. -/
theorem coframe_comp_frame_push (h : IsCarried Θ F' F r r₂) (hr : r.IsOver φ')
    (hr₂ : r₂.IsOver φ) {p : ℝ × ℝ} (hp : p ∈ HeegaardFloer.strip)
    {A A' : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : ∀ v, A (pushDeriv Θ (r.map p) v) = pushDeriv Θ (r.map p) (A' v)) :
    (r₂.coframe p).comp (A.comp (r₂.frame p)) = (r.coframe p).comp (A'.comp (r.frame p)) := by
  refine ContinuousLinearMap.ext fun v => ?_
  show r₂.coframe p (A (r₂.frame p v)) = r.coframe p (A' (r.frame p v))
  have h2 : ∀ w, r₂.coframe p (r₂.frame p w) = w := fun w =>
    DFunLike.congr_fun (hr₂.2.1 p hp).2 w
  have h1 : ∀ w, r.frame p (r.coframe p w) = w := fun w =>
    DFunLike.congr_fun (hr.2.1 p hp).1 w
  conv_rhs => rw [← h2 (r.coframe p (A' (r.frame p v)))]
  rw [h.frame_eq p hp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h1, hA]

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X'] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The carried representative reads `i` in the same frame. -/
theorem coframe_mulI_frame_push (h : IsCarried Θ F' F r r₂) (hr : r.IsOver φ')
    (hr₂ : r₂.IsOver φ) {p : ℝ × ℝ} (hp : p ∈ HeegaardFloer.strip) :
    (r₂.coframe p).comp ((Gauge.mulI d).comp (r₂.frame p)) =
      (r.coframe p).comp ((Gauge.mulI d).comp (r.frame p)) :=
  coframe_comp_frame_push h hr hr₂ hp fun _ =>
    (pushDeriv_smul h.holomorphic (h.mem_source p hp) _ _).symm

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X'] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- At an end the carried frame read in the chart has the carried limit. -/
theorem convergesAtEnd_push (h : IsCarried Θ F' F r r₂) (hr : r.IsOver φ') {z : X'}
    (hz : z ∈ Θ.source) {σ : ℤˣ} (he : r.HasEnd z σ) {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hG : ContDiffOn ℝ ∞ G HeegaardFloer.strip) {L : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hL : ContDiffOn ℝ ∞ L (Icc 0 1))
    (hlim : ConvergesAtEnd (fun p => (r.frameInChart z p).comp (G p)) L σ) :
    ConvergesAtEnd (fun p => (r₂.frameInChart (Θ z) p).comp (G p))
      (fun s => (pushDeriv Θ z).comp (L s)) σ := by
  obtain ⟨R, l, hR, -, hm, hl, -⟩ := exists_rep_end hr he
  set ez := extChartAt 𝓘(ℝ, Fin d → ℂ) z with hez
  set ey := extChartAt 𝓘(ℝ, Fin d → ℂ) (Θ z)
  set g := ey ∘ Θ ∘ ez.symm
  set O := (Θ.source ∩ Θ ⁻¹' ey.source) ∩ ez.source
  have hzO : z ∈ O := ⟨⟨hz, mem_extChartAt_source (Θ z)⟩, mem_extChartAt_source z⟩
  have hO : IsOpen O :=
    (Θ.isOpen_inter_preimage (isOpen_extChartAt_source _)).inter (isOpen_extChartAt_source z)
  have himg : IsOpen (ez '' O) := by
    have := (chartAt (Fin d → ℂ) z).isOpen_image_of_subset_source hO
      (by rw [← extChartAt_source 𝓘(ℝ, Fin d → ℂ)]; exact inter_subset_right)
    simpa [ez] using this
  have hg : ∀ u ∈ O, ContDiffAt ℝ ∞ g (ez u) ∧
      (chartDeriv (Θ z) (Θ u)).comp (pushDeriv Θ u) = (fderiv ℝ g (ez u)).comp (chartDeriv z u) :=
    fun u hu => contDiffAt_chart_pushDeriv h.contMDiffOn hu.1.1 hu.2 hu.1.2
  have hA : EndLimit (fun p => fderiv ℝ g (ez (r.map p))) (fun _ => fderiv ℝ g (ez z)) σ :=
    hm.comp (Φ := fun a : ℝ × (Fin d → ℂ) => fderiv ℝ g a.2) (V := univ ×ˢ (ez '' O))
      (isOpen_univ.prod himg) (fun a ha => by
        obtain ⟨-, -, u, hu, hua⟩ := ha
        have h1 := ((hg u hu).1.fderiv_right (m := ∞) le_rfl)
        rw [hua] at h1
        exact (h1.comp a contDiffAt_snd).contDiffWithinAt)
      fun s _ => ⟨mem_univ _, mem_image_of_mem _ hzO⟩
  have hprod : EndLimit (fun p => (r.frameInChart z p).comp (G p)) L σ :=
    endLimit_of_convergesAtEnd (R := R) (fun p hp => (((contDiffWithinAt_frameInChart hr hp.1
      (hR p hp.1 (le_of_lt hp.2))).1).clm_comp (hG p hp.1)).mono inter_subset_left) hL hlim
  obtain ⟨T, δ, C, -, hT, -, hδ, -, hd⟩ := hm.exists_bounds_ge R
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 himg (ez z) (mem_image_of_mem _ hzO)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (Filter.Tendsto.eventually
    ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Filter.tendsto_id.const_mul_atTop hδ)).const_mul C)
    (gt_mem_nhds (show C * 0 < ρ by simpa using hρ)))
  refine (((hA.mul hprod).congr (T₀ := max R (max T M)) fun p hp hpR => ?_).congr_limit
    fun s _ => ?_).convergesAtEnd
  · have hsrc := hR p hp ((le_max_left _ _).trans hpR)
    have hnear : ez (r.map p) ∈ ez '' O := by
      refine hball (mem_ball_iff_norm.2 ?_)
      have h2 := hd (Transverse.endMap σ p)
        ⟨(Transverse.endMap_mem_strip σ hp).1, show T ≤ _ by
          rw [Transverse.endMap_apply]
          exact ((le_max_left _ _).trans (le_max_right _ _)).trans hpR⟩
      rw [Transverse.endMap_endMap] at h2
      refine h2.trans_lt ?_
      simpa [neg_mul, Transverse.endMap_apply] using
        hM _ (((le_max_right _ _).trans (le_max_right _ _)).trans hpR)
    obtain ⟨u, hu, hue⟩ := hnear
    rw [ez.injOn hu.2 hsrc hue] at hu
    rw [frameInChart_eq, frameInChart_eq, h.map_eq p hp, h.frame_eq p hp,
      ← ContinuousLinearMap.comp_assoc (chartDeriv (Θ z) _), (hg _ hu).2]
    rfl
  · have h0 := (hg z hzO).2
    rw [chartDeriv_self, chartDeriv_self] at h0
    exact congrArg (fun A => A.comp (L s)) h0

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X'] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- **Gauges are carried.** -/
theorem isGauge_push (h : IsCarried Θ F' F r r₂) (hr : r.IsOver φ') {k : ℤ}
    {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hxs : x ∈ Θ.source) (hys : y ∈ Θ.source)
    (hG : IsGauge F' r x y k G) :
    IsGauge F r₂ (Θ x) (Θ y) k G := by
  have hedge : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, ((s, t) : ℝ × ℝ) ∈ HeegaardFloer.strip :=
    fun s hs t => ⟨hs, mem_univ t⟩
  have hends : ∀ {z : X'} {σ : ℤˣ}, r.HasEnd z σ → z ∈ Tα' ∩ Tβ' →
      ∀ (θ : Fin d → ℝ), z ∈ Θ.source →
      ConvergesAtEnd (fun p => (r.frameInChart z p).comp (G p))
        (fun s => ((F'.frameβ z).restrictScalars ℝ).comp (TR.endRotation θ s)) σ →
      ConvergesAtEnd (fun p => (r₂.frameInChart (Θ z) p).comp (G p))
        (fun s => ((F.frameβ (Θ z)).restrictScalars ℝ).comp (TR.endRotation θ s)) σ := by
    intro z σ he hzI θ hzs hlim
    have hc := convergesAtEnd_push h hr hzs he hG.contDiffOn
      (contDiffOn_const.clm_comp (contDiffOn_rotation θ)) hlim
    have : (fun s => (pushDeriv Θ z).comp
        (((F'.frameβ z).restrictScalars ℝ).comp (TR.endRotation θ s))) =
        fun s => ((F.frameβ (Θ z)).restrictScalars ℝ).comp (TR.endRotation θ s) :=
      funext fun s => ContinuousLinearMap.ext fun v => h.frameβ_eq z ⟨hzI.2, hzs⟩ _
    exact this ▸ hc
  obtain ⟨hxI, hyI⟩ := mem_inter_of_isOver hr
  refine ⟨hG.contDiffOn, hG.bijective, fun p hp v => ?_, fun t v => ?_, fun t v => ?_, ?_, ?_⟩
  · rw [h.frame_eq p hp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      hG.map_smul_I p hp]
    exact pushDeriv_smul h.holomorphic (h.mem_source p hp) _ _
  · have h0 := hedge 0 (left_mem_Icc.2 zero_le_one) t
    rw [h.frame_eq _ h0, ContinuousLinearMap.comp_apply, hG.edge_zero, h.map_eq _ h0]
    exact h.frameβ_eq _ ⟨(map_edge_mem hr t).2, h.mem_source _ h0⟩ v
  · have h1 := hedge 1 (right_mem_Icc.2 zero_le_one) t
    rw [h.frame_eq _ h1, ContinuousLinearMap.comp_apply, hG.edge_one, h.map_eq _ h1]
    exact h.frameα_eq _ ⟨(map_edge_mem hr t).1, h.mem_source _ h1⟩ v
  · rw [← h.angle_eq x ⟨hxI, hxs⟩]
    exact hends hr.2.2.2.2.2.1 hxI _ hxs hG.left
  · rw [← h.angle_eq y ⟨hyI, hys⟩]
    exact hends hr.2.2.2.2.2.2 hyI _ hys hG.right

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X'] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The potential of a carried gauge is the same. -/
theorem gaugePotential_push (h : IsCarried Θ F' F r r₂) (hr : r.IsOver φ') (hr₂ : r₂.IsOver φ)
    (G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) {p : ℝ × ℝ} (hp : p ∈ HeegaardFloer.strip) :
    gaugePotential r₂ G p = gaugePotential r G p := by
  have hA : (r₂.coframe p).comp ((Gauge.mulI d).comp (r₂.frame p)) =
      (r.coframe p).comp ((Gauge.mulI d).comp (r.frame p)) := coframe_mulI_frame_push h hr hr₂ hp
  simp only [gaugePotential, h.potential_eq p hp]
  congr 2
  simp only [← ContinuousLinearMap.comp_assoc] at hA ⊢
  rw [hA]

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X'] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The operators for corresponding paths are the same. -/
theorem operator_push (h : IsCarried Θ F' F r r₂) (hr : r.IsOver φ') (hr₂ : r₂.IsOver φ)
    {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X'} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hJJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Θ.source, ∀ v : Fin d → ℂ,
      J s (Θ z) (pushDeriv Θ z v) = pushDeriv Θ z (J' s z v)) :
    r₂.operator J = r.operator J' := by
  funext ξ p
  by_cases hp : p ∈ HeegaardFloer.strip
  · have hA := DFunLike.congr_fun (coframe_comp_frame_push h hr hr₂ hp (A := J p.1 (r₂.map p))
      (A' := J' p.1 (r.map p)) fun v => by
        rw [h.map_eq p hp]
        exact hJJ p.1 hp.1 _ (h.mem_source p hp) v)
      (fderivWithin ℝ ξ HeegaardFloer.strip p (0, 1))
    simp only [StripRep.operator, if_pos hp, h.potential_eq p hp]
    exact congrArg
      (fun a => fderivWithin ℝ ξ HeegaardFloer.strip p (1, 0) + a + r.potential p (ξ p)) hA
  · simp only [StripRep.operator, if_neg hp]

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X'] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The operators at the complex structure are the same. -/
theorem operator_complexPath_push (h : IsCarried Θ F' F r r₂) (hr : r.IsOver φ')
    (hr₂ : r₂.IsOver φ) : r₂.operator (complexPath d X) = r.operator (complexPath d X') :=
  operator_push h hr hr₂ fun _ _ _ hz _ => (pushDeriv_smul h.holomorphic hz _ _).symm

/-- **The signs are the same** for corresponding tamed paths. -/
theorem orientationSign_push_of_isTamedPath (h : IsCarried Θ F' F r r₂) (hr : r.IsOver φ')
    (hr₂ : r₂.IsOver φ) {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X'}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJ' : IsTamedPath Tα' Tβ' J')
    (hJ : IsTamedPath Tα Tβ J) (hJJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Θ.source, ∀ v : Fin d → ℂ,
      J s (Θ z) (pushDeriv Θ z v) = pushDeriv Θ z (J' s z v))
    (hF' : F'.ExtendsLocally) (hF : F.ExtendsLocally)
    {sgn : (Fin d → ℝ) → (Fin d → ℝ) →
      (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
    (hsgn : IsModelSigns sgn)
    (hxs : x ∈ Θ.source) (hys : y ∈ Θ.source) (b : StripBorder d) :
    orientationSign sgn F (Θ x) (Θ y) J r₂ b = orientationSign sgn F' x y J' r b := by
  obtain ⟨k, G, hG, -⟩ := exists_gauge hF' hr
  have hI' := hJ'.complex
  have hI := hJ.complex
  obtain ⟨f, hf⟩ := hI'.exists_framing hF' hr
  obtain ⟨σ, hσ⟩ := exists_transportSign_scaling hJ' hF' hr f b
  obtain ⟨hxI, hyI⟩ := mem_inter_of_isOver hr
  have hop := operator_complexPath_push h hr hr₂
  have hσ₂ : TransportSign (scalingOperator r₂ J) (stripSections d) (stripTargets d)
      (stripForms d) f b σ := transportSign_congr (fun t ht ξ _ => by
    refine (congrFun (operator_push h hr hr₂ (J' := Scaling.scaledPath (fun _ _ => t) J')
      (J := Scaling.scaledPath (fun _ _ => t) J) fun s hs z hz v => ?_) ξ).symm
    obtain ⟨β, hβ, -⟩ := hJ'.exists_form z
    obtain ⟨hu, hu'⟩ := (hβ s hs).isUnit ht
    exact Signs.scaleToI_comp (bijective_pushDeriv h.holomorphic hz)
      (pushDeriv_smul h.holomorphic hz _) (hJJ s hs z hz) hu hu' v) hσ
  rw [orientationSign_eq hJ hF hr₂ hsgn (isGauge_push h hr hxs hys hG) (hop ▸ hf) hσ₂,
    orientationSign_eq hJ' hF' hr hsgn hG hf hσ]
  simp only [gaugeSign]
  obtain ⟨ha, hb⟩ := isGeneric_ends (F := F') hr k
  rw [← h.angle_eq x ⟨hxI, hxs⟩, ← h.angle_eq y ⟨hyI, hys⟩]
  exact congrArg _ ((hsgn _ _ ha hb).congr ha hb (hG.isPotential hr)
    (fun p hp => gaugePotential_push h hr hr₂ G hp) (hG.isModelFraming hI' hF' hr hf))

/-- **The signs at the complex structure are the same.** -/
theorem orientationSign_push (h : IsCarried Θ F' F r r₂) (hr : r.IsOver φ') (hr₂ : r₂.IsOver φ)
    (hI' : IsTamedPath Tα' Tβ' (complexPath d X')) (hI : IsTamedPath Tα Tβ (complexPath d X))
    (hF' : F'.ExtendsLocally) (hF : F.ExtendsLocally)
    {sgn : (Fin d → ℝ) → (Fin d → ℝ) →
      (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
    (hsgn : IsModelSigns sgn)
    (hxs : x ∈ Θ.source) (hys : y ∈ Θ.source) (b : StripBorder d) :
    orientationSign sgn F (Θ x) (Θ y) (complexPath d X) r₂ b =
      orientationSign sgn F' x y (complexPath d X') r b :=
  orientationSign_push_of_isTamedPath h hr hr₂ hI' hI
    (fun _ _ _ hz _ => (pushDeriv_smul h.holomorphic hz _ _).symm) hF' hF hsgn hxs hys b

end FarFloer.Sutured
