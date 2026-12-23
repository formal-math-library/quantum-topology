/-
Gauges of representatives, and the index of their operators.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.Ends

/-!
# Gauges of representatives

The frame of a strip between two totally real subsets has a gauge in which it is complex linear,
real on the edges exactly for real vectors, and tends at the ends to complex bases rotated with
constant speeds.  In it a tamed path of almost complex structures is a tamed field, so the operator
of the strip is realised by a Fredholm operator, whose index is read off from the speeds.  The
complex structure of the manifold only has to be smooth; no frames of the two subsets are needed.

## Main definitions and results

* `SeidelSmith.StripIndex.IsStripGauge`: such gauges.
* `SeidelSmith.StripIndex.exists_stripGauge`: they exist.
* `SeidelSmith.StripIndex.IsStripGauge.isFredholm_index`: the index.
* `SeidelSmith.StripIndex.IsStripGauge.realises`: the realisation.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis
  FloerAnalysis.Orientation

noncomputable section

namespace SeidelSmith.StripIndex

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- A gauge of a representative: in it the frame is complex linear, the real vectors of the edges
are those of the frame, and at the ends it tends to complex bases rotated with constant speeds. -/
structure IsStripGauge (r : StripRep d X) (x y : X) (Bm Bp : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (θm θp : Fin d → ℝ) (G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ G strip
  isUnit : ∀ q ∈ strip, IsUnit (G q)
  commute : ∀ q ∈ strip, Commute (r.frame q * G q) (Gauge.mulI d)
  edge : ∀ q ∈ strip, q.1 = 0 ∨ q.1 = 1 → ∀ v, G q v ∈ realVectors d ↔ v ∈ realVectors d
  left : EndLimit (fun q => r.frameInChart x q * G q) (fun s => Bm * TR.endRotation θm s) (-1)
  right : EndLimit (fun q => r.frameInChart y q * G q) (fun s => Bp * TR.endRotation θp s) 1

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X} {r : StripRep d X}
  {φ : WhitneyClass Tα Tβ x y} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- The almost complex structures read in the frame tend at an end to those at the point read in
the limit of the frame. -/
theorem endLimit_lead (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hr : r.IsOver φ) {z : X}
    {σ : ℤˣ} {l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hmap : EndLimit (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map q))
      (fun _ => extChartAt 𝓘(ℝ, Fin d → ℂ) z z) σ)
    (hsrc : ∃ R, ∀ q ∈ strip, R ≤ ((σ : ℤ) : ℝ) * q.2 →
      r.map q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source)
    (hl : EndLimit (r.frameInChart z) l σ) (hlu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (l s)) :
    EndLimit (lead r J) (fun s => Ring.inverse (l s) * GLUB.flatPath J s z * l s) σ := by
  obtain ⟨R, hR⟩ := hsrc
  have hc : EndLimit (fun p => coefficients J z (p.1, extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map p)))
      (fun s => GLUB.flatPath J s z) σ :=
    (hmap.comp (Φ := coefficients J z) (V := univ ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).target)
      (isOpen_univ.prod (isOpen_extChartAt_target z))
      ((contDiffOn_coefficients hJ.2 z).mono fun a ha => ⟨ha.1.1, ha.2.2⟩)
      fun s _ => ⟨mem_univ _, mem_extChartAt_target z⟩).congr_limit
      fun s _ => (coefficients_self J z s).symm
  exact (((hl.inverse hlu).mul hc).mul hl).congr (T₀ := R) fun p hp hT =>
    lead_eq_chart hr hp (hR p hp hT)

/-- **The coefficients at an end** of a representative. -/
theorem exists_hasEndFrame (hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath X))
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hr : r.IsOver φ) {z : X} {σ : ℤˣ}
    (he : r.HasEnd z σ) :
    ∃ l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      HasEndFrame (lead r (complexStructurePath X)) (lead r J) r.potential l
        (fun s => GLUB.flatPath J s z) σ ∧
      EndLimit (r.frameInChart z) l σ ∧
      EndLimit (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map q))
        (fun _ => extChartAt 𝓘(ℝ, Fin d → ℂ) z z) σ ∧
      ∃ R, ∀ q ∈ strip, R ≤ ((σ : ℤ) : ℝ) * q.2 →
        r.map q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source := by
  obtain ⟨R, l, hR, hlu, hmap, hl, hpot⟩ := exists_rep_end hr he
  exact ⟨l, ⟨hl.contDiffOn_limit, hlu, endLimit_lead hI hr hmap ⟨R, hR⟩ hl hlu,
    endLimit_lead hJ hr hmap ⟨R, hR⟩ hl hlu, hpot⟩, hl, hmap, R, hR⟩

/-- The complex structure read in the frame. -/
theorem frame_lead (hr : r.IsOver φ) {q : ℝ × ℝ} (hq : q ∈ strip) :
    r.frame q * lead r J q = GLUB.flatPath J q.1 (r.map q) * r.frame q := by
  rw [show lead r J q = r.coframe q * (GLUB.flatPath J q.1 (r.map q) * r.frame q) from rfl,
    ← mul_assoc, show r.frame q * r.coframe q = 1 from (hr.2.1 q hq).1, one_mul]

/-- On the edges the frame carries the real vectors to isotropic vectors. -/
theorem isotropic_frame (hr : r.IsOver φ) {β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ}
    {q : ℝ × ℝ} (he : q.1 = 0 ∨ q.1 = 1)
    (hα : r.map q ∈ Tα → ∀ v ∈ tangentVectors Tα (r.map q), ∀ w ∈ tangentVectors Tα (r.map q),
      β v w = 0)
    (hβ : r.map q ∈ Tβ → ∀ v ∈ tangentVectors Tβ (r.map q), ∀ w ∈ tangentVectors Tβ (r.map q),
      β v w = 0) : IsIsotropicReal (β.bilinearComp (r.frame q) (r.frame q)) := by
  obtain ⟨s, t⟩ := q
  intro v w hv hw
  rcases he with e | e <;> simp only at e <;> subst e
  · exact hβ (map_edge_mem hr t).2 _ ((hr.2.2.2.2.1 t).2 ▸ mem_image_of_mem _ hv) _
      ((hr.2.2.2.2.1 t).2 ▸ mem_image_of_mem _ hw)
  · exact hα (map_edge_mem hr t).1 _ ((hr.2.2.2.2.1 t).1 ▸ mem_image_of_mem _ hv) _
      ((hr.2.2.2.2.1 t).1 ▸ mem_image_of_mem _ hw)

/-- In the limit of the frame at an end the real vectors are the tangent vectors at both edges, and
the edges are totally real. -/
theorem end_spec (hflatα : GLUB.IsFlattened (d := d) Tα) (hflatβ : GLUB.IsFlattened (d := d) Tβ)
    (hI : IsTamedPath Tα Tβ (complexStructurePath (d := d) X)) (hr : r.IsOver φ) {z : X}
    (hz : z ∈ Tα ∩ Tβ) {σ : ℤˣ} {l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hmap : EndLimit (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map q))
      (fun _ => extChartAt 𝓘(ℝ, Fin d → ℂ) z z) σ)
    (hsrc : ∃ R, ∀ q ∈ strip, R ≤ ((σ : ℤ) : ℝ) * q.2 →
      r.map q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source)
    (hl : EndLimit (r.frameInChart z) l σ) (hlu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (l s))
    {B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {θ : Fin d → ℝ} (hB : IsEndBasis Tα Tβ z B θ) :
    (∀ v ∈ realVectors d, Ring.inverse (l 0) (B v) ∈ realVectors d ∧
      Ring.inverse (l 1) (B (TR.endRotation θ 1 v)) ∈ realVectors d) ∧
    (∀ v ∈ realVectors d, l 0 v ∈ tangentVectors Tβ z ∧ l 1 v ∈ tangentVectors Tα z) ∧
    ∀ c : ℝ, c = 0 ∨ c = 1 →
      IsUnit (Gauge.edgeMap (Ring.inverse (l c) * Gauge.mulI d * l c)) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hcancel : ∀ {c : ℝ}, c ∈ Icc (0 : ℝ) 1 → ∀ v, l c (Ring.inverse (l c) v) = v :=
    fun hc v => DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hlu _ hc)) v
  have hreal : ∀ v ∈ realVectors d, Ring.inverse (l 0) (B v) ∈ realVectors d ∧
      Ring.inverse (l 1) (B (TR.endRotation θ 1 v)) ∈ realVectors d := fun v hv => by
    refine ⟨mem_realVectors_of_endLimit hflatβ h0 (fun t => (hr.2.2.2.2.1 t).2) hz.2 hmap hsrc hl
      (hlu 0 h0) ?_, mem_realVectors_of_endLimit hflatα h1 (fun t => (hr.2.2.2.2.1 t).1) hz.1 hmap
      hsrc hl (hlu 1 h1) ?_⟩
    · rw [hcancel h0]
      exact hB.snd v hv
    · rw [hcancel h1]
      exact hB.fst v hv
  have htan : ∀ {c : ℝ} {R : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, c ∈ Icc (0 : ℝ) 1 → IsUnit R →
      (∀ v ∈ realVectors d, Ring.inverse (l c) (R v) ∈ realVectors d) →
      ∀ v ∈ realVectors d, ∃ w ∈ realVectors d, l c v = R w := fun {c R} hc hR hRv v hv => by
    have hu : IsUnit (Ring.inverse (l c) * R) := (hlu c hc).ringInverse.mul hR
    refine ⟨_, inverse_mem_realVectors hu hRv hv, ?_⟩
    have h2 : (Ring.inverse (l c) * R) (Ring.inverse (Ring.inverse (l c) * R) v) = v :=
      DFunLike.congr_fun (Ring.mul_inverse_cancel _ hu) v
    conv_lhs => rw [← h2]
    exact hcancel hc _
  have hmem : ∀ v ∈ realVectors d, l 0 v ∈ tangentVectors Tβ z ∧ l 1 v ∈ tangentVectors Tα z := by
    intro v hv
    obtain ⟨w, hw, e⟩ := htan h0 hB.isUnit (fun u hu => (hreal u hu).1) v hv
    obtain ⟨w', hw', e'⟩ := htan h1 (hB.isUnit.mul (isUnit_endRotation θ 1))
      (fun u hu => (hreal u hu).2) v hv
    rw [e, e']
    exact ⟨hB.snd w hw, hB.fst w' hw'⟩
  refine ⟨hreal, hmem, fun c hc => ?_⟩
  obtain ⟨β, hβ, hα, hβ'⟩ := hI.exists_form z
  have hcI : c ∈ Icc (0 : ℝ) 1 := by rcases hc with rfl | rfl <;> simp
  refine Gauge.isUnit_edgeMap (b := β.bilinearComp (l c) (l c)) (fun v hv => ?_)
    fun v w hv hw => ?_
  · have hne : l c v ≠ 0 := fun e =>
      hv ((ContinuousLinearMap.isUnit_iff_bijective.1 (hlu c hcI)).1 (e.trans (map_zero _).symm))
    have h2 : l c ((Ring.inverse (l c) * Gauge.mulI d * l c) v) = Gauge.mulI d (l c v) :=
      hcancel hcI _
    rw [ContinuousLinearMap.bilinearComp_apply, h2]
    exact (hβ 0 h0).pos _ hne
  · rw [ContinuousLinearMap.bilinearComp_apply]
    rcases hc with rfl | rfl
    · exact hβ' hz.2 _ (hmem v hv).1 _ (hmem w hw).1
    · exact hα hz.1 _ (hmem v hv).2 _ (hmem w hw).2

/-- **Gauges exist.** -/
theorem exists_stripGauge (hflatα : GLUB.IsFlattened (d := d) Tα)
    (hflatβ : GLUB.IsFlattened (d := d) Tβ)
    (hI : IsTamedPath Tα Tβ (complexStructurePath (d := d) X)) (hr : r.IsOver φ)
    {Bm Bp : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {θm θp : Fin d → ℝ}
    (hx : IsEndBasis Tα Tβ x Bm θm) (hy : IsEndBasis Tα Tβ y Bp θp) :
    ∃ (G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
      (θ : Fin d → ℝ), IsStripGauge r x y Bm B θm θ G ∧ IsEndBasis Tα Tβ y B θ ∧
        ∀ k, ∃ n : ℤ, θ k = θp k + n * Real.pi := by
  obtain ⟨lm, hm, hlm, hmapm, hsrcm⟩ := exists_hasEndFrame hI.1 hI.1 hr hr.2.2.2.2.2.1
  obtain ⟨lp, hp, hlp, hmapp, hsrcp⟩ := exists_hasEndFrame hI.1 hI.1 hr hr.2.2.2.2.2.2
  obtain ⟨hxI, hyI⟩ := mem_inter_of_isOver hr
  obtain ⟨hrm, -, hem⟩ := end_spec hflatα hflatβ hI hr hxI hmapm hsrcm hlm hm.isUnit hx
  obtain ⟨hrp, htp, hep⟩ := end_spec hflatα hflatβ hI hr hyI hmapp hsrcp hlp hp.isUnit hy
  have hframe : ∀ {l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, (∀ s ∈ Icc (0 : ℝ) 1, IsUnit (l s)) →
      ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (Ring.inverse (l s)) ∧
        Ring.inverse (l s) * Gauge.mulI d * l s * Ring.inverse (l s) =
          Ring.inverse (l s) * Gauge.mulI d := fun hl s hs =>
    ⟨(hl s hs).ringInverse, by rw [mul_assoc, Ring.mul_inverse_cancel _ (hl s hs), mul_one]⟩
  have hedge : ∀ q ∈ strip, q.1 = 0 ∨ q.1 = 1 →
      IsUnit (Gauge.edgeMap (lead r (complexStructurePath (d := d) X) q)) := fun q hq he => by
    obtain ⟨β, hβ, hα, hβ'⟩ := hI.exists_form (r.map q)
    refine Gauge.isUnit_edgeMap (b := β.bilinearComp (r.frame q) (r.frame q)) (fun v hv => ?_)
      (isotropic_frame hr he hα hβ')
    have hne : r.frame q v ≠ 0 := fun e => hv ((ContinuousLinearMap.isUnit_iff_bijective.1
      (isUnit_frame hr hq)).1 (e.trans (map_zero _).symm))
    rw [ContinuousLinearMap.bilinearComp_apply, ← mul_apply_eq_comp, frame_lead hr hq]
    exact (hβ q.1 hq.1).pos _ hne
  obtain ⟨G, B, θ, hG, hGI, hGe, hGm, hGp, hB, hBI, hBr, hθ⟩ := exists_gauge
    (((hasUniformDerivBounds_coefficients hr hI.1).1.1 ()).of_le (n := ∞) (m := ∞) le_rfl)
    (fun q hq => ContinuousLinearMap.ext fun v => lead_lead hr hI.1 hq v)
    hm.reference hp.reference
    (mm := fun s => Ring.inverse (lm s)) (mp := fun s => Ring.inverse (lp s))
    (contDiffOn_inverse hm.contDiffOn hm.isUnit) (contDiffOn_inverse hp.contDiffOn hp.isUnit)
    (hframe hm.isUnit) (hframe hp.isUnit) hedge hem hep hx.isUnit hx.commute
    hy.isUnit hy.commute hrm hrp
  have hlimit : ∀ {l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {σ : ℤˣ} {z : X}
      {C : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {ψ : Fin d → ℝ}, (∀ s ∈ Icc (0 : ℝ) 1, IsUnit (l s)) →
      EndLimit (r.frameInChart z) l σ →
      EndLimit G (fun s => Ring.inverse (l s) * C * TR.endRotation ψ s) σ →
      EndLimit (fun q => r.frameInChart z q * G q) (fun s => C * TR.endRotation ψ s) σ :=
    fun hlu hl hG => (hl.mul hG).congr_limit fun s hs => by
      beta_reduce
      rw [mul_assoc (Ring.inverse _), ← mul_assoc, Ring.mul_inverse_cancel _ (hlu s hs), one_mul]
  refine ⟨G, B, θ, ⟨hG, fun q hq => (hGI q hq).1, fun q hq => ?_, hGe, hlimit hm.isUnit hlm hGm,
    hlimit hp.isUnit hlp hGp⟩, ⟨hB, hBI, fun k n hk => ?_, fun v hv => ?_, fun v hv => ?_⟩, hθ⟩
  · calc r.frame q * G q * Gauge.mulI d
        = r.frame q * lead r (complexStructurePath X) q * G q := by
          rw [mul_assoc, ← (hGI q hq).2, mul_assoc]
      _ = Gauge.mulI d * (r.frame q * G q) := by
          rw [frame_lead hr hq, mul_assoc]
          rfl
  · obtain ⟨m, hm⟩ := hθ k
    exact hy.isGeneric k (n - m) (by push_cast; linarith)
  · have h := (htp _ (hBr v hv).1).1
    rwa [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ (hp.isUnit 0 (by simp)),
      one_apply_eq_self] at h
  · have h := (htp _ (hBr v hv).2).2
    rwa [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ (hp.isUnit 1 (by simp)),
      one_apply_eq_self] at h

/-- The limit at an end of a gauge. -/
theorem endLimit_gauge (hr : r.IsOver φ) {z : X} {σ : ℤˣ}
    {l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hsrc : ∃ R, ∀ q ∈ strip, R ≤ ((σ : ℤ) : ℝ) * q.2 →
      r.map q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source)
    (hl : EndLimit (r.frameInChart z) l σ) (hlu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (l s))
    {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {θ : Fin d → ℝ}
    (hG : EndLimit (fun q => r.frameInChart z q * G q) (fun s => B * TR.endRotation θ s) σ) :
    EndLimit G (fun s => Ring.inverse (l s) * B * TR.endRotation θ s) σ := by
  obtain ⟨R, hR⟩ := hsrc
  refine (((hl.inverse hlu).mul hG).congr (T₀ := R) fun q hq hqR => ?_).congr_limit
    fun s _ => mul_assoc _ _ _
  rw [← mul_assoc, Ring.inverse_mul_cancel _ (frameInChart_inverse (hr.2.1 q hq) (hR q hq hqR)),
    one_mul]

namespace IsStripGauge

variable {Bm Bp : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {θm θp : Fin d → ℝ}
  {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The frame followed by the gauge carries the path in the gauge to the path. -/
theorem pathInGauge_eq (hG : IsStripGauge r x y Bm Bp θm θp G) (hr : r.IsOver φ) {q : ℝ × ℝ}
    (hq : q ∈ strip) :
    pathInGauge r J G q =
      Ring.inverse (r.frame q * G q) * GLUB.flatPath J q.1 (r.map q) * (r.frame q * G q) := by
  have hM : IsUnit (r.frame q * G q) := (isUnit_frame hr hq).mul (hG.isUnit q hq)
  have h : r.frame q * G q * pathInGauge r J G q =
      GLUB.flatPath J q.1 (r.map q) * (r.frame q * G q) := by
    rw [pathInGauge, ← mul_assoc, ← mul_assoc, mul_assoc (r.frame q) (G q),
      Ring.mul_inverse_cancel _ (hG.isUnit q hq), mul_one, frame_lead hr hq, mul_assoc]
  rw [mul_assoc (Ring.inverse _), ← h, ← mul_assoc, Ring.inverse_mul_cancel _ hM, one_mul]

/-- **Read in a gauge a tamed path is a tamed field.** -/
theorem isTamedField (hG : IsStripGauge r x y Bm Bp θm θp G)
    (hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X))
    (hJ : IsTamedPath Tα Tβ J) (hr : r.IsOver φ) (hx : IsEndBasis Tα Tβ x Bm θm)
    (hy : IsEndBasis Tα Tβ y Bp θp) :
    IsTamedField θm θp (pathInGauge r J G) (endLead J x Bm θm) (endLead J y Bp θp) := by
  obtain ⟨lm, hm, hlm, -, hsrcm⟩ := exists_hasEndFrame hI hJ.1 hr hr.2.2.2.2.2.1
  obtain ⟨lp, hp, hlp, -, hsrcp⟩ := exists_hasEndFrame hI hJ.1 hr hr.2.2.2.2.2.2
  have hend : ∀ {z : X} {B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {θ : Fin d → ℝ}, z ∈ Tα ∩ Tβ →
      IsEndBasis Tα Tβ z B θ → IsTamedEnd θ (endLead J z B θ) := fun {z B θ} hz hB => by
    obtain ⟨β, hβ, hα, hβ'⟩ := hJ.exists_form z
    exact isTamedEnd_of_form hB.isUnit hB.commute hβ
      (fun v hv w hw => hβ' hz.2 _ (hB.snd v hv) _ (hB.snd w hw))
      fun v hv w hw => hα hz.1 _ (hB.fst v hv) _ (hB.fst w hw)
  refine ⟨((contDiffOn_inverse hG.contDiffOn hG.isUnit).mul
      (((hasUniformDerivBounds_coefficients hr hJ.1).1.1 ()).of_le le_rfl)).mul hG.contDiffOn,
    hm.endLimit_lead hx.isUnit (endLimit_gauge hr hsrcm hlm hm.isUnit hG.left),
    hp.endLimit_lead hy.isUnit (endLimit_gauge hr hsrcp hlp hp.isUnit hG.right), fun q hq => ?_,
    hend (mem_inter_of_isOver hr).1 hx, hend (mem_inter_of_isOver hr).2 hy⟩
  obtain ⟨β, hβ, hα, hβ'⟩ := hJ.exists_form (r.map q)
  refine ⟨β.bilinearComp (r.frame q * G q) (r.frame q * G q), ?_, fun he v w hv hw => ?_⟩
  · rw [hG.pathInGauge_eq hr hq]
    exact (hβ q.1 hq.1).conj ((isUnit_frame hr hq).mul (hG.isUnit q hq))
      fun v => DFunLike.congr_fun (hG.commute q hq).eq v
  · exact isotropic_frame hr he hα hβ' (G q v) (G q w) ((hG.edge q hq he v).2 hv)
      ((hG.edge q hq he w).2 hw)

/-- **The index.** The operator of a representative for a tamed path is Fredholm, and its index is
the difference of the numbers of multiples of `π` below the speeds of a gauge. -/
theorem isFredholm_index {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hG : IsStripGauge r x y Bm Bp θm θp G)
    (hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X))
    (hJ : IsTamedPath Tα Tβ J) (hr : r.IsOver φ) (hx : IsEndBasis Tα Tβ x Bm θm)
    (hy : IsEndBasis Tα Tβ y Bp θp) :
    (TR.linOperator (lead r J) r.potential : TR.StripSections d p →L[ℝ]
        Lp (Fin d → ℂ) p stripVolume).IsFredholm ∧
      (TR.linOperator (lead r J) r.potential : TR.StripSections d p →L[ℝ]
        Lp (Fin d → ℂ) p stripVolume).toLinearMap.index =
        ∑ k, ⌊θp k / Real.pi⌋ - ∑ k, ⌊θm k / Real.pi⌋ := by
  obtain ⟨lm, hm, hlm, -, hsrcm⟩ := exists_hasEndFrame hI hJ.1 hr hr.2.2.2.2.2.1
  obtain ⟨lp, hpe, hlp, -, hsrcp⟩ := exists_hasEndFrame hI hJ.1 hr hr.2.2.2.2.2.2
  have hGm := endLimit_gauge hr hsrcm hlm hm.isUnit hG.left
  have hGp := endLimit_gauge hr hsrcp hlp hpe.isUnit hG.right
  obtain ⟨hA, hP⟩ := hasUniformDerivBounds_coefficients hr hJ.1
  exact isFredholm_index_of_gauge hp hp' ((hA.1 ()).of_le le_rfl) hm.lead hpe.lead
    ((hP.1 ()).of_le le_rfl) hm.potential hpe.potential hG.contDiffOn hG.isUnit hGm hGp
    (fun s hs => ((hm.isUnit s hs).ringInverse.mul hx.isUnit).mul (isUnit_endRotation θm s))
    (fun s hs => ((hpe.isUnit s hs).ringInverse.mul hy.isUnit).mul (isUnit_endRotation θp s))
    hG.edge (hG.isTamedField hI hJ hr hx hy) hx.isGeneric hy.isGeneric
    (hm.endLimit_potential hx.isUnit hGm) (hpe.endLimit_potential hy.isUnit hGp)

/-- The edges of a representative move the real vectors uniformly off the real ones. -/
theorem exists_edge_bound (hG : IsStripGauge r x y Bm Bp θm θp G)
    (hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X))
    (hJ : IsTamedPath Tα Tβ J) (hr : r.IsOver φ) (hx : IsEndBasis Tα Tβ x Bm θm)
    (hy : IsEndBasis Tα Tβ y Bp θp) :
    ∃ k : ℝ, ∀ q ∈ strip, q.1 = 0 ∨ q.1 = 1 → ∀ v,
      ‖v‖ ≤ k * (‖TorusChart.coordIm d v‖ + ‖TorusChart.coordIm d (lead r J q v)‖) := by
  obtain ⟨lm, hm, hlm, -, hsrcm⟩ := exists_hasEndFrame hI hJ.1 hr hr.2.2.2.2.2.1
  obtain ⟨lp, hp, hlp, -, hsrcp⟩ := exists_hasEndFrame hI hJ.1 hr hr.2.2.2.2.2.2
  have hGm := endLimit_gauge hr hsrcm hlm hm.isUnit hG.left
  have hGp := endLimit_gauge hr hsrcp hlp hp.isUnit hG.right
  obtain ⟨c, hc⟩ := (hG.isTamedField hI hJ hr hx hy).exists_edge_bound
  obtain ⟨C, -, hC⟩ := (hasBoundedDeriv_of_endLimits hG.contDiffOn hGp hGm).uniform.exists_norm_le
  obtain ⟨C', hC'0, hC'⟩ := (hasBoundedDeriv_of_endLimits
    (contDiffOn_inverse hG.contDiffOn hG.isUnit)
    (hGp.inverse fun s hs => ((hp.isUnit s hs).ringInverse.mul hy.isUnit).mul
      (isUnit_endRotation θp s))
    (hGm.inverse fun s hs => ((hm.isUnit s hs).ringInverse.mul hx.isUnit).mul
      (isUnit_endRotation θm s))).uniform.exists_norm_le
  refine ⟨|C| * (|c| * C'), fun q hq he v => ?_⟩
  have hGv : ∀ w, G q (Ring.inverse (G q) w) = w := fun w =>
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hG.isUnit q hq)) w
  have him : ∀ w, ‖TorusChart.coordIm d (Ring.inverse (G q) w)‖ ≤
      C' * ‖TorusChart.coordIm d w‖ := fun w =>
    (norm_coordIm_le_of_real (fun u hu => (hG.edge q hq he _).1 ((hGv u).symm ▸ hu)) w).trans
      (mul_le_mul_of_nonneg_right (hC' () q hq) (norm_nonneg _))
  have hlead : pathInGauge r J G q (Ring.inverse (G q) v) = Ring.inverse (G q) (lead r J q v) :=
    congrArg (fun w => Ring.inverse (G q) (lead r J q w)) (hGv v)
  calc ‖v‖ = ‖G q (Ring.inverse (G q) v)‖ := congrArg norm (hGv v).symm
    _ ≤ |C| * ‖Ring.inverse (G q) v‖ :=
        ((G q).le_opNorm _).trans (mul_le_mul_of_nonneg_right
          ((hC () q hq).trans (le_abs_self C)) (norm_nonneg _))
    _ ≤ |C| * (|c| * (C' * ‖TorusChart.coordIm d v‖ +
          C' * ‖TorusChart.coordIm d (lead r J q v)‖)) :=
        mul_le_mul_of_nonneg_left ((hc q hq he _).trans
          ((mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)).trans
            (mul_le_mul_of_nonneg_left (add_le_add (him v) (hlead ▸ him _)) (abs_nonneg c))))
          (abs_nonneg C)
    _ = _ := by ring

/-- The operator of a representative for a tamed path is realised. -/
theorem realises {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hG : IsStripGauge r x y Bm Bp θm θp G)
    (hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X))
    (hJ : IsTamedPath Tα Tβ J) (hr : r.IsOver φ) (hx : IsEndBasis Tα Tβ x Bm θm)
    (hy : IsEndBasis Tα Tβ y Bp θp) :
    (stripRealisation (d := d) hp hp').Realises (r.operator J)
      (TR.linOperator (lead r J) r.potential) := by
  obtain ⟨hA, hB⟩ := hasUniformDerivBounds_coefficients hr hJ.1
  obtain ⟨c, hc⟩ := hG.exists_edge_bound hI hJ hr hx hy
  rw [operator_eq_fieldOperator]
  exact realises_fieldOperator hp hp' hA hB (fun q hq v => lead_lead hr hJ.1 hq v) hc
    (hG.isFredholm_index hp hp' hI hJ hr hx hy).1

end IsStripGauge

end SeidelSmith.StripIndex
