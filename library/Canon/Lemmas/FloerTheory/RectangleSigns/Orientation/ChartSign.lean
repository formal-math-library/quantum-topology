/-
The sign of a gauge read in another chart family.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Gauge.ChartChange
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.ChartConjugation
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.TermEquality
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Correspondence

/-!
# The sign of a changed gauge

A gauge read in another chart family has the same frames, so it gives the same scaled structures
and, at a zero, the same operator at the parameter one.  So it gives at a border carried along by
the change the sign that the gauge gives at the border.

## Main results

* `FloerTheory.RectangleSigns.gaugeBorder_push`: one border in the frames.
* `FloerTheory.RectangleSigns.gaugedStructure_change`: one family of structures.
* `FloerTheory.RectangleSigns.IsRectangleGauge.exists_gaugedSign_change`: **one sign**.
-/

open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open FloerAnalysis.Orientation FloerAnalysis.GLUB
open FloerAnalysis.IndexBridge (isUnit_of_isInvertible)
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

section Frame

variable {d : ℕ} {H : ℝ} {hH : 1 / 5 ≤ H} {G G' N : ℝ × ℝ → RealLinearMaps d}

/-- The values of a section in a frame. -/
theorem rep_gaugeSections (hG : IsInvertibleGauge H G) (η : RectangleW d hH) :
    EqOn (Punctured.rep (gaugeSections hH hG η)) (fun x => G x (Punctured.rep η x))
      (interior strip) := by
  refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_interior
    ((Punctured.continuousOn_rep _).mono Punctured.interior_strip_subset)
    ((hG.gauge.contDiffOn.continuousOn.clm_apply (Punctured.continuousOn_rep η)).mono
      Punctured.interior_strip_subset)
  refine ae_restrict_of_ae_restrict_of_subset interior_subset
    ((Punctured.absolutelyContinuous_puncturedMeasure (C := ({0, H} : Finset ℝ))).ae_le ?_)
  filter_upwards [Punctured.rep_ae_eq (gaugeSections hH hG η), Punctured.rep_ae_eq η,
    coeFn_gaugeSections hH hG η] with y h₁ h₂ h₃
  rw [← h₁, ← h₂]
  exact (congrArg Prod.fst h₃).trans (by simp [Punctured.gaugeField, CR.gaugeJet_apply])

/-- **A border carried by a change is in the changed frame what it was in the frame.** -/
theorem gaugeBorder_push (hG : IsInvertibleGauge H G) (hG' : IsInvertibleGauge H G')
    (he : EqOn G' (fun x => N x * G x) (interior strip))
    (P : RectangleW d hH ≃L[ℝ] RectangleW d hH) (Q : RectangleE d H ≃L[ℝ] RectangleE d H)
    (hP : ∀ η, ∀ x ∈ interior strip, Punctured.rep (P η) x = N x (Punctured.rep η x))
    (hQ : ∀ f, ⇑(Q f) =ᵐ[puncturedMeasure ({0, H} : Finset ℝ)] fun x => N x (f x))
    (b : RectangleBorder d hH) :
    gaugeBorder hH hG' ((operatorEquiv P Q).push b) = gaugeBorder hH hG b := by
  refine push_push _ _ _ (fun w => ?_) (fun u => ?_) b
  · show (gaugeFields hH hG').symm (Q w) = (gaugeFields hH hG).symm w
    rw [ContinuousLinearEquiv.symm_apply_eq]
    refine Lp.ext ?_
    filter_upwards [hQ w, coeFn_gaugeFields hH hG' ((gaugeFields hH hG).symm w),
      coeFn_gaugeFields hH hG ((gaugeFields hH hG).symm w),
      Punctured.ae_mem_interior ({0, H} : Finset ℝ)] with x h₁ h₂ h₃ hx
    rw [ContinuousLinearEquiv.apply_symm_apply] at h₃
    rw [h₁, h₂, he hx, h₃]
    rfl
  · show P.symm (gaugeSections hH hG' u) = gaugeSections hH hG u
    rw [ContinuousLinearEquiv.symm_apply_eq]
    refine eq_of_rep_eqOn_interior fun x hx => ?_
    rw [hP _ x hx, rep_gaugeSections hG' u hx, rep_gaugeSections hG u hx]
    simp only [he hx]
    rfl

/-- **An operator carried by a change is in the changed frame what it was in the frame.** -/
theorem gaugeOperator_change (hG : IsInvertibleGauge H G) (hG' : IsInvertibleGauge H G')
    (he : EqOn G' (fun x => N x * G x) (interior strip))
    (P : RectangleW d hH ≃L[ℝ] RectangleW d hH) (Q : RectangleE d H ≃L[ℝ] RectangleE d H)
    (hP : ∀ η, ∀ x ∈ interior strip, Punctured.rep (P η) x = N x (Punctured.rep η x))
    (hQ : ∀ f, ⇑(Q f) =ᵐ[puncturedMeasure ({0, H} : Finset ℝ)] fun x => N x (f x))
    {D D' : RectangleW d hH →L[ℝ] RectangleE d H} (hD : ∀ η, Q (D η) = D' (P η)) :
    gaugeOperator hH hG' D' = gaugeOperator hH hG D := by
  refine ContinuousLinearMap.ext fun η => ?_
  show (gaugeFields hH hG').symm (D' (gaugeSections hH hG' η)) =
    (gaugeFields hH hG).symm (D (gaugeSections hH hG η))
  have e : gaugeSections hH hG' η = P (gaugeSections hH hG η) :=
    eq_of_rep_eqOn_interior fun x hx => by
      rw [hP _ x hx, rep_gaugeSections hG' η hx, rep_gaugeSections hG η hx]
      simp only [he hx]
      rfl
  rw [e, ← hD, ContinuousLinearEquiv.symm_apply_eq]
  refine Lp.ext ?_
  set f := D (gaugeSections hH hG η)
  filter_upwards [hQ f, coeFn_gaugeFields hH hG' ((gaugeFields hH hG).symm f),
    coeFn_gaugeFields hH hG ((gaugeFields hH hG).symm f),
    Punctured.ae_mem_interior ({0, H} : Finset ℝ)] with x h₁ h₂ h₃ hx
  rw [ContinuousLinearEquiv.apply_symm_apply] at h₃
  rw [h₁, h₂, he hx, h₃]
  rfl

end Frame

/-- Over one point of the strip the field of the change between two points is that of the change
of chart. -/
theorem turnField_eq_fibreField {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → X}
    {Ψ Ψ' : (ℝ × ℝ) × X → Fin d → ℂ} {V V' : Set ((ℝ × ℝ) × (Fin d → ℂ))}
    {W W' : Set ((ℝ × ℝ) × X)} (hf : GLUA.IsChartFamily Φ Ψ V W)
    (hf' : GLUA.IsChartFamily Φ' Ψ' V' W') {p : ℝ × ℝ} {u : Fin d → ℂ}
    (hm : ((p, p), u) ∈ turnDomain Φ V W') :
    turnField Φ Ψ' ((p, p), u) = Punctured.fibreField (GLUA.transition Φ Ψ') (p, u) :=
  (hasFDerivAt_pairChange hf hf' hm).unique
    (((GLUA.contDiffOn_transition hf hf').contDiffAt
      ((GLUA.isOpen_transitionDomain hf hf').mem_nhds ⟨hm.1, hm.2⟩)).differentiableAt
        (by simp) |>.hasFDerivAt.comp u (hasFDerivAt_prodMk_right p u))

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {H : ℝ}

/-- **The scaled structures in the changed frame are those in the frame.** -/
theorem gaugedStructure_change (J : RectangleFields S d)
    {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d} {f f' : ℝ × ℝ → Fin d → ℂ}
    {G G' : ℝ × ℝ → RealLinearMaps d}
    (hi : ∀ p ∈ rectangleStrip H, IsUnit (fibreDeriv Φ (p, f p)) ∧
      IsUnit (fibreDeriv Φ' (p, f' p)) ∧ IsUnit (G p))
    (he : ∀ p ∈ rectangleStrip H, Φ' (p, f' p) = Φ (p, f p) ∧
      fibreDeriv Φ' (p, f' p) * G' p = fibreDeriv Φ (p, f p) * G p) :
    gaugedStructure J H Φ' f' G' = gaugedStructure J H Φ f G := by
  funext q
  simp only [gaugedStructure, stripStructure]
  split_ifs with hq
  swap
  · rfl
  obtain ⟨hF, hF', hG⟩ := hi q.2 hq
  obtain ⟨hpt, hfr⟩ := he q.2 hq
  have hG' : G' q.2 = Ring.inverse (fibreDeriv Φ' (q.2, f' q.2)) *
      (fibreDeriv Φ (q.2, f q.2) * G q.2) := by
    rw [← hfr, Ring.inverse_mul_cancel_left _ _ hF']
  obtain ⟨L, hL, hL'⟩ : ∃ L : RealLinearMaps d,
      chartA Φ (Scaling.scaledPath (fun _ _ => q.1) fun _ => J (H, trianglePoint q.2))
          (q.2, f q.2) =
        Ring.inverse (fibreDeriv Φ (q.2, f q.2)) * (L * fibreDeriv Φ (q.2, f q.2)) ∧
      chartA Φ' (Scaling.scaledPath (fun _ _ => q.1) fun _ => J (H, trianglePoint q.2))
          (q.2, f' q.2) =
        Ring.inverse (fibreDeriv Φ' (q.2, f' q.2)) * (L * fibreDeriv Φ' (q.2, f' q.2)) := by
    refine ⟨flatPath (Scaling.scaledPath (fun _ _ => q.1) fun _ => J (H, trianglePoint q.2))
      q.2.1 (Φ (q.2, f q.2)), ?_, ?_⟩
    · rw [ContinuousLinearMap.ringInverse_eq_inverse]
      rfl
    · rw [ContinuousLinearMap.ringInverse_eq_inverse, ← hpt]
      rfl
  simp only [scaledFrame, hL, hL', hG']
  rw [inverse_mul_change hF'.ringInverse (hF.mul hG), inverse_mul_change hF hG,
    Ring.inverse_inverse hF']
  simp only [mul_assoc, Ring.mul_inverse_cancel_left _ _ hF']

section Multi

open FloerAnalysis.MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  {P₀ : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P₀ m))
  {σ : Fin 4 → ℝ → ℝ} {J : RectangleFields D.Surface D.d}
  (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P₀ σ J)
  {x y z v : SymmetricProductSpace D.Surface D.d}
  {Φ Φ' : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ Ψ' : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V V' : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
  {W W' : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ ρ' R R' S₁ S₂ : ℝ}
  {F : FramedQuadruple (d := D.d) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))} (hF : F.ExtendsLocally)
  (hc : IsRectangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) H x y z v Φ Ψ V W ρ R)
  (hc' : IsRectangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) H x y z v Φ' Ψ' V' W' ρ' R')
  {hH : 1 / 5 ≤ H} {U : Set (EuclideanSpace ℝ (Fin 0) × ℝ)}
  (hab : Punctured.IsPuncturedCoeff ({0, H} : Finset ℝ) U ρ S₁
    (rectangleLead H Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
    (rectangleZero H Φ fun _ : EuclideanSpace ℝ (Fin 0) => J))
  (hab' : Punctured.IsPuncturedCoeff ({0, H} : Finset ℝ) U ρ' S₂
    (rectangleLead H Φ' fun _ : EuclideanSpace ℝ (Fin 0) => J)
    (rectangleZero H Φ' fun _ : EuclideanSpace ℝ (Fin 0) => J))
  (hU : (0, 0) ∈ U) {ξ ξ' : RectangleW D.d hH} (hξ : IsDecayingSection hH ρ ξ)
  (hξ' : IsDecayingSection hH ρ' ξ')
  (he : ∀ p ∈ rectangleStrip H, Φ (p, Punctured.rep ξ p) = Φ' (p, Punctured.rep ξ' p))

include hP hJ hF hc hc' hab hab' hU hξ hξ' he in
/-- **One sign.**  A gauge read in the second chart family gives at a border carried along by the
conjugation the sign that it gives at the border. -/
theorem IsRectangleGauge.exists_gaugedSign_change
    (P : RectangleW D.d hH ≃L[ℝ] RectangleW D.d hH) (Q : RectangleE D.d H ≃L[ℝ] RectangleE D.d H)
    (hPQ : ∀ η, Q (sliceLinearization J hH Φ 0 ξ η) = sliceLinearization J hH Φ' 0 ξ' (P η))
    (hPr : ∀ η, ∀ p ∈ interior strip, Punctured.rep (P η) p =
      Punctured.fibreField (GLUA.transition Φ Ψ') (p, Punctured.rep ξ p) (Punctured.rep η p))
    (hQ : ∀ f, ⇑(Q f) =ᵐ[puncturedMeasure ({0, H} : Finset ℝ)] fun p =>
      Punctured.fibreField (GLUA.transition Φ Ψ') (p, Punctured.rep ξ p) (f p))
    {k : ℤ} {G : ℝ × ℝ → RealLinearMaps D.d}
    (hG : IsRectangleGauge F H Φ x y z v k (Punctured.rep ξ) G) (hi : IsInvertibleGauge H G)
    {s : (ℝ × ℝ → RealLinearMaps D.d) → RectangleBorder D.d hH → ℤ}
    (hs : IsRectangleModelSign hH (F.angles x y z v k) s)
    (hφ : IsGenericEnds (F.angles x y z v k)) :
    ∃ (G' : ℝ × ℝ → RealLinearMaps D.d) (hi' : IsInvertibleGauge H G'),
      IsRectangleGauge F H Φ' x y z v k (Punctured.rep ξ') G' ∧
      ∀ b, IsRectangleFraming b (sliceLinearization J hH Φ 0 ξ) →
        gaugedSign J hH s Φ' (Punctured.rep ξ') hi' ((operatorEquiv P Q).push b) =
          gaugedSign J hH s Φ (Punctured.rep ξ) hi b := by
  obtain ⟨r, hr, hle⟩ := hξ.norm_le
  obtain ⟨K, κ, hκ, hd⟩ := hξ.decay
  obtain ⟨r', hr', hle'⟩ := hξ'.norm_le
  obtain ⟨K', κ', hκ', hd'⟩ := hξ'.decay
  have hball : ∀ p, Punctured.rep ξ p ∈ ball (0 : Fin D.d → ℂ) ρ := fun p =>
    mem_ball_zero_iff.2 ((hle p).trans_lt hr)
  have hball' : ∀ p, Punctured.rep ξ' p ∈ ball (0 : Fin D.d → ℂ) ρ' := fun p =>
    mem_ball_zero_iff.2 ((hle' p).trans_lt hr')
  have hG' := hG.change_chart hc hc' (fun p _ => hball p) (fun p _ => hball' p) hξ.smooth hκ hd
    fun p hp => (he p hp).symm
  set G' := fun p => turnField Φ Ψ' ((p, p), Punctured.rep ξ p) * G p with hG'def
  obtain ⟨hK, -, -⟩ := hG.isFramedStrip Δ hP hJ hc hF hr hle hξ.smooth
    (fun p _ he m => Punctured.rep_mem_edge ξ he m) hκ hd hH
  obtain ⟨hK', hG₁, hG₂⟩ := hG'.isFramedStrip Δ hP hJ hc' hF hr' hle' hξ'.smooth
    (fun p _ he m => Punctured.rep_mem_edge ξ' he m) hκ' hd' hH
  have hi' : IsInvertibleGauge H G' :=
    ⟨hG₁, hG₂, fun p hp => (hG'.frame p (openStrip_subset_rectangleStrip H hp)).1⟩
  refine ⟨G', hi', hG', fun b hb => ?_⟩
  have hKK : gaugedStructure J H Φ' (Punctured.rep ξ') G' =
      gaugedStructure J H Φ (Punctured.rep ξ) G := by
    refine gaugedStructure_change J (fun p hp => ?_) fun p hp => ?_
    · exact ⟨isUnit_of_isInvertible (hc.isInvertible _ (hc.subset_source ⟨hp, hball p⟩)),
        (fibreDeriv_mul_turnField hc hc' hp hp (hball p) (hball' p) (he p hp).symm).2.1,
        (hG.frame p hp).1⟩
    · refine ⟨(he p hp).symm, ?_⟩
      show _ * (_ * G p) = _
      rw [← mul_assoc, (fibreDeriv_mul_turnField hc hc' hp hp (hball p) (hball' p) (he p hp).symm).2.2]
  have hone : ∀ {Φ₀ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
      {f : ℝ × ℝ → Fin D.d → ℂ} {G₀ : ℝ × ℝ → RealLinearMaps D.d},
      IsUnscaled J H Φ₀ f G₀ := fun p hp =>
    stripStructure_one Δ hJ (by linarith) (openStrip_subset_rectangleStrip _ hp)
  have hD := gaugeOperator_sliceLinearization hab hU ⟨r, hr, hle⟩ hξ.contDiffOn_open hi hK hone
  have hD' := gaugeOperator_sliceLinearization hab' hU ⟨r', hr', hle'⟩ hξ'.contDiffOn_open hi'
    hK' hone
  have hN : EqOn G' (fun p => Punctured.fibreField (GLUA.transition Φ Ψ') (p, Punctured.rep ξ p) *
      G p) (interior strip) := fun p hp => by
    have hp' : p ∈ rectangleStrip H :=
      openStrip_subset_rectangleStrip H (Punctured.interior_strip_eq_openStrip ▸ hp)
    rw [hG'def]
    exact congrArg (· * G p) (turnField_eq_fibreField hc.isChartFamily hc'.isChartFamily
      (fibreDeriv_mul_turnField hc hc' hp' hp' (hball p) (hball' p) (he p hp').symm).1)
  have hb' := (operatorEquiv P Q).isFraming_push_iff
    (D' := sliceLinearization J hH Φ' 0 ξ') (fun u => (hPQ u).symm) b |>.2 hb
  have hf := hD' ▸ (isRectangleFraming_gaugeBorder hH hi').2 hb'
  rw [gaugeBorder_push hi hi' hN P Q hPr hQ b] at hf
  rw [gaugedSign, gaugedSign, gaugeBorder_push hi hi' hN P Q hPr hQ b]
  replace hK' : Punctured.IsFramedStrip ({0, H} : Finset ℝ)
      (gaugedStructure J H Φ' (Punctured.rep ξ') G') (gaugedTerm J H Φ' (Punctured.rep ξ') G')
      (F.angles x y z v k 3) (F.angles x y z v k 0) (cornerEnds H (F.angles x y z v k)) := hK'
  rw [hKK] at hK' hD' hf ⊢
  have hmap : rectangleFramedMap hH (gaugedStructure J H Φ (Punctured.rep ξ) G)
      (gaugedTerm J H Φ (Punctured.rep ξ) G) 1 =
      rectangleFramedMap hH (gaugedStructure J H Φ (Punctured.rep ξ) G)
        (gaugedTerm J H Φ' (Punctured.rep ξ') G') 1 := by
    rw [← hD, ← hD', gaugeOperator_change hi hi' hN P Q hPr hQ hPQ]
  exact rectangleFramedSign_eq_of_map_eq hK hK' hφ hs hmap (hmap ▸ hf)

end Multi

end FloerTheory.RectangleSigns

end
