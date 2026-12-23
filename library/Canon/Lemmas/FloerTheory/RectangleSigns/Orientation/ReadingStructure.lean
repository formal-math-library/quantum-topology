/-
The structures and operators of one gauged reading at the height of its chart family.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.GaugeMove
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.GaugedScaling
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.Readings

/-!
# A gauged reading read at the height of the chart family

The translation carries the gauge of a gauged reading to one at the height of the chart family.
There the gauged structures are scalings of the coefficient at the reading in the frame, bounded
and near `i` for small parameters, and the operator at the parameter one, moved, is the
linearisation at the reading in that frame.

## Main results

* `FloerTheory.RectangleSigns.chartA_moveChart`: the structure at a translated point.
* `FloerTheory.RectangleSigns.IsGaugedReading.scaled`: the scalings and their bounds.
* `FloerTheory.RectangleSigns.IsGaugedReading.moved_operator`: the operator moved.
* `FloerTheory.RectangleSigns.IsGaugedReading.isFredholm_slice`: the linearisation is Fredholm.
-/

open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open FloerAnalysis.Orientation
open ContinuousLinearMap (IsFredholm)
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

/-- The structure of a moved chart family at a translated point is the coefficient of the
translation at the point. -/
theorem chartA_moveChart {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d : ℕ} {J : RectangleFields S d} {h δ : ℝ}
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
    (hh : 1 / 5 ≤ h) (hδ : |δ| < bandRadius h) {x : ℝ × ℝ} {w : Fin d → ℂ}
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (x, w)) :
    GLUB.chartA (moveChart (bandBack h δ) Φ)
        (fun _ => J (h + δ, trianglePoint (bandPoint h δ x))) (bandPoint h δ x, w) =
      rectangleLead h Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J) x
        (((0, δ) : EuclideanSpace ℝ (Fin 0) × ℝ), w) := by
  have hg := isHeightMove_bandBack hh hδ
  have hx : movePoint (bandBack h δ) (bandPoint h δ x) = x := bandBack_bandPoint hh hδ x
  have hm : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ
      (movePoint (bandBack h δ) (bandPoint h δ x), w) := by rwa [hx]
  have hval : moveChart (bandBack h δ) Φ (bandPoint h δ x, w) = Φ (x, w) := by
    rw [moveChart, hx]
  have hfib : GLUB.fibreDeriv (moveChart (bandBack h δ) Φ) (bandPoint h δ x, w) =
      GLUB.fibreDeriv Φ (x, w) := by
    rw [hg.fibreDeriv_moveChart (q := (bandPoint h δ x, w)) hm, hx]
  simp only [rectangleLead, GLUB.chartA, rectanglePoint, hfib]
  rw [hval]
  rfl

/-- The speeds of translations that vary continuously are continuous, uniformly in the point. -/
theorem isFieldContinuous_bandSpeed {h : ℝ} (hh : 0 < h) {δ : ℝ → ℝ} (hδ : Continuous δ)
    (s : Set ℝ) : IsFieldContinuous
      (fun τ (p : ℝ × ℝ) => deriv (fun t => t + δ τ * rectangleBandWeight h t) p.2) s := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_deriv_bandWeight (h := h) hh
  intro τ₀ _ ε hε
  filter_upwards [nhdsWithin_le_nhds ((Metric.tendsto_nhds.1 (hδ.tendsto τ₀)) (ε / (C + 1))
    (by positivity))] with τ hτ p _
  rw [Real.dist_eq] at hτ
  simp only [deriv_band, bandSpeed, Real.norm_eq_abs]
  rw [show 1 + δ τ * deriv (rectangleBandWeight h) p.2 -
    (1 + δ τ₀ * deriv (rectangleBandWeight h) p.2) =
      (δ τ - δ τ₀) * deriv (rectangleBandWeight h) p.2 by ring, abs_mul]
  calc |δ τ - δ τ₀| * |deriv (rectangleBandWeight h) p.2| ≤ ε / (C + 1) * C :=
        mul_le_mul hτ.le (hC _) (abs_nonneg _) (by positivity)
    _ ≤ ε := by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith

/-- A fixed border that frames a continuous path of operators is transported with the sign
one. -/
theorem isBanachTransport_const_border {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : ℝ → W →L[ℝ] E} (hD : ∀ τ ∈ Icc (0 : ℝ) 1, IsFredholm (D τ))
    (hc : ContinuousOn D (Icc 0 1)) {b : Border W E}
    (hb : ∀ τ ∈ Icc (0 : ℝ) 1, b.IsFraming (D τ) ⊤ ⊤ (boundedForms W)) :
    IsBanachTransport D b b 1 := by
  choose ℓ hℓ using (hb 0 (left_mem_Icc.2 zero_le_one)).2.1
  exact (banachRealisation W E).transportSign_of_varying (Lt := D)
    (ψ := fun _ => b.ψ) (Q := fun _ => b.Q) (M := fun _ => b.M) (eψ := fun _ => b.ψ)
    (ℓ := fun _ => ℓ) (fun _ _ => banachRealisation_realises _) hD hc hb
    (fun _ _ _ _ => rfl) continuousOn_const (fun _ _ i u => (congrFun (hℓ i) _).symm)
    continuousOn_const continuousOn_const

section Multi

open FloerAnalysis.MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
  {σ : Fin 4 → ℝ → ℝ} {J : RectangleFields D.Surface D.d}
  (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P σ J)
  {x y z v : SymmetricProductSpace D.Surface D.d}
  {M : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))}
  (hS : IsRectangleSpace (D.curve i) (D.curve j) (D.curve l) (D.curve o) J x y z v M)
  {h : ℝ} {hh : 1 / 5 ≤ h} {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R δ : ℝ}
  {ξ : RectangleW D.d hh}
  {F : FramedQuadruple (d := D.d) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))} (hF : F.ExtendsLocally)
  (hc : IsRectangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) h x y z v Φ Ψ V W ρ R)
  (hξ : IsDecayingSection hh ρ ξ) {k : ℤ} {G : ℝ × ℝ → RealLinearMaps D.d}
  (hG : IsGaugedReading F x y z v hh Φ δ ξ k G)

/-- The coefficient at a reading in the frame of a gauge, at the height of the chart family. -/
def framedLead (J : RectangleFields D.Surface D.d) (h δ : ℝ)
    (Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d)
    (f : ℝ × ℝ → Fin D.d → ℂ) (G : ℝ × ℝ → RealLinearMaps D.d) (p : ℝ × ℝ) :
    RealLinearMaps D.d :=
  Ring.inverse (G (bandPoint h δ p)) *
    rectangleLead h Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J) p
      (((0, δ) : EuclideanSpace ℝ (Fin 0) × ℝ), f p) * G (bandPoint h δ p)

include Δ hP hJ hS hF hc hξ hG in
/-- **The gauged structures moved to the height of the chart family** are scalings of the
coefficient in the frame, bounded and near `i` for one small parameter. -/
theorem IsGaugedReading.scaled :
    (∀ p ∈ interior strip,
      framedLead J h δ Φ (Punctured.rep ξ) G p * framedLead J h δ Φ (Punctured.rep ξ) G p = -1 ∧
      IsUnit (framedLead J h δ Φ (Punctured.rep ξ) G p + Scaling.mulI (Fin D.d → ℂ)) ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        IsUnit (1 + s • Scaling.deviation (framedLead J h δ Φ (Punctured.rep ξ) G p)) ∧
          gaugedStructure J (h + δ) (moveChart (bandBack h δ) Φ)
              (Punctured.rep ξ ∘ movePoint (bandBack h δ)) G (s, bandPoint h δ p) =
            Scaling.scaleToI s (framedLead J h δ Φ (Punctured.rep ξ) G p)) ∧
    ∃ B σ₀ : ℝ, 0 < σ₀ ∧ σ₀ ≤ 1 ∧ ∀ p ∈ interior strip,
      (∀ s ∈ Icc (0 : ℝ) 1,
        ‖Scaling.scaleToI s (framedLead J h δ Φ (Punctured.rep ξ) G p)‖ ≤ B) ∧
        ‖Scaling.scaleToI σ₀ (framedLead J h δ Φ (Punctured.rep ξ) G p) -
          Scaling.mulI (Fin D.d → ℂ)‖ ≤ 1 := by
  obtain ⟨hK, hone, -⟩ := hG.framed Δ hP hJ hS hc hξ hF
  obtain ⟨r, hr, hle⟩ := hξ.norm_le
  have hδ := hG.abs_lt
  have key : ∀ p ∈ interior strip,
      framedLead J h δ Φ (Punctured.rep ξ) G p * framedLead J h δ Φ (Punctured.rep ξ) G p = -1 ∧
      IsUnit (framedLead J h δ Φ (Punctured.rep ξ) G p + Scaling.mulI (Fin D.d → ℂ)) ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        IsUnit (1 + s • Scaling.deviation (framedLead J h δ Φ (Punctured.rep ξ) G p)) ∧
          gaugedStructure J (h + δ) (moveChart (bandBack h δ) Φ)
              (Punctured.rep ξ ∘ movePoint (bandBack h δ)) G (s, bandPoint h δ p) =
            Scaling.scaleToI s (framedLead J h δ Φ (Punctured.rep ξ) G p) := by
    intro p hp
    have hpo : p ∈ openStrip := Punctured.interior_strip_eq_openStrip ▸ hp
    have hy : bandPoint h δ p ∈ openStrip := ⟨hpo.1, trivial⟩
    have hy' := openStrip_subset_rectangleStrip (h + δ) hy
    have hV : (p, Punctured.rep ξ p) ∈ V := hc.subset_source (mk_mem_prod
      (openStrip_subset_rectangleStrip h hpo) (mem_ball_zero_iff.2 ((hle p).trans_lt hr)))
    have hmd : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin D.d → ℂ)) 𝓘(ℝ, Fin D.d → ℂ) Φ
        (p, Punctured.rep ξ p) :=
      (hc.contMDiffOn.contMDiffAt (hc.isOpen_source.mem_nhds hV)).mdifferentiableAt (by simp)
    have hback := bandBack_bandPoint hh hδ p
    have hfp : (Punctured.rep ξ ∘ movePoint (bandBack h δ)) (bandPoint h δ p) = Punctured.rep ξ p :=
      congrArg _ hback
    have e1 : gaugedStructure J (h + δ) (moveChart (bandBack h δ) Φ)
        (Punctured.rep ξ ∘ movePoint (bandBack h δ)) G (1, bandPoint h δ p) =
          framedLead J h δ Φ (Punctured.rep ξ) G p := by
      rw [hone _ hy, framedLead, hfp, chartA_moveChart hh hδ hmd]
    have hinv : (GLUB.fibreDeriv (moveChart (bandBack h δ) Φ)
        (bandPoint h δ p, (Punctured.rep ξ ∘ movePoint (bandBack h δ)) (bandPoint h δ p))).IsInvertible
        := by
      rw [hfp, (isHeightMove_bandBack hh hδ).fibreDeriv_moveChart
        (q := (bandPoint h δ p, Punctured.rep ξ p)) (by rw [hback]; exact hmd), hback]
      exact hc.isInvertible _ hV
    obtain ⟨a₁, a₂, a₃⟩ := gaugedStructure_scaling Δ hy'
      (hJ.nearlySymmetric _ (trianglePoint_mem_domain (by linarith [hG.le_height]) hy')) hinv
      (hG.gauge.frame _ hy').1 (hG.gauge.frame _ hy').2
    rw [e1] at a₁ a₂ a₃
    exact ⟨a₁, a₂, a₃⟩
  refine ⟨key, ?_⟩
  obtain ⟨B, hB⟩ := exists_bound_family hK (isSpaced_pair hG.le_height)
  obtain ⟨e, he, hclose⟩ := exists_close_family hK (isSpaced_pair hG.le_height) one_pos
  have hs : min 1 (e / 2) ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (by linarith), min_le_left _ _⟩
  refine ⟨B, min 1 (e / 2), lt_min one_pos (by linarith), min_le_left _ _, fun p hp => ?_⟩
  have hmem : bandPoint h δ p ∈ Punctured.puncturedStrip ({0, h + δ} : Finset ℝ) :=
    (isHeightMove_band hh hδ).mapsTo_puncturedStrip (Punctured.interior_strip_subset hp)
  obtain ⟨-, -, hsc⟩ := key p hp
  refine ⟨fun s hs' => (hsc s hs').2 ▸ hB s hs' _ hmem, ?_⟩
  rw [← (hsc _ hs).2, ← Scaling.scaleToI_zero (framedLead J h δ Φ (Punctured.rep ξ) G p),
    ← (hsc 0 (left_mem_Icc.2 zero_le_one)).2]
  refine hclose _ hs 0 (left_mem_Icc.2 zero_le_one) ?_ _ hmem
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
  exact (min_le_right _ _).trans_lt (by linarith)

include Δ hP hJ hS hF hc hξ hG in
/-- **The operator at the parameter one, moved**, is the linearisation at the reading in the
moved frame. -/
theorem IsGaugedReading.moved_operator
    (hI : IsInvertibleGauge h fun p =>
      G (movePoint (fun t => t + δ * rectangleBandWeight h t) p)) :
    moveOperator (isHeightMove_band hh hG.abs_lt) hh hG.le_height
        (rectangleFramedMap hG.le_height
          (gaugedStructure J (h + δ) (moveChart (bandBack h δ) Φ)
            (Punctured.rep ξ ∘ movePoint (bandBack h δ)) G)
          (gaugedTerm J (h + δ) (moveChart (bandBack h δ) Φ)
            (Punctured.rep ξ ∘ movePoint (bandBack h δ)) G) 1) =
      conjOperator (gaugeSections hh hI).symm (gaugeFields hh hI).symm
        (sliceLinearization J hh Φ δ ξ) := by
  obtain ⟨-, -, hD, he⟩ := hG.framed Δ hP hJ hS hc hξ hF
  rw [he, ← moveOperator_gaugeOperator (isHeightMove_band hh hG.abs_lt) hh hG.le_height
    hG.invertible hI, hD]

include Δ hP hJ hS hF hc hξ hG in
/-- **The linearisation at a gauged reading is Fredholm**, for generic ends. -/
theorem IsGaugedReading.isFredholm_slice (hφ : IsGenericEnds (F.angles x y z v k)) :
    IsFredholm (sliceLinearization J hh Φ δ ξ) := by
  obtain ⟨hK, -⟩ := hG.framed Δ hP hJ hS hc hξ hF
  have hI := hG.invertible.comp_move (isHeightMove_band hh hG.abs_lt) hh hG.le_height
  have h1 := isFredholm_moveOperator (isHeightMove_band hh hG.abs_lt) hh hG.le_height
    (isFredholm_index_rectangleFramedMap hK hφ hG.le_height (right_mem_Icc.2 zero_le_one)).1
  rw [hG.moved_operator Δ hP hJ hS hF hc hξ hI] at h1
  have e : sliceLinearization J hh Φ δ ξ =
      conjOperator (gaugeSections hh hI) (gaugeFields hh hI)
        (conjOperator (gaugeSections hh hI).symm (gaugeFields hh hI).symm
          (sliceLinearization J hh Φ δ ξ)) :=
    ContinuousLinearMap.ext fun w => by simp [conjOperator]
  rw [e]
  exact (FloerAnalysis.isFredholm_equiv_comp h1 _ _).1

end Multi

end FloerTheory.RectangleSigns

end
