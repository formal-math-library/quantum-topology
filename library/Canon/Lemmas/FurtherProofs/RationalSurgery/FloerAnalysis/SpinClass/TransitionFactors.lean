/-
Transition factors of lifts transported along segments and of rescaled lifts.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.FrameGauge
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.LiftTransport

/-!
# Transition factors

Lifts of the two ends of a segment of maps without zeros, one carried back and the other forward,
have transition factors at the two ends that differ by an exponential.  Two fields have one class
when the transition factor of lifts of the one over two closed sets, times a function without
zeros of the second set, is that of the other times a function without zeros of the first.

## Main results

* `FloerAnalysis.SpinClass.exists_segment_transport`
* `FloerAnalysis.SpinClass.mk_eq_mk_of_factor`
-/

open scoped Manifold ContDiff Topology Real
open Set Function PoleDegree EulerVect

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass

open _root_.FloerAnalysis.SpinClass

/-- **Transport from both ends.** -/
theorem exists_segment_transport {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X] {A K₁ K₂ : Set X} (hA : IsCompact A)
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hAK₁ : A ⊆ K₁) (hAK₂ : A ⊆ K₂) {a b : X → ℝ × ℂ}
    (ha : Continuous a) (hb : Continuous b)
    (h0 : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ K₁ ∪ K₂, segmentAt τ (a q) (b q) ≠ 0)
    {t r : X → ℂ × ℂ} (ht : ContinuousOn t K₁) (htp : ∀ q ∈ K₁, IsSpinor (b q) (t q) ∧ t q ≠ 0)
    (hr : ContinuousOn r K₂) (hrp : ∀ q ∈ K₂, IsSpinor (a q) (r q) ∧ r q ≠ 0) :
    ∃ (T R : ℝ × X → ℂ × ℂ) (ℓ : X → ℂ), ContinuousOn T (Icc 0 1 ×ˢ K₁) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ K₁,
        IsSpinor (segmentAt τ (a q) (b q)) (T (τ, q)) ∧ T (τ, q) ≠ 0) ∧
      (∀ q ∈ K₁, T (1, q) = t q) ∧ ContinuousOn R (Icc 0 1 ×ˢ K₂) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ K₂,
        IsSpinor (segmentAt τ (a q) (b q)) (R (τ, q)) ∧ R (τ, q) ≠ 0) ∧
      (∀ q ∈ K₂, R (0, q) = r q) ∧ ContinuousOn ℓ A ∧
      ∀ q ∈ A, spinorFactor (t q) (R (1, q)) =
        spinorFactor (T (0, q)) (r q) * Complex.exp (ℓ q) := by
  let : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  have hrev : ∀ (τ : ℝ) (u v : ℝ × ℂ), segmentAt (1 - τ) v u = segmentAt τ u v := fun τ u v => by
    simp [segmentAt, add_comm]
  have hI : ∀ τ ∈ Icc (0 : ℝ) 1, 1 - τ ∈ Icc (0 : ℝ) 1 := fun τ hτ =>
    ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  obtain ⟨T', hT', hT'p, hT'0⟩ := exists_lift_path hK₁ hb.continuousOn ha.continuousOn
    (fun τ hτ q hq => by
      rw [← hrev]
      exact h0 _ (hI τ hτ) q (Or.inl hq)) ht htp
  obtain ⟨R, hR, hRp, hR0⟩ := exists_lift_path hK₂ ha.continuousOn hb.continuousOn
    (fun τ hτ q hq => h0 τ hτ q (Or.inr hq)) hr hrp
  set T : ℝ × X → ℂ × ℂ := fun p => T' (1 - p.1, p.2)
  have hT : ContinuousOn T (Icc 0 1 ×ˢ K₁) :=
    hT'.comp (f := fun p : ℝ × X => (1 - p.1, p.2)) (by fun_prop) fun p hp =>
      ⟨hI _ hp.1, hp.2⟩
  have hTp : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ K₁,
      IsSpinor (segmentAt τ (a q) (b q)) (T (τ, q)) ∧ T (τ, q) ≠ 0 := fun τ hτ q hq => by
    rw [← hrev τ (a q) (b q)]
    exact hT'p _ (hI τ hτ) q hq
  have hT1 : ∀ q ∈ K₁, T (1, q) = t q := fun q hq => by
    simp only [T, sub_self]
    exact hT'0 q hq
  obtain ⟨ℓ, hℓ, hℓe⟩ := ContinuousLog.exists_log_of_homotopy hA
    (fun p : X × ℝ => spinorFactor (T (p.2, p.1)) (R (p.2, p.1)))
    (continuousOn_spinorFactor
      (hT.comp (f := fun p : X × ℝ => (p.2, p.1)) (by fun_prop) fun p hp => ⟨hp.2, hAK₁ hp.1⟩)
      (hR.comp (f := fun p : X × ℝ => (p.2, p.1)) (by fun_prop) fun p hp => ⟨hp.2, hAK₂ hp.1⟩)
      fun p hp => (hTp _ hp.2 _ (hAK₁ hp.1)).2)
    fun p hp => spinorFactor_ne_zero (h0 _ hp.2 _ (Or.inl (hAK₁ hp.1)))
      (hTp _ hp.2 _ (hAK₁ hp.1)).1 (hTp _ hp.2 _ (hAK₁ hp.1)).2
      (hRp _ hp.2 _ (hAK₂ hp.1)).1 (hRp _ hp.2 _ (hAK₂ hp.1)).2
  refine ⟨T, R, ℓ, hT, hTp, hT1, hR, hRp, hR0, hℓ, fun q hq => ?_⟩
  have e := hℓe q hq
  simp only [hT1 q (hAK₁ hq), hR0 q (hAK₂ hq)] at e
  exact e

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- **Transition factors equal up to factors of the sides give one class.** -/
theorem mk_eq_mk_of_factor (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {u u' : ∀ x : M, TangentSpace (𝓡 3) x}
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (hu' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u') {U₁ U₂ : Set M}
    (h₁ : IsClosed U₁) (h₂ : IsClosed U₂) (hU : U₁ ∪ U₂ = univ) {s₁ s₂ s₁' s₂' : M → ℂ × ℂ}
    (hs₁ : ContinuousOn s₁ U₁) (hs₂ : ContinuousOn s₂ U₂) (hs₁' : ContinuousOn s₁' U₁)
    (hs₂' : ContinuousOn s₂' U₂)
    (l₁ : ∀ x ∈ U₁, IsSpinor (frameCoord he x (u x)) (s₁ x) ∧ s₁ x ≠ 0)
    (l₂ : ∀ x ∈ U₂, IsSpinor (frameCoord he x (u x)) (s₂ x) ∧ s₂ x ≠ 0)
    (l₁' : ∀ x ∈ U₁, IsSpinor (frameCoord he x (u' x)) (s₁' x) ∧ s₁' x ≠ 0)
    (l₂' : ∀ x ∈ U₂, IsSpinor (frameCoord he x (u' x)) (s₂' x) ∧ s₂' x ≠ 0) {c₁ c₂ : M → ℂ}
    (hc₁ : ContinuousOn c₁ U₁) (hc₁0 : ∀ x ∈ U₁, c₁ x ≠ 0) (hc₂ : ContinuousOn c₂ U₂)
    (hc₂0 : ∀ x ∈ U₂, c₂ x ≠ 0)
    (hgl : ∀ x ∈ U₁ ∩ U₂,
      c₂ x * spinorFactor (s₁ x) (s₂ x) = c₁ x * spinorFactor (s₁' x) (s₂' x)) :
    Manifold.VectorFieldClass.mk u hu = Manifold.VectorFieldClass.mk u' hu' := by
  have hmul0 : ∀ {c : ℂ} {s : ℂ × ℂ}, c ≠ 0 → s ≠ 0 → ((c * s.1, c * s.2) : ℂ × ℂ) ≠ 0 :=
    fun hc hs h => hs (Prod.ext ((mul_eq_zero.1 (congrArg Prod.fst h)).resolve_left hc)
      ((mul_eq_zero.1 (congrArg Prod.snd h)).resolve_left hc))
  refine mk_eq_mk_of_lifts he hu hu' h₁ h₂ hU
    (s₁ := fun x => (c₁ x * (s₁ x).1, c₁ x * (s₁ x).2))
    (s₂ := fun x => (c₂ x * (s₂ x).1, c₂ x * (s₂ x).2))
    ((hc₁.mul hs₁.fst).prodMk (hc₁.mul hs₁.snd)) ((hc₂.mul hs₂.fst).prodMk (hc₂.mul hs₂.snd))
    hs₁' hs₂' (fun x hx => ⟨(l₁ x hx).1.mul _, hmul0 (hc₁0 x hx) (l₁ x hx).2⟩)
    (fun x hx => ⟨(l₂ x hx).1.mul _, hmul0 (hc₂0 x hx) (l₂ x hx).2⟩) l₁' l₂' fun x hx => ?_
  have hs := eq_spinorFactor (frameCoord_ne_zero he (hu.2.1 x)) (l₁ x hx.1).1 (l₁ x hx.1).2
    (l₂ x hx.2).1
  have hc := hc₁0 x hx.1
  have hgl' := hgl x hx
  set φ := spinorFactor (s₁ x) (s₂ x)
  set φ' := spinorFactor (s₁' x) (s₂' x)
  show spinorFactor (c₁ x * (s₁ x).1, c₁ x * (s₁ x).2) (c₂ x * (s₂ x).1, c₂ x * (s₂ x).2) = φ'
  rw [hs, show ((c₂ x * (φ * (s₁ x).1), c₂ x * (φ * (s₁ x).2)) : ℂ × ℂ) =
      (φ' * (c₁ x * (s₁ x).1), φ' * (c₁ x * (s₁ x).2)) from
    Prod.ext (by linear_combination (s₁ x).1 * hgl') (by linear_combination (s₁ x).2 * hgl')]
  exact spinorFactor_mul (hmul0 hc (l₁ x hx.1).2) _

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass
