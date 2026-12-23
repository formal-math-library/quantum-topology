/-
Trajectories on half-lines of either sign, and with a bounded functional.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Trapezoid
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.HalfLine
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.FunctionalLimit

/-!
# Trajectories with a bounded functional

If the functional is Morse at all zeros of its gradient, a trajectory on a half-line of either sign
whose energy is finite tends to such a zero, exponentially in all Sobolev norms.  The energy is
finite if the functional is bounded at some late times.

## Main results

* `FurtherProofs.MonopoleKnot.IsMorse.exists_tendsToField_mul`: half-lines of either sign.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_tendsToField`: trajectories along which the
  functional is bounded at some late times.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter MonopoleFloer
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {Ω : Set (MonopoleFloer.Field Y)}

section Sign

variable
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  [ConnectedSpace Y] (hM : IsMorse he u q Ω)
include hu hu0 hq hM

/-- **Trajectories with finite energy on half-lines of either sign** converge exponentially to
zeros of the gradient. -/
theorem IsMorse.exists_tendsToField_mul : ∃ δ > 0, ∀ (σ : ℝ) (z : ℝ → MonopoleFloer.Field Y)
    (r E : ℝ), σ * σ = 1 → (∀ a b, a ≤ b → r ≤ σ * a → r ≤ σ * b →
      IsFlowIn he u q Ω (Icc a b) z ∧
        ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 z t) ^ 2 ≤ E) →
    ∃ x, IsStationary he u q x ∧ TendsToField e atTop (fun s => z (σ * s)) x ∧
      ∀ k, ∃ C : ℝ, ∀ s ≥ r, pathNormNat e k (fun t => z (σ * (s + t)) - x) ≤
        C * Real.exp (-δ * s) := by
  obtain ⟨δ₁, hδ₁, h1⟩ := hM.exists_tendsToField_atTop hu hu0 hq
  obtain ⟨δ₂, hδ₂, h2⟩ := hM.exists_tendsToField_atBot hu hu0 hq
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun σ z r E hσ h => ?_⟩
  -- the rates of both signs are bounded by the smaller one
  have hexp {δ K : ℝ} (hδ : min δ₁ δ₂ ≤ δ) : ∃ C : ℝ, ∀ s ≥ r, ∀ N ≤ K * Real.exp (-δ * s),
      N ≤ C * Real.exp (-min δ₁ δ₂ * s) := by
    refine ⟨|K| * Real.exp ((min δ₁ δ₂ - δ) * r), fun s hs N hN => hN.trans ?_⟩
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul (le_abs_self K) (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le
      (abs_nonneg K)
  rcases mul_self_eq_one_iff.1 hσ with rfl | rfl
  · simp only [one_mul] at h ⊢
    obtain ⟨x, hx, hzx, hk⟩ := h1 z r E fun b hb => h r b hb le_rfl hb
    refine ⟨x, hx, hzx, fun k => ?_⟩
    obtain ⟨K, hK⟩ := hk k
    exact (hexp (min_le_left δ₁ δ₂)).imp fun C hC s hs => hC s hs _ (hK s hs)
  · simp only [neg_one_mul] at h ⊢
    obtain ⟨x, hx, hzx, hk⟩ := h2 z (-r) E fun a ha => h a (-r) ha (by linarith) (by linarith)
    have hz : IsSmoothFamily z :=
      (h (-r) (-r) le_rfl (by linarith) (by linarith)).1.1.1
    refine ⟨x, hx, (tendsToField_iff he (fun t => isSmoothField_slice hz _) hx.smooth).2 fun k =>
      ((tendsToField_iff he (isSmoothField_slice hz) hx.smooth).1 hzx k).comp
        tendsto_neg_atTop_atBot, fun k => ?_⟩
    obtain ⟨K, hK⟩ := hk k
    refine (hexp (K := K * Real.exp (-δ₂)) (min_le_right δ₁ δ₂)).imp fun C hC s hs => hC s hs _ ?_
    have h3 : IsSmoothFamily fun t => z (-(s + 1) + t) :=
      isSmoothFamily_comp hz (contDiff_const.add contDiff_id)
    have h4 := pathNormNat_reverse he k (z := fun t => z (-(s + 1) + t) - x)
      ⟨h3.1.sub (isSmoothFamily_const hx.smooth).1, h3.2.sub (isSmoothFamily_const hx.smooth).2⟩
    have h5 (t : ℝ) : -(s + 1) + (1 - t) = -(s + t) := by ring
    simp only [h5] at h4
    rw [h4]
    refine (hK _ (by linarith)).trans_eq ?_
    rw [mul_assoc, ← Real.exp_add]
    ring_nf

end Sign

/-- **Trajectories on half-lines along which the functional is bounded** at some late times converge
exponentially to zeros of the gradient. -/
theorem SliceDatum.exists_tendsToField {D : SliceDatum}
    (hM : IsMorse D.isLocalFrameOn D.field D.perturbation univ) :
    ∃ δ > 0, ∀ (σ r C : ℝ) (z : ℝ → MonopoleFloer.Field D.Slice), σ * σ = 1 →
      IsFlowOn D.isLocalFrameOn D.field (fun _ => D.perturbation) {t | r ≤ σ * t}
        (fun t => z (σ * t)) → (∃ᶠ s in atTop, |D.functional (z s)| ≤ C) →
      ∃ x, IsStationary D.isLocalFrameOn D.field D.perturbation x ∧
        TendsToField D.frame atTop z x ∧ ∀ k, ∃ C : ℝ, ∀ s ≥ r,
          pathNormNat D.frame k (fun t => z (s + t) - x) ≤ C * Real.exp (-δ * s) := by
  obtain ⟨δ, hδ, h⟩ := hM.exists_tendsToField_mul D.contMDiff_field D.field_ne_zero D.isTame
  refine ⟨δ, hδ, fun σ r C z hσ hz hC => ?_⟩
  have h1 (s : ℝ) : σ * (σ * s) = s := by rw [← mul_assoc, hσ, one_mul]
  have h2 := h σ (fun t => z (σ * t)) r (4 * (|D.functional (z r)| + C)) hσ fun a b hab ha hb => by
    have h3 {a b : ℝ} (ha : r ≤ σ * a) (hb : r ≤ σ * b) : Icc a b ⊆ {t | r ≤ σ * t} := by
      intro t ht
      rcases mul_self_eq_one_iff.1 hσ with rfl | rfl
      · exact ha.trans (by linarith [ht.1])
      · exact hb.trans (by linarith [ht.2])
    have h4 {a b : ℝ} (hab : a ≤ b) (ha : r ≤ σ * a) (hb : r ≤ σ * b) :
        D.functional (z (σ * b)) ≤ D.functional (z (σ * a)) :=
      functional_le_of_isFlowOn (z := fun t => z (σ * t)) hab (hz.mono (h3 ha hb))
    refine ⟨(hz.mono (h3 ha hb)).isFlowIn,
      (integral_fieldNorm_sq_le hab (hz.mono (h3 ha hb))).trans ?_⟩
    -- a late time where the functional is bounded
    obtain ⟨s, hs, has, hbs⟩ := (hC.and_eventually ((eventually_ge_atTop (σ * a)).and
      (eventually_ge_atTop (σ * b)))).exists
    have hs0 := abs_le.1 hs
    have hr0 := abs_le.1 (le_refl |D.functional (z r)|)
    rcases mul_self_eq_one_iff.1 hσ with rfl | rfl
    · have h5 := h4 (a := r) (b := a) (by linarith) (by linarith) ha
      have h6 := h4 (a := b) (b := s) (by linarith) hb (by linarith)
      simp only [one_mul] at h5 h6 ⊢
      linarith
    · have h5 := h4 (a := b) (b := -r) (by linarith) hb (by linarith)
      have h6 := h4 (a := -s) (b := a) (by linarith) (by linarith) ha
      simp only [neg_one_mul, neg_neg] at h5 h6 ⊢
      linarith
  simpa only [h1] using h2

end FurtherProofs.MonopoleKnot
