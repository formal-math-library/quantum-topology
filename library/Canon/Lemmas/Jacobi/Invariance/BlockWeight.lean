/-
The weight of the cyclic order on components.
-/
import Canon.Lemmas.Jacobi.Invariance.BlockFaceIntegral
import Canon.Lemmas.Jacobi.Invariance.LegSector

/-!
# The weight of the cyclic order on components

A parameter comes before others in the cyclic order exactly when it lies in their last gap.  On a
face at a component with all the legs the weight of the cyclic order is the indicator of the
union of the sectors, so the weighted integral is the sum of the integrals over the sectors.

## Main results

* `Jacobi.Invariance.isCyclicOrder_cons_iff`
* `Jacobi.Invariance.Face.setIntegral_weight_allLegs`
* `Jacobi.Invariance.integrableOn_increasingScreens`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory
open scoped ContDiff Topology Classical

noncomputable section

namespace Jacobi.Invariance

open Convergence (Config)

variable {t s m : ℕ}

/-- A parameter before the others in the cyclic order is in the last gap. -/
theorem isCyclicOrder_cons_iff {θ : ℝ} {p : Fin s → ℝ} (hθ : θ ∈ Ico 0 (2 * Real.pi))
    (hp : ∀ l, p l ∈ Ico 0 (2 * Real.pi)) :
    IsCyclicOrder (Fin.cons θ p : Fin (s + 1) → ℝ) ↔ InGap θ p := by
  have hoff : ∀ l, offset (Fin.cons θ p : Fin (s + 1) → ℝ) 0 l.succ = afterShift θ (p l) - θ := by
    intro l
    rw [offset, Fin.cons_succ, Fin.cons_zero, toIcoMod_eq_iff]
    rcases lt_or_ge (p l) θ with h | h
    · simp only [afterShift, h, if_true, zero_add]
      exact ⟨⟨by linarith [(hp l).1, hθ.2], by linarith⟩, -1, by simp; ring⟩
    · simp only [afterShift, not_lt.2 h, if_false, zero_add]
      exact ⟨⟨by linarith, by linarith [(hp l).2, hθ.1]⟩, 0, by simp⟩
  have hpos : ∀ l, p l ≠ θ → 0 < afterShift θ (p l) - θ := fun l hl => by
    rcases lt_or_gt_of_ne hl with h | h
    · simp only [afterShift, h, if_true]
      linarith [(hp l).1, hθ.2]
    · simp only [afterShift, not_lt.2 h.le, if_false]
      linarith
  constructor
  · intro h
    refine ⟨fun l e => ?_, fun a a' haa => ?_⟩
    · have h' := h 0 0 l.succ rfl (Fin.succ_pos l)
      simp [offset_self, hoff, afterShift, e] at h'
    · have h' := h 0 a.succ a'.succ rfl (Fin.succ_lt_succ_iff.2 haa)
      simp only [hoff] at h'
      show afterShift θ (p a) < afterShift θ (p a')
      linarith
  · intro h z a b hz hab
    obtain rfl : z = 0 := Fin.ext (by simpa using hz)
    obtain ⟨b, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hab)
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a, rfl⟩
    · rw [offset_self, hoff]
      exact hpos b (h.1 b)
    · rw [hoff, hoff]
      exact sub_lt_sub_right (h.2 (Fin.succ_lt_succ_iff.1 hab)) θ

/-- An integral with the indicator of a set as weight is the integral over the set. -/
theorem integrableOn_inter_of_weight {X : Type*} [MeasurableSpace X] {μ : Measure X} {W S : Set X}
    (hW : MeasurableSet W) (hS : MeasurableSet S) {q f : X → ℝ}
    (hq : ∀ x ∈ W, q x = S.indicator 1 x) (hint : IntegrableOn (fun x => q x * f x) W μ) :
    IntegrableOn f (W ∩ S) μ ∧ ∫ x in W, q x * f x ∂μ = ∫ x in W ∩ S, f x ∂μ := by
  have he : ∀ x ∈ W, q x * f x = S.indicator f x := fun x hx => by
    by_cases hxS : x ∈ S <;> simp [hq x hx, hxS]
  refine ⟨(hint.mono_set inter_subset_left).congr_fun (fun x hx => ?_) (hW.inter hS), ?_⟩
  · show q x * f x = f x
    rw [he x hx.1, indicator_of_mem hx.2]
  · rw [setIntegral_congr_fun hW he, setIntegral_indicator hS]

namespace Face

variable {F : Face t s} {Γ : CurveFamily} {u₀ : ℝ}

/-- **The weighted integral at a component with all the legs.** -/
theorem setIntegral_weight_allLegs (hs : 2 ≤ s) (hall : ∀ l : Fin s, Sum.inr l ∈ F.A)
    {f : Config t s → ℝ} (hint : IntegrableOn (fun c => F.cyclicFaceWeight c * f c)
      (F.window (Γ.curve u₀) F.spanGauge)) :
    (∀ g, IntegrableOn f (F.window (Γ.curve u₀) F.spanGauge ∩ F.legSector g)) ∧
      ∫ c in F.window (Γ.curve u₀) F.spanGauge, F.cyclicFaceWeight c * f c =
        ∑ g, ∫ c in F.window (Γ.curve u₀) F.spanGauge ∩ F.legSector g, f c := by
  have hW : MeasurableSet (F.window (Γ.curve u₀) F.spanGauge) :=
    measurableSet_window (F.isOpen_domain Γ u₀) (isGauge_spanGauge hs hall _)
  obtain ⟨j, hj⟩ := F.anchor_leg ⟨0, by omega⟩ (hall _)
  obtain ⟨hi, he⟩ := integrableOn_inter_of_weight hW
    (MeasurableSet.iUnion fun g => (F.isOpen_legSector g).measurableSet) (fun c hc => by
      rw [cyclicFaceWeight_univ hc.1 hj hall]
      simp [indicator_apply, legSector]) hint
  have hig : ∀ g, IntegrableOn f (F.window (Γ.curve u₀) F.spanGauge ∩ F.legSector g) :=
    fun g => hi.mono_set (inter_subset_inter_right _ (subset_iUnion F.legSector g))
  refine ⟨hig, ?_⟩
  rw [he, inter_iUnion]
  exact integral_iUnion_fintype (fun g => hW.inter (F.isOpen_legSector g).measurableSet)
    (fun g g' hne => disjoint_left.2 fun c h h' => hne (eq_of_mem_legSector h.2 h'.2)) hig

end Face

/-- The form of the face with all the vertices is integrable on the screens in order if the
weighted one is on the window. -/
theorem integrableOn_increasingScreens {Γ : CurveFamily} {u₀ : ℝ} {f : Config t (m + 2) → ℝ}
    (hint : IntegrableOn (fun c => (anomalousFace t m).cyclicFaceWeight c * f c)
      ((anomalousFace t m).window (Γ.curve u₀) (anomalousGauge t m))) :
    IntegrableOn f
      ((anomalousFace t m).window (Γ.curve u₀) (anomalousGauge t m) ∩ increasingScreens t m) := by
  refine (hint.mono_set inter_subset_left).congr_fun (fun c hc => ?_)
    (measurableSet_window_inter (Γ.contDiff_curve u₀))
  have h1 : (fun i => (anomalousFace t m).legOffset c (i + 0)) = screenParameter c := by
    funext i
    by_cases hi : i = 0 <;> simp [Face.legOffset, mem_moving_iff, screenParameter, hi]
  show _ * f c = f c
  rw [Face.cyclicFaceWeight_univ hc.1.1 (j := 0) rfl fun _ => Finset.mem_univ _,
    if_pos ⟨0, by rw [h1]; exact hc.2⟩, one_mul]

end Jacobi.Invariance
