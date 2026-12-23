/-
The crossing pairing does not depend on the time or on the push.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.Chain

/-!
# Independence of the time and of the push

The crossing counts of two pushable paths are the same at all small times of one sign, by moving
the time.  Those of two pushes agree at a time at which the composites of the two by times of one
sign keep the ends apart, as these composites join one push to the other.

## Main definitions

* `FloerTheory.AbsoluteGrading.PushApartTwo`: composites of two pushes by times of one sign keep two
  sets apart.

## Main results

* `FloerTheory.AbsoluteGrading.pairing_time_eq`: independence of the time.
* `FloerTheory.AbsoluteGrading.pairing_push_eq`: independence of the push.
-/

noncomputable section

open Set FloerAnalysis FloerAnalysis.IND FloerAnalysis.TransverseField FloerAnalysis.Increment
  HeegaardFloer
open scoped Manifold ContDiff Topology Real

namespace FloerTheory.AbsoluteGrading

variable {S : Type*}

/-- The composites of `Φ` and `Φ'` by times of one sign, of total length at most `|s|` and not both
zero, move no point of `A` onto one of `B`. -/
def PushApartTwo (Φ Φ' : ℝ → S → S) (A B : Set S) (s : ℝ) : Prop :=
  ∀ u v : ℝ, |u| + |v| ≤ |s| → 0 ≤ u * v → ¬ (u = 0 ∧ v = 0) →
    ∀ p ∈ A, ∀ q ∈ B, Φ' u (Φ v p) ≠ q

variable [TopologicalSpace S]

/-- A path pushable up to a time is so up to a shorter one. -/
theorem IsPushablePath.mono {Φ : ℝ → S → S} {s t : ℝ} {W : Set S} {γ : ℝ → S}
    (h : IsPushablePath Φ s W γ) (ht : |t| ≤ |s|) : IsPushablePath Φ t W γ :=
  ⟨h.continuous, h.start_mem, h.end_mem, fun u u' hu hu' =>
    h.apart u u' (hu.trans ht) (hu'.trans ht)⟩

/-- A chain pushable up to a time is so up to a shorter one. -/
theorem IsPushable.mono {Φ : ℝ → S → S} {s t : ℝ} {W : Set S} {P : Chain S}
    (h : IsPushable Φ s W P) (ht : |t| ≤ |s|) : IsPushable Φ t W P :=
  fun γ hγ => (h γ hγ).mono ht

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {Φ Φ' : ℝ → S → S} {V V' : S → ℂ}
  {s t t' : ℝ} {W U : Set S} {P Q : Chain S}

/-- A deformation of the map that keeps the edges apart keeps the crossing count. -/
theorem crossCount_congr {Ψ : ℝ → S → S} (hΨ : Continuous fun x : ℝ × S => Ψ x.1 x.2)
    {γ δ : ℝ → S} (hγ : Continuous γ) (hδ : Continuous δ)
    (h : ∀ r ∈ Icc (0 : ℝ) 1, EndsApart γ (Ψ r ∘ δ) 0 1 0 1) :
    crossCount (Ψ 0) γ δ = crossCount (Ψ 1) γ δ := by
  rw [crossCount, crossCount, pairIncrement_eq_of_homotopy (Γ := fun _ => γ)
    (Δ := fun r => Ψ r ∘ δ) (hγ.comp continuous_snd)
    (hΨ.comp (continuous_fst.prodMk (hδ.comp continuous_snd))) h]

/-- **The crossing count does not depend on the time** within one sign. -/
theorem crossCount_time_eq (hΦ : IsPush Φ V) (ht : |t| ≤ |s|) (ht' : |t'| ≤ |s|)
    (htt : 0 < t * t') {γ δ : ℝ → S} (hγ : IsPushablePath Φ s W γ)
    (hδ : IsPushablePath Φ s W δ) : crossCount (Φ t) γ δ = crossCount (Φ t') γ δ := by
  have h := crossCount_congr (Ψ := fun r => Φ ((1 - r) * t + r * t'))
    (hΦ.continuous.comp (show Continuous fun x : ℝ × S => ((1 - x.1) * t + x.1 * t', x.2) by
      fun_prop))
    hγ.continuous hδ.continuous fun r hr => by
      have hr' : 0 ≤ 1 - r := by linarith [hr.2]
      have hle : |(1 - r) * t + r * t'| ≤ |s| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hr', abs_of_nonneg hr.1]
        nlinarith [mul_le_mul_of_nonneg_left ht hr', mul_le_mul_of_nonneg_left ht' hr.1]
      refine endsApart_push hΦ (fun e => ?_) (hγ.mono hle) (hδ.mono hle)
      have : (1 - r) * (t * t) + r * (t * t') = 0 := by linear_combination t * e
      have h1 : 0 < t * t := mul_self_pos.2 fun h0 => by simp [h0] at htt
      nlinarith [mul_pos h1 htt, mul_nonneg hr' h1.le, mul_nonneg hr.1 htt.le]
  simpa using h

/-- **The pairing does not depend on the time.** -/
theorem pairing_time_eq (hΦ : IsPush Φ V) (hs : s ≠ 0) (ht0 : t ≠ 0) (ht : |t| ≤ |s|)
    (hP : IsPushable Φ s W P) (hQ : IsPushable Φ s W Q) :
    pairing Φ t P Q = pairing Φ s P Q := by
  rw [pairing_apply, pairing_apply]
  refine Finset.sum_congr rfl fun γ hγ => Finset.sum_congr rfl fun δ hδ => ?_
  have e : ∀ {a b : ℝ}, |a| ≤ |s| → |b| ≤ |s| → 0 < a * b →
      crossCount (Φ a) γ δ = crossCount (Φ b) γ δ := fun ha hb hab =>
    crossCount_time_eq hΦ ha hb hab (hP γ hγ) (hQ δ hδ)
  rw [pairWeight, pairWeight]
  rcases (mul_ne_zero ht0 hs).lt_or_gt with h | h
  · rw [e ht (abs_neg s).le (by linarith [h]), e ((abs_neg t).le.trans ht) le_rfl (by linarith [h]),
      add_comm (crossCount (Φ (-s)) γ δ)]
  · rw [e ht le_rfl h, e ((abs_neg t).le.trans ht) (abs_neg s).le (by linarith [h])]

/-- The composites of two pushes join the crossing counts of the two. -/
theorem crossCount_push_eq (hΦ : IsPush Φ V) (hΦ' : IsPush Φ' V') (ht : t ≠ 0)
    (hts : |t| ≤ |s|) (hWU : PushApartTwo Φ Φ' W U s) (hUW : PushApartTwo Φ Φ' U W s)
    {γ δ : ℝ → S} (hγ : Continuous γ) (hγ₀ : γ 0 ∈ W) (hγ₁ : γ 1 ∈ W) (hγU : range γ ⊆ U)
    (hδ : Continuous δ) (hδ₀ : δ 0 ∈ W) (hδ₁ : δ 1 ∈ W) (hδU : range δ ⊆ U) :
    crossCount (Φ t) γ δ = crossCount (Φ' t) γ δ := by
  have h := crossCount_congr (Ψ := fun r p => Φ' (r * t) (Φ ((1 - r) * t) p))
    (hΦ'.continuous.comp ((show Continuous fun x : ℝ × S => x.1 * t by fun_prop).prodMk
      (hΦ.continuous.comp (show Continuous fun x : ℝ × S => ((1 - x.1) * t, x.2) by fun_prop))))
    hγ hδ fun r hr => by
      have hr' : 0 ≤ 1 - r := by linarith [hr.2]
      have hle : |r * t| + |(1 - r) * t| ≤ |s| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hr', abs_of_nonneg hr.1]
        linarith [show r * |t| + (1 - r) * |t| = |t| by ring]
      have hsign : 0 ≤ r * t * ((1 - r) * t) := by
        nlinarith [mul_nonneg (mul_nonneg hr.1 hr') (mul_self_nonneg t)]
      have h0 : ¬ (r * t = 0 ∧ (1 - r) * t = 0) := fun h => ht (by linarith [h.1, h.2])
      rintro ⟨x, y⟩ (⟨-, rfl | rfl⟩ | ⟨rfl | rfl, -⟩)
      exacts [(hWU _ _ hle hsign h0 _ hδ₀ _ (hγU (mem_range_self x))).symm,
        (hWU _ _ hle hsign h0 _ hδ₁ _ (hγU (mem_range_self x))).symm,
        (hUW _ _ hle hsign h0 _ (hδU (mem_range_self y)) _ hγ₀).symm,
        (hUW _ _ hle hsign h0 _ (hδU (mem_range_self y)) _ hγ₁).symm]
  simpa [hΦ.apply_zero, hΦ'.apply_zero] using h

/-- **The pairing does not depend on the push.** -/
theorem pairing_push_eq (hΦ : IsPush Φ V) (hΦ' : IsPush Φ' V') (ht : t ≠ 0)
    (hWU : PushApartTwo Φ Φ' W U t) (hUW : PushApartTwo Φ Φ' U W t)
    (hP : IsPushable Φ s W P) (hQ : IsPushable Φ s W Q) (hPU : ∀ γ ∈ P.support, range γ ⊆ U)
    (hQU : ∀ δ ∈ Q.support, range δ ⊆ U) : pairing Φ t P Q = pairing Φ' t P Q := by
  rw [pairing_apply, pairing_apply]
  refine Finset.sum_congr rfl fun γ hγ => Finset.sum_congr rfl fun δ hδ => ?_
  have e : ∀ a : ℝ, a ≠ 0 → |a| ≤ |t| → crossCount (Φ a) γ δ = crossCount (Φ' a) γ δ :=
    fun a ha hat => crossCount_push_eq hΦ hΦ' ha hat hWU hUW
      (hP γ hγ).continuous (hP γ hγ).start_mem (hP γ hγ).end_mem (hPU γ hγ)
      (hQ δ hδ).continuous (hQ δ hδ).start_mem (hQ δ hδ).end_mem (hQU δ hδ)
  rw [pairWeight, pairWeight, e t ht le_rfl, e (-t) (neg_ne_zero.2 ht) (abs_neg t).le]

end FloerTheory.AbsoluteGrading
