/-
The segment between two Morse links that differ in a window of parameters of one component.
-/
import Canon.Lemmas.Kontsevich.Link.MorseStep
import Canon.Lemmas.Kontsevich.Invariance.Segment

/-!
# The segment lemma for links

Let `L₁` and `L₂` be two Morse links of `ℝ³` with the same components other than the `i`-th,
whose `i`-th components coincide outside the inner part of a window of parameters.  The segment
between them moves the component `i` along the segment between the two knots
(`Kontsevich.Invariance.segmentCurve`) and keeps the other components.  Under the hypotheses of
the segment lemma for the knots of the component `i`
(`Kontsevich.Invariance.morseStep_of_eq_off_window`), if moreover the inner window of the first
link is farther from the other components than from the second link, and the critical levels of
the other components are far from the level of the window, every link of the segment is a Morse
link whose critical points lie on pairwise different levels.  So the two links are the ends of
one step (`Kontsevich.LinkInvariance.MorseStep`).

## Main statements

* `Kontsevich.LinkInvariance.segmentCurve_ne_other`: the segment of the component does not meet
  the other components.
* `Kontsevich.LinkInvariance.segmentCurve_height_ne_other`: a critical value of the height of
  the segment is not a critical value of another component.
* `Kontsevich.LinkInvariance.morseStep_of_eq_off_window`: the segment lemma for links.
-/

open scoped Manifold ContDiff
open Set Filter Topology

noncomputable section

namespace Kontsevich

namespace LinkInvariance

open Invariance (segmentCurve)

variable {k : ℕ} {L₁ L₂ : Link3 k} {i : Fin k} {A A' B' B : ℝ}

/-- The segment between the `i`-th components of two links, in terms of the links. -/
theorem segmentCurve_component (L₁ L₂ : Link3 k) (i : Fin k) (l s : ℝ) :
    segmentCurve (L₁.component i) (L₂.component i) l s = L₁ i s + l • (L₂ i s - L₁ i s) :=
  rfl

/-- The segment between the `i`-th components of two links that coincide at the parameters
without a translate in the inner window does not meet another component of the first link, if
on the inner window the second link is nearer to the first than the other components are. -/
theorem segmentCurve_ne_other
    (heq : ∀ s, (∀ n : ℤ, s + n * (2 * Real.pi) ∉ Icc A' B') → L₂ i s = L₁ i s) {d : ℝ}
    (hsepo : ∀ s ∈ Icc A' B', ∀ j, j ≠ i → ∀ t, d ≤ dist (L₁ i s) (L₁ j t))
    (hclose : ∀ s ∈ Icc A' B', dist (L₂ i s) (L₁ i s) < d)
    {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (s : ℝ) (j : Fin k) (hj : j ≠ i) (t : ℝ) :
    segmentCurve (L₁.component i) (L₂.component i) l s ≠ L₁ j t := by
  intro hst
  by_cases hin : ∃ n : ℤ, s + n * (2 * Real.pi) ∈ Icc A' B'
  · obtain ⟨n, hn⟩ := hin
    rw [← (Invariance.periodic_segmentCurve (L₁.component i) (L₂.component i) l).int_mul n s]
      at hst
    have h1 := hsepo _ hn j hj t
    have h2 := hclose _ hn
    have h3 : dist (segmentCurve (L₁.component i) (L₂.component i) l (s + n * (2 * Real.pi)))
        (L₁ i (s + n * (2 * Real.pi))) ≤
        dist (L₂ i (s + n * (2 * Real.pi))) (L₁ i (s + n * (2 * Real.pi))) := by
      rw [dist_eq_norm, dist_eq_norm]
      have h4 : segmentCurve (L₁.component i) (L₂.component i) l (s + n * (2 * Real.pi)) -
          L₁ i (s + n * (2 * Real.pi)) =
          l • (L₂ i (s + n * (2 * Real.pi)) - L₁ i (s + n * (2 * Real.pi))) := by
        rw [segmentCurve_component, add_sub_cancel_left]
      rw [h4, norm_smul, Real.norm_eq_abs, abs_of_nonneg hl0]
      exact mul_le_of_le_one_left (norm_nonneg _) hl1
    rw [hst, dist_comm] at h3
    linarith
  · have hoff : segmentCurve (L₁.component i) (L₂.component i) l s = L₁ i s := by
      rw [segmentCurve_component, heq s fun n hn => hin ⟨n, hn⟩, sub_self, smul_zero, add_zero]
    rw [hoff] at hst
    exact hj (L₁.injective hst).1.symm

/-- A critical value of the height of the segment between the `i`-th components of two links is
not a critical value of another component of the first link, when the two components coincide
outside the inner window, the heights of the window are near a level that is far from the
critical levels of the other components, and the critical points of the first link lie on
pairwise different levels. -/
theorem segmentCurve_height_ne_other (hA : A < A') (hB' : B' < B)
    (hS₁ : HasDistinctCriticalValues L₁)
    (heq : ∀ s, (∀ n : ℤ, s + n * (2 * Real.pi) ∉ Icc A' B') → L₂ i s = L₁ i s)
    {c₀ η : ℝ} (hJ₁ : ∀ s ∈ Icc A B, |L₁.height i s - c₀| < η)
    (hJ₂ : ∀ s ∈ Icc A B, |L₂.height i s - c₀| < η)
    (hJo : ∀ j, j ≠ i → ∀ t, deriv (L₁.height j) t = 0 → η ≤ |L₁.height j t - c₀|)
    {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (s : ℝ)
    (h1 : deriv (fun x => segmentCurve (L₁.component i) (L₂.component i) l x 2) s = 0)
    (j : Fin k) (hj : j ≠ i) (s' : ℝ) (h2 : deriv (L₁.height j) s' = 0) :
    segmentCurve (L₁.component i) (L₂.component i) l s 2 ≠ L₁.height j s' := by
  have hper0 : Function.Periodic
      (fun x => segmentCurve (L₁.component i) (L₂.component i) l x 2) (2 * Real.pi) := fun x => by
    beta_reduce
    rw [Invariance.periodic_segmentCurve (L₁.component i) (L₂.component i) l x]
  have hper1 := NondegenerateCritical.periodic_deriv hper0
  revert h1
  refine Invariance.forall_of_forall_mem_Ico (P := fun s =>
    deriv (fun x => segmentCurve (L₁.component i) (L₂.component i) l x 2) s = 0 →
    segmentCurve (L₁.component i) (L₂.component i) l s 2 ≠ L₁.height j s') A
    (fun s n h => ?_) (fun s hs => ?_) s
  · beta_reduce at h ⊢
    intro h1
    have e0 : segmentCurve (L₁.component i) (L₂.component i) l (s + n * (2 * Real.pi)) 2 =
        segmentCurve (L₁.component i) (L₂.component i) l s 2 := (hper0.int_mul n) s
    rw [(hper1.int_mul n) s, e0] at h
    exact h h1
  beta_reduce
  rw [Invariance.deriv_segmentCurve_height, Invariance.segmentCurve_height]
  beta_reduce
  intro h1 h3
  rcases le_or_gt s B with hle | hgt
  · -- in the window the level is near `c₀`
    have hsI : s ∈ Icc A B := ⟨hs.1, hle⟩
    have h4 := Invariance.abs_convexComb_lt hl0 hl1 (hJ₁ s hsI) (hJ₂ s hsI)
    have h5 : (1 - l) * (L₁.component i).height 0 s + l * (L₂.component i).height 0 s - c₀ =
        (1 - l) * (L₁.height i s - c₀) + l * (L₂.height i s - c₀) := by
      show (1 - l) * L₁.height i s + l * L₂.height i s - c₀ = _
      ring
    rw [h3] at h5
    rw [← h5] at h4
    exact absurd h4 (not_lt.2 (hJo j hj s' h2))
  · -- outside the window the point is a critical point of the first link
    have hev : (L₂.component i).height 0 =ᶠ[𝓝 s] (L₁.component i).height 0 :=
      Invariance.height_eventuallyEq_of_mem_Ioo (K₁ := L₁.component i) (K₂ := L₂.component i)
        hA hB' heq ⟨hgt, hs.2⟩
    rw [hev.deriv_eq] at h1
    have ha : deriv ((L₁.component i).height 0) s = 0 := by linear_combination h1
    rw [hev.self_of_nhds] at h3
    have h6 : L₁.height i s = L₁.height j s' := by
      have h7 : (1 - l) * (L₁.component i).height 0 s + l * (L₁.component i).height 0 s =
          L₁.height i s := by
        show (1 - l) * L₁.height i s + l * L₁.height i s = _
        ring
      rw [← h7]
      exact h3
    exact hj (hS₁ i j s s' ha h2 h6).1.symm

/-- **The segment lemma for links.**  Two Morse links with the same components other than the
`i`-th, whose `i`-th components satisfy the hypotheses of the segment lemma for knots, such that
the inner window of the first link is farther from its other components than from the second
link and the critical levels of the other components are far from the level of the window, are
the two ends of a family of Morse links with pairwise different critical values. -/
theorem morseStep_of_eq_off_window (hA : A < A') (hA' : A' < B') (hB' : B' < B)
    (hB : B < A + 2 * Real.pi) (hM₁ : L₁.IsMorse) (hM₂ : L₂.IsMorse)
    (hS₁ : HasDistinctCriticalValues L₁)
    (heq : ∀ s, (∀ n : ℤ, s + n * (2 * Real.pi) ∉ Icc A' B') → L₂ i s = L₁ i s)
    (hother : ∀ j, j ≠ i → ∀ s, L₂ j s = L₁ j s) {ν₀ ν₁ : ℝ}
    (hg₁ : ∀ s ∈ Icc A B,
      0 < deriv (fun x => L₁ i x 0) s * ν₀ + deriv (fun x => L₁ i x 1) s * ν₁)
    (hg₂ : ∀ s ∈ Icc A B,
      0 < deriv (fun x => L₂ i x 0) s * ν₀ + deriv (fun x => L₂ i x 1) s * ν₁)
    {d : ℝ}
    (hsep : ∀ s ∈ Icc A' B', ∀ t, (∀ n : ℤ, t + n * (2 * Real.pi) ∉ Ioo A B) →
      d ≤ dist (L₁ i s) (L₁ i t))
    (hsepo : ∀ s ∈ Icc A' B', ∀ j, j ≠ i → ∀ t, d ≤ dist (L₁ i s) (L₁ j t))
    (hclose : ∀ s ∈ Icc A' B', dist (L₂ i s) (L₁ i s) < d)
    (hsign : ∀ s ∈ Icc A B,
      SignType.sign (deriv (L₂.height i) s) = SignType.sign (deriv (L₁.height i) s))
    {c₀ η : ℝ} (hJ₁ : ∀ s ∈ Icc A B, |L₁.height i s - c₀| < η)
    (hJ₂ : ∀ s ∈ Icc A B, |L₂.height i s - c₀| < η)
    (hJout : ∀ s, (∀ n : ℤ, s + n * (2 * Real.pi) ∉ Icc A B) → deriv (L₁.height i) s = 0 →
      η ≤ |L₁.height i s - c₀|)
    (hJo : ∀ j, j ≠ i → ∀ t, deriv (L₁.height j) t = 0 → η ≤ |L₁.height j t - c₀|)
    (hord : ∀ x ∈ Icc A B, ∀ x' ∈ Icc A B, x < x' → deriv (L₁.height i) x = 0 →
      deriv (L₁.height i) x' = 0 →
      0 < (L₁.height i x - L₁.height i x') * (L₂.height i x - L₂.height i x')) :
    MorseStep L₁ L₂ := by
  have hl0 : ∀ u : ℝ, 0 ≤ Real.smoothTransition u := Real.smoothTransition.nonneg
  have hl1 : ∀ u : ℝ, Real.smoothTransition u ≤ 1 := Real.smoothTransition.le_one
  refine MorseStep.of_component_curves (F := fun _ => L₁) (isSmoothFamily_const L₁) i
    (σ := id) contDiff_id
    (c := fun u s => segmentCurve (L₁.component i) (L₂.component i) (Real.smoothTransition u) s)
    (a := 0) (b := 1) (δ := 1) zero_le_one one_pos
    (Invariance.contDiff_segmentCurve_smoothTransition (L₁.component i) (L₂.component i))
    (fun u => Invariance.periodic_segmentCurve _ _ _) (fun u _ s => ?_) (fun u _ s t h => ?_)
    (fun u _ s j hj t => ?_) (fun u _ s h => ?_) (fun u _ j _ s hs => hM₁ j s hs) ∅
    (fun u _ _ s s' h1 h2 h3 => ?_) (fun u _ _ s h1 j hj s' h2 => ?_)
    (fun u _ _ j _ j' _ s s' hs hs' h => hS₁ j j' s s' hs hs' h) (fun s => ?_)
    (fun _ _ _ => rfl) (fun s => ?_) hother
  · exact Invariance.deriv_segmentCurve_ne_zero (K₁ := L₁.component i) (K₂ := L₂.component i)
      hA hB' heq hg₁ hg₂ (hl0 u) (hl1 u) s
  · exact Invariance.segmentCurve_injective (K₁ := L₁.component i) (K₂ := L₂.component i) hA
      hA' hB' hB heq hg₁ hg₂ hsep hclose (hl0 u) (hl1 u) s t h
  · exact segmentCurve_ne_other heq hsepo hclose (hl0 u) (hl1 u) s j hj t
  · exact Invariance.deriv_deriv_segmentCurve_ne_zero (K₁ := L₁.component i)
      (K₂ := L₂.component i) hA hA' hB' (isMorse_component hM₁ i) (isMorse_component hM₂ i) heq
      hsign (hl0 u) (hl1 u) s h
  · exact Invariance.segmentCurve_distinct (K₁ := L₁.component i) (K₂ := L₂.component i) hA hB'
      (hS₁.component i) heq hsign hJ₁ hJ₂ hJout hord (hl0 u) (hl1 u) s s' h1 h2 h3
  · exact segmentCurve_height_ne_other hA hB' hS₁ heq hJ₁ hJ₂ hJo (hl0 u) (hl1 u) s h1 j hj s'
      h2
  · rw [segmentCurve_component, Real.smoothTransition.zero, zero_smul, add_zero]
  · rw [segmentCurve_component, Real.smoothTransition.one, one_smul, add_sub_cancel]

end LinkInvariance

end Kontsevich

end
