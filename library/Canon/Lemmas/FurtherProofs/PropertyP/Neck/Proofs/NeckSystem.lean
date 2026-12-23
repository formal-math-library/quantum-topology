/-
The critical points on the neck of genus two as a system for long necks.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Connected
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SignClasses
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SignFlow
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.Proofs.FlatSystem

/-!
# The neck of genus two

There are eight classes of critical points on the neck of genus two, one for each choice of signs.
They are flat and regular.  If both families of loops have the same small total weight, solutions on
a long neck which run from one of them to another one raise the index.

## Main results

* `FurtherProofs.PropertyP.IsFramedNeck.isFlatSystem`: the critical points are flat and regular.
* `FurtherProofs.PropertyP.IsFramedNeck.exists_isFlatSystem`,
  `FurtherProofs.PropertyP.IsFramedNeck.exists_isNeckSystem`: the system of the neck.
-/

open scoped ContDiff Manifold Quaternion
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

/-- The index of a solution with the charge `d` between critical points with `n` and `n'` negative
signs. -/
private theorem one_le_of_lt {w c d : ℝ} {σ j : ℤ} {n n' : ℕ} (hσ : σ = 1 ∨ σ = -1)
    (hσw : 0 < σ * w) (hw : |w| ≤ Real.pi ^ 2) (hn : n ≤ 2) (hn' : n' ≤ 2) (hd : d = 2 * j)
    (h : -(2 * w * n') - -(2 * w * n) < 2 * Real.pi ^ 2 * d) :
    1 ≤ 2 * d + (c + σ * n') - (c + σ * n) := by
  have h1 : |w| = σ * w := by
    rcases hσ with rfl | rfl
    · rw [Int.cast_one, one_mul] at hσw ⊢
      exact abs_of_pos hσw
    · rw [Int.cast_neg, Int.cast_one, neg_one_mul] at hσw ⊢
      exact abs_of_neg (neg_pos.1 hσw)
  set a : ℤ := σ * (n' - n) with ha
  have h2 : -(2 * |w| * a) < 4 * Real.pi ^ 2 * j := by
    have h3 : (σ : ℝ) * σ = 1 := by rcases hσ with rfl | rfl <;> simp
    rw [hd] at h
    rw [h1, ha]
    push_cast
    linear_combination h - 2 * w * (n' - n) * h3
  obtain ⟨h3, h4⟩ : -2 ≤ a ∧ a ≤ 2 := by rcases hσ with rfl | rfl <;> constructor <;> omega
  have h5 : 0 ≤ j := by
    by_contra! h5
    have h6 : (j : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h5
    have h7 : (a : ℝ) ≤ 2 := by exact_mod_cast h4
    nlinarith [abs_nonneg w, Real.pi_pos]
  have h6 : 1 ≤ 4 * j + a := by
    rcases h5.eq_or_lt with rfl | h5
    · rw [Int.cast_zero, mul_zero, neg_lt_zero] at h2
      have h6 : 0 < a := by exact_mod_cast pos_of_mul_pos_right h2 (by positivity)
      omega
    · omega
  have h7 : (1 : ℝ) ≤ 4 * j + a := by exact_mod_cast h6
  rw [ha] at h7
  push_cast at h7
  linarith

namespace IsFramedNeck

open FarTopology.InstantonClosed
open InstantonFloer.Closed (Form OrientedFrame chernSimons)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]
  [MulAction (Fin 2 → ℤˣ) N] {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  {d d' : Fin 3 → Fin 2 → ℤˣ} {up low : ℝ × ℂ → N} {κ : Fin 2 → ℝ → ℝ → ℝ} {hκ : IsLoopProfile κ}
  {x : (Fin 3 → ℤˣ) → Form N}
  (hN : IsFramedNeck (𝓡 3) f.toFun pairTwist d d' up low) (hκ' : IsSmallProfile κ)
  (hx : ∀ s, IsConnection (𝓡 3) pairTwist (x s))
  (h : ∀ s, ∃ g g', IsNeckFrame f.isFrame pairTwist d d' up low (x s) s g g')
  {K : ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
  ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun))} (hK : K ∈ symmOps _)
  {w : ℝ} (hw : ∀ k, ∫ y, (hN.layer f.isFrame hκ k).weight y ∂frameVolume f.toFun = w)
  (hw' : |w| ≤ Real.pi ^ 2)
include hκ' hx h hK hw hw'

/-- **The critical points of the neck of genus two** are flat and regular, and solutions between
them raise the index, if the total weights are equal and small. -/
theorem isFlatSystem (h0 : (∀ k t r, 0 ≤ κ k t r) ∨ ∀ k t r, κ k t r ≤ 0) :
    (hN.term f.isFrame hκ).IsFlatSystem x fun s =>
      (hN.term f.isFrame hκ).level hN.isTwist K (hx s) := by
  have := hN.preconnectedSpace
  have : ConnectedSpace N := { toNonempty := ⟨up 0⟩ }
  have hc : ∀ s, (hN.term f.isFrame hκ).IsCritical (x s) := fun s =>
    let ⟨_, _, h⟩ := h s
    hN.isCritical (hx s) h
  set n : (Fin 3 → ℤˣ) → ℕ := fun s => Finset.card {k : Fin 2 | s (![1, 0] k) = -1}
  obtain ⟨σ, c, hσ, hσw, hm⟩ : ∃ (σ : ℤ) (c : ℝ), (σ = 1 ∨ σ = -1) ∧ 0 < σ * w ∧
      ∀ s, (hN.term f.isFrame hκ).level hN.isTwist K (hx s) = c + σ * n s := by
    have hc : IsConnection (𝓡 3) pairTwist (0 : Form N) := isConnection_zero _
    set c := (hN.term f.isFrame hκ).level hN.isTwist K hc
    rcases h0 with h0 | h0
    · refine ⟨1, c, .inl rfl, ?_, fun s => ?_⟩
      · rw [Int.cast_one, one_mul, ← hw 0]
        exact hN.integral_weight_pos h0 hκ' 0
      · obtain ⟨g, g', hs⟩ := h s
        exact (hN.level_eq (hx s) hs hK h0 hκ').trans (by rw [Int.cast_one, one_mul])
    · refine ⟨-1, c, .inr rfl, ?_, fun s => ?_⟩
      · rw [Int.cast_neg, Int.cast_one, neg_one_mul, neg_pos, ← hw 0]
        exact hN.integral_weight_neg h0 hκ' 0
      · obtain ⟨g, g', hs⟩ := h s
        exact (hN.level_eq_of_nonpos (hx s) hs hK h0 hκ').trans (by push_cast; ring)
  refine ⟨hN.isHolonomyGradient hκ, hc, fun s => funext₂ fun i y => ?_,
    fun s => hN.isRegular (fun _ _ => mul_comm _ _) hκ' (hc s), fun A hA => ?_, fun s s' hs => ?_,
    ⟨_, fun A hA => hN.abs_function_le hA⟩, fun s s' m hlt => ?_, fun s s' hs => ?_,
    fun s => hN.isGaugeEquivalent_conj hκ' (hc s) fun _ _ => mul_comm _ _⟩
  · have h1 := (hc s).2 i y
    rwa [hN.curvature_eq_zero hκ' (hc s), zero_add] at h1
  · obtain ⟨s, g, g', hA'⟩ := hN.exists_isNeckFrame hκ' hA
    obtain ⟨k, k', hs⟩ := h s
    exact ⟨s, hA'.isGaugeEquivalent hN.toIsGenusTwoNeck hN.isTwist hA.1 (hx s) hs⟩
  · obtain ⟨g, g', h1⟩ := h s
    obtain ⟨k, k', h2⟩ := h s'
    exact h1.eq_of_isGaugeEquivalent hN (hx s) (hx s') h2 hs
  · obtain ⟨g, g', h1⟩ := h s
    obtain ⟨k, k', h2⟩ := h s'
    obtain ⟨i, hi, -⟩ := h1.exists_chernSimons_eq hN.toIsGenusTwoNeck hN.isTwist hN.toIsNeckTwist
      (hx s)
    obtain ⟨j, hj, -⟩ := h2.exists_chernSimons_eq hN.toIsGenusTwoNeck hN.isTwist hN.toIsNeckTwist
      (hx s')
    rw [hN.function_eq_card (hx s) h1 hw, hN.function_eq_card (hx s') h2 hw] at hlt
    rw [hm, hm]
    have hn : ∀ s, n s ≤ 2 := fun s => Finset.card_le_univ _
    refine one_le_of_lt (j := j - i + m) hσ hσw hw' (hn s) (hn s') ?_ hlt
    rw [IsKleinFour.card_four] at hi hj ⊢
    push_cast at hi hj ⊢
    linear_combination (hj - hi) / 2
  · obtain ⟨g, g', h1⟩ := h s
    obtain ⟨k, k', h2⟩ := h s'
    rw [hN.function_eq_card (hx s) h1 hw, hN.function_eq_card (hx s') h2 hw] at hs
    have hw0 : w ≠ 0 := by
      rintro rfl
      simp at hσw
    rw [hm, hm, mul_left_cancel₀ (mul_ne_zero two_ne_zero hw0) (neg_injective hs)]

omit hκ' hx h hK hw hw' in
/-- **The neck of genus two has a flat system of critical points**, for small perturbations. -/
theorem exists_isFlatSystem {ε : ℝ} (hε : 0 < ε) : ∃ κ, ∃ hκ : IsLoopProfile κ, IsSmallProfile κ ∧
    (∀ k t r, κ k t r ∈ Icc (-ε) 0) ∧ ∃ (x : (Fin 3 → ℤˣ) → Form N)
      (hx : ∀ s, IsConnection (𝓡 3) pairTwist (x s)),
      (∀ s, ∃ g g', IsNeckFrame f.isFrame pairTwist d d' up low (x s) s g g') ∧
        ∀ K ∈ symmOps ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun)),
          (hN.term f.isFrame hκ).IsFlatSystem x fun s =>
            (hN.term f.isFrame hκ).level hN.isTwist K (hx s) := by
  obtain ⟨κ, hκ, hκ', hκ0, w, hw0, hw⟩ := hN.exists_isLoopProfile f.isFrame
    (lt_min hε (sq_pos_of_pos Real.pi_pos))
  choose x hx h using fun s => hN.toIsGenusTwoNeck.exists_isNeckFrame_sign (he := f.isFrame)
    hN.isTwist hN.toIsNeckTwist s
  refine ⟨κ, hκ, hκ', fun k t r => ⟨?_, (hκ0 k t r).2⟩, x, hx, fun s => ⟨_, _, h s⟩,
    fun K hK => hN.isFlatSystem hκ' hx (fun s => ⟨_, _, h s⟩) hK hw ?_
      (.inr fun k t r => (hκ0 k t r).2)⟩
  · exact (neg_le_neg (min_le_left _ _)).trans (hκ0 k t r).1
  · rw [abs_of_neg hw0.2]
    exact neg_le.1 ((neg_le_neg (min_le_right _ _)).trans hw0.1)

omit hκ' hx h hK hw hw' in
/-- **The neck of genus two has a system of critical points**, for small perturbations. -/
theorem exists_isNeckSystem {ε : ℝ} (hε : 0 < ε) : ∃ κ, ∃ hκ : IsLoopProfile κ, IsSmallProfile κ ∧
    (∀ k t r, κ k t r ∈ Icc (-ε) 0) ∧ ∃ (x : (Fin 3 → ℤˣ) → Form N)
      (hx : ∀ s, IsConnection (𝓡 3) pairTwist (x s)),
      (∀ s, ∃ g g', IsNeckFrame f.isFrame pairTwist d d' up low (x s) s g g') ∧
        ∀ K ∈ symmOps ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun)),
          ∀ V : Set N, V.Nonempty → (hN.term f.isFrame hκ).IsNeckSystem V x fun s =>
            (hN.term f.isFrame hκ).level hN.isTwist K (hx s) := by
  have := hN.preconnectedSpace
  have : ConnectedSpace N := { toNonempty := ⟨up 0⟩ }
  obtain ⟨κ, hκ, hκ', hκ0, x, hx, h, H⟩ := hN.exists_isFlatSystem (f := f) hε
  exact ⟨κ, hκ, hκ', hκ0, x, hx, h, fun K hK V hV => (H K hK).isNeckSystem hN.isTwist hV⟩

end IsFramedNeck

end FurtherProofs.PropertyP
