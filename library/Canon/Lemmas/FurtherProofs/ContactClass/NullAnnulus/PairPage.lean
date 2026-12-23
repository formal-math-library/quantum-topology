/-
The page of an open book with two more binding circles.
-/
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.PagePoint
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.ConnectedOff

/-!
# The page with two more binding circles

The page of an open book with two more binding circles is the old one outside a disc.  In the disc
it is a graph over the half plane without two points.

## Main results

* `FurtherProofs.ContactClass.IsTurnedBook.isPreconnected_sdiff_disc`: the old page without a
  disc.
* `FurtherProofs.ContactClass.IsPairBook.isPreconnected_disc`: the part of the new page in a disc.
* `FurtherProofs.ContactClass.IsPairBook.isPreconnected_openPage_sdiff`: the new page is connected
  off a closed set if the old one is.
-/

open Set Metric
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {n n' : ℕ} {L : Knot.Link (𝓡 3) M n}
  {T : Knot.Tube L} {L' : Knot.Link (𝓡 3) M n'} {T' : Knot.Tube L'} {ρ ρ' : M → ℂ} {t₀ σ : ℝ}
  {H H' : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {j : Fin n} {e : Fin n → Fin n'} {a b : Fin n'} {r : ℝ} {C : Set M}

/-- The points of a disc are in the box in which the coordinates are injective. -/
theorem bounds_of_norm_le {ζ : ℂ} (h : ‖ζ‖ ≤ 36) : |ζ.re| ≤ 36 ∧ -40 < ζ.im :=
  ⟨(Complex.abs_re_le_norm ζ).trans h,
    by linarith [(abs_le.1 ((Complex.abs_im_le_norm ζ).trans h)).1]⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- The points over a disc. -/
theorem roundMap_mem_roundImage_iff (hσ : 0 < σ) (hσ1 : 76 * σ ≤ 1) {ζ : ℂ} {θ : ℝ} (hζ : ‖ζ‖ ≤ 36)
    (hr : r ≤ 36) : roundMap T j t₀ σ ζ θ ∈ roundImage T j t₀ σ (closedBall 0 r) ↔ ‖ζ‖ ≤ r := by
  refine ⟨?_, fun h => ⟨ζ, mem_closedBall_zero_iff.2 h, θ, rfl⟩⟩
  rintro ⟨ζ', h1, θ', h2⟩
  rw [mem_closedBall_zero_iff] at h1
  have h3 := bounds_of_norm_le hζ
  have h4 := bounds_of_norm_le (h1.trans hr)
  rwa [← (eq_of_roundMap_eq hσ hσ1 h2 h4.1 h4.2.le h3.1 h3.2.le).1]

/-- The old page stays connected without a disc. -/
theorem IsTurnedBook.isPreconnected_sdiff_disc [T2Space M] (hT : IsTurnedBook o T ρ H) (hσ : 0 < σ)
    (hσ1 : 76 * σ ≤ 1) (hr : 0 ≤ r) (hr' : r < 20)
    (hC : Disjoint C (roundImage T j t₀ σ (ball 0 20))) (hU : IsPreconnected (openPage L ρ \ C)) :
    IsPreconnected ((openPage L ρ \ C) \ roundImage T j t₀ σ (closedBall 0 r)) := by
  refine isPreconnected_sdiff_of_sides (O := roundImage T j t₀ σ (ball 0 20))
    (T := (fun p : ℝ × ℝ => roundMap T j t₀ σ (p.1 * Complex.exp (p.2 * Complex.I)) π) ''
      (Ioo r 20 ×ˢ univ)) hU
    (isCompact_roundImage T j t₀ σ (isCompact_closedBall 0 r)).isClosed
    (isOpen_roundImage T j t₀ hσ isOpen_ball fun ζ hζ =>
      (bounds_of_norm_le (by linarith [mem_ball_zero_iff.1 hζ])).2)
    (inter_subset_right.trans fun _ ⟨ζ, hζ, h1⟩ => ⟨ζ, closedBall_subset_ball hr' hζ, h1⟩)
    ((isPreconnected_Ioo.prod isPreconnected_univ).image _ (Continuous.continuousOn
      ((continuous_roundMap T j t₀ σ).comp (f := fun p : ℝ × ℝ =>
        ((p.1 * Complex.exp (p.2 * Complex.I), π) : ℂ × ℝ)) (by fun_prop)))) ?_ ?_
  · rintro _ ⟨⟨s, θ⟩, ⟨hs, -⟩, rfl⟩
    have h1 : ‖(s : ℂ) * Complex.exp (θ * Complex.I)‖ = s := norm_mul_exp (by linarith [hs.1]) θ
    have h2 : ‖(s : ℂ) * Complex.exp (θ * Complex.I)‖ ≤ 36 := by linarith [hs.2]
    refine ⟨⟨(hT.roundMap_mem_openPage_iff hσ (bounds_of_norm_le h2).2).2 Complex.exp_pi_mul_I,
      fun hc => disjoint_left.1 hC hc ⟨_, mem_ball_zero_iff.2 (h1.trans_lt hs.2), π, rfl⟩⟩,
      fun hk => ?_⟩
    rw [roundMap_mem_roundImage_iff hσ hσ1 h2 (by linarith), h1] at hk
    exact hk.not_gt hs.1
  · rintro _ ⟨⟨⟨hx, -⟩, ζ, hζ, θ, rfl⟩, hxK⟩
    rw [mem_ball_zero_iff] at hζ
    rw [hT.roundMap_mem_openPage_iff hσ (bounds_of_norm_le (by linarith)).2] at hx
    rw [roundMap_mem_roundImage_iff hσ hσ1 (by linarith) (by linarith), not_le] at hxK
    refine ⟨(‖ζ‖, ζ.arg), ⟨⟨hxK, hζ⟩, mem_univ _⟩, ?_⟩
    simp only [Complex.norm_mul_exp_arg_mul_I]
    rw [roundMap, roundMap, hx, Complex.exp_pi_mul_I]

namespace IsPairBook

variable (h : IsPairBook o T ρ H j t₀ σ T' ρ' H' e a b)

include h

/-- Outside a disc the page does not change. -/
theorem mem_openPage_iff {x : M} (hx : x ∉ roundImage T j t₀ σ (closedBall 0 5)) :
    x ∈ openPage L' ρ' ↔ x ∈ openPage L ρ := by
  rw [openPage, openPage, Set.mem_sdiff, Set.mem_sdiff, mem_ofPred_eq, mem_ofPred_eq,
    h.mem_binding_iff, or_iff_left, h.angle_eq x fun ζ θ hζ h2 => hx
      ⟨ζ, mem_closedBall_zero_iff.2 hζ, θ, h2⟩]
  rintro ⟨ζ, θ, h2, h3⟩
  exact hx ⟨ζ, mem_closedBall_zero_iff.2 (by rcases h2 with rfl | rfl <;> simp), θ, h3⟩

/-- The part of the new page in a disc is connected. -/
theorem isPreconnected_disc (hT : IsTurnedBook o T ρ H) (hσ : 0 < σ) (hσ1 : 76 * σ ≤ 1)
    (hr : r ≤ 36) : IsPreconnected (roundImage T j t₀ σ (ball 0 r) ∩ openPage L' ρ') := by
  have h1 : ∀ ζ ∈ ball (0 : ℂ) r \ {Complex.I, -Complex.I},
      |ζ.re| ≤ 36 ∧ -40 < ζ.im ∧ pairFunction ζ ≠ 0 := fun ζ hζ => by
    obtain ⟨h1, h2⟩ := bounds_of_norm_le ((mem_ball_zero_iff.1 hζ.1).le.trans hr)
    exact ⟨h1, h2, fun h0 => hζ.2 (pairFunction_eq_zero_iff.1 h0)⟩
  convert (Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ)) (by simp) isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected (fun x _ => BoundarylessManifold.isInteriorPoint)
    (toFinite {Complex.I, -Complex.I})).image _ (continuousOn_pagePoint (T := T) (j := j) (t₀ := t₀)
      (σ := σ) |>.mono fun ζ hζ => (h1 ζ hζ).2.2) using 1
  rw [h.image_pagePoint hT hσ hσ1 h1]
  ext x
  refine ⟨fun ⟨⟨ζ, hζ, θ, h2⟩, hx⟩ => ⟨⟨ζ, ⟨hζ, fun h3 => hx.2 (h.mem_binding_iff.2
    (Or.inr ⟨ζ, θ, h3, h2⟩))⟩, θ, h2⟩, hx⟩, fun ⟨⟨ζ, hζ, θ, h2⟩, hx⟩ => ⟨⟨ζ, hζ.1, θ, h2⟩, hx⟩⟩

/-- **The new page is connected off a closed set if the old one is.** -/
theorem isPreconnected_openPage_sdiff [T2Space M] (hT : IsTurnedBook o T ρ H) (hσ : 0 < σ)
    (hσ1 : 76 * σ ≤ 1) (hC : Disjoint C (roundImage T j t₀ σ (ball 0 20)))
    (hU : IsPreconnected (openPage L ρ \ C)) : IsPreconnected (openPage L' ρ' \ C) := by
  have h15 : ‖(15 : ℂ)‖ = 15 := by simp
  have h1 : roundMap T j t₀ σ 15 π ∉ roundImage T j t₀ σ (closedBall 0 5) := fun hk => by
    rw [roundMap_mem_roundImage_iff hσ hσ1 (by rw [h15]; norm_num) (by norm_num), h15] at hk
    norm_num at hk
  have h2 : roundMap T j t₀ σ 15 π ∈ roundImage T j t₀ σ (ball 0 20) :=
    ⟨15, mem_ball_zero_iff.2 (by rw [h15]; norm_num), π, rfl⟩
  have h3 : roundMap T j t₀ σ 15 π ∈ openPage L ρ :=
    (hT.roundMap_mem_openPage_iff hσ (by simp)).2 Complex.exp_pi_mul_I
  have h4 : roundMap T j t₀ σ 15 π ∈
      (openPage L ρ \ C) \ roundImage T j t₀ σ (closedBall 0 5) :=
    ⟨⟨h3, fun hc => disjoint_left.1 hC hc h2⟩, h1⟩
  convert (hT.isPreconnected_sdiff_disc hσ hσ1 (by norm_num) (by norm_num) hC hU).union' ⟨_, h4,
    mem_inter h2 ((h.mem_openPage_iff h1).2 h3)⟩ (h.isPreconnected_disc hT hσ hσ1 (by norm_num))
    using 1
  ext x
  have h4 := h.mem_openPage_iff (x := x)
  have h5 : x ∈ roundImage T j t₀ σ (closedBall 0 5) → x ∈ roundImage T j t₀ σ (ball 0 20) :=
    fun ⟨ζ, hζ, h1⟩ => ⟨ζ, closedBall_subset_ball (by norm_num) hζ, h1⟩
  have h6 : x ∈ C → x ∉ roundImage T j t₀ σ (ball 0 20) := fun h => disjoint_left.1 hC h
  simp only [mem_union, Set.mem_sdiff, mem_inter_iff] at h4 ⊢
  tauto

end IsPairBook

end FurtherProofs.ContactClass
