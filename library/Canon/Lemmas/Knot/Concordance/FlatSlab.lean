/-
A slab of a concordance with one nondegenerate critical point, made flat near the point.
-/
import Canon.Lemmas.Knot.Concordance.NormalForm
import Canon.Lemmas.Knot.Concordance.CriticalShift

/-!
# Flattening a slab with one critical point

Let the height of a concordance `F` have, in the slab between the levels `a` and `b`, only the
critical points `c + deck k`, nondegenerate and with value strictly between `a` and `b`.  The
normal form at `c` gives a concordance `F'` which is flat near `c` (affine in the space
coordinate, with the second derivative of the height of `F` at `c` as height) and which agrees
with `F` outside small squares about the points `c + deck k`, on which the heights of both stay
strictly between `a` and `b`.  So the two concordances have the same level links at the heights
`a` and `b`, and a path inside the slab of `F'` is a path inside the slab of `F`.

The flattening is made for slab maps (`Knot.IsSlabMap`), the maps of the plane which are
concordances over a set of heights only.

## Main results

* `Knot.IsLevelLink.of_eq_off_squares`: a level link of a map is a level link of every map which
  agrees with it away from squares that do not reach the level.
* `Knot.IsSlabMap.exists_flat_slab`: the flattened slab.
-/

open Set Filter Topology Metric
open scoped ContDiff Manifold

noncomputable section

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ × ℝ → E × ℝ} {S : Set ℝ}

/-- A level link of `F` at the height `h` is a level link of every map `F'` which agrees with `F`
away from the squares of radius `ρ` about the deck translates of a point `c`, if the heights of
`F` and `F'` do not take the value `h` on these squares. -/
theorem IsLevelLink.of_eq_off_squares {F F' : ℝ × ℝ → E × ℝ} {h : ℝ} {c : ℝ × ℝ} {ρ : ℝ}
    {n : ℕ} {L : Link 𝓘(ℝ, E) E n} {γ : Fin n → ℝ → ℝ × ℝ} (hL : IsLevelLink F h L γ)
    (hFF' : ∀ p, (∀ k : ℤ, ρ < ‖p - (c + deck k)‖) → F' p = F p)
    (hF : ∀ p (k : ℤ), ‖p - (c + deck k)‖ ≤ ρ → (F p).2 ≠ h)
    (hF' : ∀ p (k : ℤ), ‖p - (c + deck k)‖ ≤ ρ → (F' p).2 ≠ h) : IsLevelLink F' h L γ := by
  refine hL.of_eventuallyEq (fun p hp => ?_) (fun p hp => ?_)
  · rw [← hFF' p fun k => lt_of_not_ge fun hk => hF' p k hk hp]
    exact hp
  · have h1 : ∀ k : ℤ, ρ < ‖p - (c + deck k)‖ := fun k => lt_of_not_ge fun hk => hF p k hk hp
    filter_upwards [eventually_forall_lt_norm_sub_deck h1] with x hx
    exact hFF' x hx

/-- **Flattening a slab of a slab map with one critical point.**  If the only critical points of
the height of a slab map `F` with values in `[a, b]` are the deck translates of a nondegenerate
critical point `c` with value strictly between `a` and `b`, an inner point of the set of heights
`S`, there are a slab map `F'` over `S` and a radius `ρ` such that `F'` agrees with `F` near and
beyond the two edges of the strip, `F'` is the Taylor model of `F` on the square of radius `ρ`
about `c`, its height has no other critical points with values in `[a, b]` either, the slab
`a ≤ height ≤ b` of `F'` lies in that of `F`, and the two maps have the same level links at the
heights `a` and `b`. -/
theorem IsSlabMap.exists_flat_slab (hF : IsSlabMap F S) {a b : ℝ} {c : ℝ × ℝ}
    (hcS : S ∈ 𝓝 (F c).2) (hcrit : fderiv ℝ (fun p => (F p).2) c = 0)
    (hnd : Function.Injective (fderiv ℝ (fderiv ℝ fun p => (F p).2) c))
    (hac : a < (F c).2) (hcb : (F c).2 < b)
    (huniq : ∀ p, fderiv ℝ (fun p => (F p).2) p = 0 → (F p).2 ∈ Icc a b →
      ∃ k : ℤ, p = c + deck k) :
    ∃ (F' : ℝ × ℝ → E × ℝ) (ρ : ℝ), IsSlabMap F' S ∧
      (∃ ε > 0, ∀ t u, u < ε ∨ 1 - ε < u → F' (t, u) = F (t, u)) ∧ 0 < ρ ∧ F' c = F c ∧
      (∀ w : ℝ × ℝ, ‖w‖ ≤ ρ → F' (c + w) = ((F c).1 + fderiv ℝ (fun p => (F p).1) c w,
        (F c).2 + fderiv ℝ (fderiv ℝ fun p => (F p).2) c w w / 2)) ∧
      (∀ p, fderiv ℝ (fun p => (F' p).2) p = 0 → (F' p).2 ∈ Icc a b →
        ∃ k : ℤ, p = c + deck k) ∧
      (∀ x, (F' x).2 ∈ Icc a b → (F x).2 ∈ Icc a b) ∧
      (∀ {n : ℕ} {L : Link 𝓘(ℝ, E) E n} {γ : Fin n → ℝ → ℝ × ℝ},
        IsLevelLink F a L γ → IsLevelLink F' a L γ) ∧
      ∀ {n : ℕ} {L : Link 𝓘(ℝ, E) E n} {γ : Fin n → ℝ → ℝ × ℝ},
        IsLevelLink F' b L γ → IsLevelLink F b L γ := by
  have hgsm : ContDiff ℝ ∞ fun p => (F p).2 := hF.isAnnulusHeight.contDiff
  obtain ⟨hc0, hc1⟩ := hF.isAnnulusHeight.snd_mem_Ioo_of_fderiv_eq_zero hcrit
  obtain ⟨ρ₀, hρ₀, C, hC, hNF⟩ := hF.exists_normalForm hcrit hnd hcS
  -- a radius on which the height stays strictly between `a` and `b`, away from the edges
  obtain ⟨ρc, hρc, hρc0, hρc1, hFab⟩ : ∃ ρc : ℝ, 0 < ρc ∧ ρc ≤ c.2 / 2 ∧ ρc ≤ (1 - c.2) / 2 ∧
      ∀ p, ‖p - c‖ ≤ ρc → a < (F p).2 ∧ (F p).2 < b := by
    have hopen : IsOpen ((fun p => (F p).2) ⁻¹' Ioo a b) := isOpen_Ioo.preimage hgsm.continuous
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen c ⟨hac, hcb⟩
    refine ⟨min (ε / 2) (min (c.2 / 2) ((1 - c.2) / 2)),
      lt_min (by positivity) (lt_min (by positivity) (by linarith)),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _),
      fun p hp => hball ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    linarith [min_le_left (ε / 2) (min (c.2 / 2) ((1 - c.2) / 2))]
  -- the radius of the normal form
  obtain ⟨ρ, hρ, hρρ₀, hρρc, hCρa, hCρb⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ₀ ∧ ρ ≤ ρc ∧
      C * ρ ^ 2 < (F c).2 - a ∧ C * ρ ^ 2 < b - (F c).2 := by
    have hm : 0 < min ((F c).2 - a) (b - (F c).2) := lt_min (sub_pos.2 hac) (sub_pos.2 hcb)
    have hm' : 0 < min ((F c).2 - a) (b - (F c).2) / (2 * C) := by positivity
    have key : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ρ ≤ min ((F c).2 - a) (b - (F c).2) / (2 * C) →
        C * ρ ^ 2 < min ((F c).2 - a) (b - (F c).2) := by
      intro ρ h0 h1 h2
      rw [le_div_iff₀ (by positivity)] at h2
      nlinarith
    have h1 := key (min ρ₀ (min ρc (min 1 (min ((F c).2 - a) (b - (F c).2) / (2 * C)))))
      (lt_min hρ₀ (lt_min hρc (lt_min one_pos hm')))
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    exact ⟨_, lt_min hρ₀ (lt_min hρc (lt_min one_pos hm')), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), h1.trans_le (min_le_left _ _),
      h1.trans_le (min_le_right _ _)⟩
  obtain ⟨FN, hFN, hoff, hflatN, hcritN, hbound⟩ := hNF ρ hρ hρρ₀
  -- on the squares the heights of both maps lie strictly between `a` and `b`
  have hbound' : ∀ p, ‖p - c‖ ≤ ρ → |(FN p).2 - (F c).2| ≤ C * ρ ^ 2 := by
    have hcl : IsClosed {p : ℝ × ℝ | |(FN p).2 - (F c).2| ≤ C * ρ ^ 2} :=
      isClosed_le (continuous_abs.comp
        ((continuous_snd.comp hFN.contDiff.continuous).sub continuous_const)) continuous_const
    have hsub : Metric.ball c ρ ⊆ {p : ℝ × ℝ | |(FN p).2 - (F c).2| ≤ C * ρ ^ 2} := fun p hp =>
      hbound p (by rwa [Metric.mem_ball, dist_eq_norm] at hp)
    intro p hp
    have hmem : p ∈ closure (Metric.ball c ρ) := by
      rw [closure_ball c hρ.ne', Metric.mem_closedBall, dist_eq_norm]
      exact hp
    exact hcl.closure_subset_iff.2 hsub hmem
  have hS1 : ∀ p (k : ℤ), ‖p - (c + deck k)‖ ≤ ρ → a < (F p).2 ∧ (F p).2 < b := by
    intro p k hk
    have e : p = p - deck k + deck k := by abel
    rw [e, hF.apply_add_deck]
    exact hFab _ (by rw [sub_sub, add_comm (deck k) c]; exact hk.trans hρρc)
  have hS2 : ∀ p (k : ℤ), ‖p - (c + deck k)‖ ≤ ρ → a < (FN p).2 ∧ (FN p).2 < b := by
    intro p k hk
    have e : p = p - deck k + deck k := by abel
    rw [e, hFN.apply_add_deck]
    have h1 := abs_le.1 (hbound' (p - deck k) (by rw [sub_sub, add_comm (deck k) c]; exact hk))
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hS3 : ∀ p, (∀ k : ℤ, ρ < ‖p - (c + deck k)‖) → FN p = F p := fun p hp =>
    hoff p fun k => (hp k).le
  have hIcc : ∀ x, (FN x).2 ∈ Icc a b → (F x).2 ∈ Icc a b := by
    intro x hx
    by_cases hsq : ∃ k : ℤ, ‖x - (c + deck k)‖ ≤ ρ
    · obtain ⟨k, hk⟩ := hsq
      exact ⟨(hS1 x k hk).1.le, (hS1 x k hk).2.le⟩
    · rwa [hS3 x fun k => not_le.1 fun h => hsq ⟨k, h⟩] at hx
  have hFNc : FN c = F c := by
    have h1 := hflatN 0 (by simp; positivity)
    simpa using h1
  -- the two maps agree near and beyond the two edges of the strip
  have hedge : ∀ t u : ℝ, u < min (c.2 / 2) ((1 - c.2) / 2) ∨
      1 - min (c.2 / 2) ((1 - c.2) / 2) < u → FN (t, u) = F (t, u) := by
    intro t u hu
    refine hoff _ fun k => ?_
    have h1 : |u - c.2| ≤ ‖(t, u) - (c + deck k)‖ := by
      have := norm_snd_le ((t, u) - (c + deck k))
      simpa [deck_snd] using this
    have h2 := neg_abs_le (u - c.2)
    have h3 := le_abs_self (u - c.2)
    rcases hu with hu | hu
    · linarith [min_le_left (c.2 / 2) ((1 - c.2) / 2)]
    · linarith [min_le_right (c.2 / 2) ((1 - c.2) / 2)]
  refine ⟨FN, ρ / 2, hFN, ⟨min (c.2 / 2) ((1 - c.2) / 2), lt_min (by positivity) (by linarith),
    hedge⟩, half_pos hρ, hFNc, hflatN,
    fun p hp hmem => huniq p ((hcritN p).1 hp) (hIcc p hmem), hIcc, fun hL => ?_, fun hL' => ?_⟩
  · exact hL.of_eq_off_squares hS3 (fun p k hk h => (hS1 p k hk).1.ne' h)
      (fun p k hk h => (hS2 p k hk).1.ne' h)
  · exact hL'.of_eq_off_squares (fun p hp => (hS3 p hp).symm)
      (fun p k hk h => (hS2 p k hk).2.ne h) (fun p k hk h => (hS1 p k hk).2.ne h)

end Knot
