/-
Thin fingers that nearly close up, drawn.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Storeys
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.ClosingFinger
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.DrawnReadings
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.FingerPicture
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.ThinFinger

/-!
# Thin fingers that nearly close up

A thin finger that has grown nearly once round a component, up to a gap before a marked point, is
drawn as a cable of which two parallels turn back there.

## Main results

* `FoamCat.KirbyColour.IsThin.isTurnedPicture`.
-/

open scoped Manifold ContDiff Topology
open Diagram Set Filter
open KhRTwo (mirrorDrawn)
open Lasagna.GlTwo

noncomputable section

namespace FoamCat.KirbyColour

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {m : Fin n → ℕ} {i : Fin n}
  {y : Parallel m → ℝ} {ε s : ℝ}

namespace IsThin

variable (h : IsThin ε s i y) {θ₀ β t : ℝ} (ht : 7 / 8 ≤ 3 * t - 1)
  (hend : fingerEnd (2 * ε * s) t = 2 * Real.pi - β)
include h ht hend

/-- The finger with a gap of the width `β`. -/
theorem fingerHeight_eq (θ : ℝ) : fingerHeight ε s θ₀ (t, θ) =
    s ^ 2 * (1 - 2 * gapShare (2 * ε * s) β (θ - θ₀)) := by
  rw [fingerHeight, growth_of_ge ht, hend, turningWave_two_pi_sub h.length_pos
    (by linarith [h.short, Real.pi_gt_three])]

/-- **Thin fingers with a gap before a marked point** are drawn as cables with a turn. -/
theorem isTurnedPicture (hy : ArePlaces y) {D : PlaneDiagram n} (hD : D.IsProjectionOf L)
    {ε₀ δ : ℝ} (hg : IsFamilyGrid D (fun i t => L i t 2) ε₀ δ) {T : Knot.Tube L.mirror}
    (hT : T.IsRibbon ε) (hε : 2 * ε ≤ ε₀) {j : ℕ} (hj : j ≤ m i) {x : Parallel (addPair m i) → ℝ}
    (hx : ArePlaces x) (hxy : ∀ a, x (newParallel i j a) = y a)
    (hxs : ∀ b, x (pairParallel hj b) = if b then Real.tan s else -Real.tan s) {θ₁ : ℝ}
    (hθ₁ : ∀ θ ∈ Ioo (θ₁ - δ / 2) θ₁, ∀ j b c, D.IsCrossingParam i j b c → δ < |θ - b|)
    (hδ : δ ≤ 4) (hβ : 4 * (2 * ε * s) ≤ β) (hβδ : β + 2 * ε * s < δ / 4) {W : DrawnLink}
    (hW : (h.family hy T (θ₁ - δ / 4)).IsLevelLink (0, t) ⟨_, W.link⟩) :
    IsTurnedPicture (mirrorDrawn W) D (fun i t => L i t 2) ε₀ δ (addPair m i)
      (fun k a => -(ε * Real.arctan (placeAt x k a))) i j θ₁ := by
  have hp := Real.pi_gt_three
  have hδ' := h.length_pos
  have hs2 := pow_pos h.pos 2
  set θ₀ := θ₁ - δ / 4 with hθ₀
  have hv := h.fingerHeight_eq (θ₀ := θ₀) ht hend
  obtain ⟨c, hc1, hc2, hc⟩ := exists_gapShare_eq (b := β) hδ' h.short (by linarith) (by linarith)
    (by
      rw [turnShare_eq_half hδ' (by linarith [h.short]) (by linarith) (by linarith)]
      norm_num)
  have hjm : j + 1 < addPair m i i := by
    simp only [addPair, Pi.add_apply, Pi.single_eq_same]
    omega
  refine isTurnedPicture_mirrorDrawn hD hg hT hε (v := fun θ => fingerHeight ε s θ₀ (t, θ))
    (fun k a b hab hb => ?_) hjm ⟨h.pos, by linarith [h.le_half]⟩ ?_ ?_ hθ₁ (by linarith)
    (((h.isGrowth θ₀).contDiff.continuous).comp (by fun_prop))
    (fun θ => (h.isGrowth θ₀).periodic t θ) (fun θ hθ => ?_)
    (fun θ => (h.isGrowth θ₀).le_sq t θ) (a := θ₀ + c) (b := θ₀ - β - c) (by linarith) (by linarith)
    (by linarith) ?_ ?_ (fun θ hθ => ?_) (fun θ hθ => ?_) (fun θ hθ => ?_) fun P => ?_
  · rw [placeAt_of_lt (hab.trans hb), placeAt_of_lt hb]
    exact hx _ _ rfl hab
  · rw [placeAt_of_lt (by omega)]
    exact hxs false
  · rw [placeAt_of_lt hjm]
    exact hxs true
  · rw [hv, gapShare, turnShare_eq_half hδ' (by linarith [h.short]) (by linarith [hθ.1])
      (by linarith [hθ.2]), turnShare_eq_half hδ' (by linarith [h.short]) (by linarith [hθ.1])
      (by linarith [hθ.2])]
    ring
  · rw [hv, ((hc _ (by linarith) (by linarith)).2).2 (.inl (by ring))]
    ring
  · rw [hv, ((hc _ (by linarith) (by linarith)).2).2 (.inr (by ring))]
    ring
  · rw [hv]
    have h1 := (hc (θ - θ₀) (by linarith [hθ.1]) (by linarith [hθ.2])).1.not.2
      fun h2 => by linarith [hθ.2]
    nlinarith
  · rw [hv]
    have h1 := (hc (θ - θ₀) (by linarith [hθ.1]) (by linarith [hθ.2])).1.2
      ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    nlinarith
  · rw [hv]
    have h1 := (hc (θ - θ₀) (by linarith [hθ.1]) (by linarith [hθ.2])).1.not.2
      fun h2 => by linarith [hθ.1]
    nlinarith
  · rw [hW.1]
    refine (h.mem_family_iff hy T).trans (or_congr_left ⟨?_, ?_⟩)
    · rintro ⟨a, θ, rfl⟩
      refine ⟨_, (newParallel i j a).2, (newParallel i j a).2.2, ?_, θ, by
        rw [placeAt_of_lt (newParallel i j a).2.2]
        exact congrArg (fun z : ℝ => T a.1 (θ, (z : ℂ))) (hxy a)⟩
      rintro ⟨h1, h2 | h2⟩
      · exact newParallel_ne_pairParallel hj a false (parallel_ext h1 h2)
      · exact newParallel_ne_pairParallel hj a true (parallel_ext h1 h2)
    · rintro ⟨k, l, hl, hkl, θ, rfl⟩
      rw [placeAt_of_lt hl]
      rcases exists_old_or_pair hj ⟨k, l, hl⟩ with ⟨a, ha⟩ | ⟨b, hb⟩
      · exact ⟨a, θ, by rw [← ha, hxy]; exact congrArg (fun q : Parallel (addPair m i) =>
          T q.1 (θ, (y a : ℂ))) ha⟩
      · refine absurd ⟨congrArg (fun q : Parallel (addPair m i) => q.1) hb.symm, ?_⟩ hkl
        have := congrArg (fun q : Parallel (addPair m i) => (q.2 : ℕ)) hb
        cases b
        exacts [.inl this.symm, .inr this.symm]

end IsThin

end FoamCat.KirbyColour

end
