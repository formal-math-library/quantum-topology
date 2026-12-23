/-
A family of links frozen at an event of its projection, as segments.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Loop
import Canon.Lemmas.ComplementaryLemmas.MoveEvents.FrozenFamily

/-!
# Frozen segments

Near an event of the projection of a moving link the motion is isotopic, with the same ends, to
two runs: first only what lies over a small disc follows the time, then the rest catches up.  The
first run rests outside the disc and the second has regular projection.

## Main results

* `FurtherProofs.LasagnaBraid.exists_frozenSegment`: **the two runs.**
-/

noncomputable section

open Knot Set Filter Metric
open Diagram (PlaneDiagram vertProj freeze IsBumpAt IsEventTimeAt)
open scoped Manifold ContDiff Topology

namespace FurtherProofs.LasagnaBraid

variable {n : ℕ}

/-- **The segments of an event.**  For a small bump `χ` at the point of an event and times
`s < e < t` close to it there is a family of two parameters, the family frozen by `χ`: along its
lower edge it rests outside the disc and has at most one singular position, at its corner it has
the overcrossings of the first diagram outside the disc, its other edge is regular, and its
diagonal is isotopic to the motion from `s` to `t`. -/
theorem exists_frozenSegment {Φ : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hΦ : Link.IsLinkFamily Φ) {e : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (he' : IsEventTimeAt (fun u i t => vertProj (Φ u i t)) e x) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ χ, IsBumpAt χ x ρ →
      ∃ δ > 0, ∀ s t, e - δ < s → s < e → e < t → t < e + δ →
        (∀ u ∈ Icc s t, u ≠ e → ∃ D : PlaneDiagram n, D.IsProjectionOf (Φ u)) →
        ∃ (K : ℝ × ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hK : Link.IsLinkFamily K)
          (h₀ : K (0, 0) = Φ s) (h₁ : K (1, 1) = Φ t),
          (∀ w ∈ Icc (0 : ℝ) 1, ∀ v l θ, K (w, v) l θ = freeze (fun u l => Φ u l) e χ l
            ((s, s + (t - s) * w, Real.smoothTransition v), θ)) ∧
          (∀ w ∈ Icc (0 : ℝ) 1, s + (t - s) * w ≠ e → ∀ v,
            ∃ D : PlaneDiagram n, D.IsProjectionOf (K (w, v))) ∧
          (∀ D : PlaneDiagram n, D.IsProjectionOf (Φ s) → ∃ H : PlaneDiagram n,
            H.IsProjectionOf (K (1, 0)) ∧ ∀ l θ, vertProj (Φ e l θ) ∉ ball x ρ →
              (H.IsOver l θ ↔ D.IsOver l θ)) ∧
          (∀ R, 2 * ρ ≤ R → ∀ w ∈ Icc (0 : ℝ) 1, ∀ l θ,
            (vertProj (K (w, 0) l θ) ∉ closedBall x R ∨ vertProj (Φ s l θ) ∉ closedBall x R) →
              K (w, 0) l θ = Φ s l θ) ∧
          (Link.Isotopy.alongTo hK h₀ h₁).IsIsotopic
            (Link.Isotopy.alongTo hΦ (rfl : Φ s = Φ s) (rfl : Φ t = Φ t)) := by
  obtain ⟨ρ₀, hρ₀, key⟩ := ComplementaryLemmas.MoveEvents.exists_frozenFamily hΦ he'
  refine ⟨ρ₀, hρ₀, fun ρ hρ hρle χ hχ => ?_⟩
  obtain ⟨δ, hδ, key⟩ := key ρ hρ hρle χ hχ
  refine ⟨δ, hδ, fun s t hs hse het ht hgen => ?_⟩
  obtain ⟨K, hK, hval, hregK, hover, hrest⟩ := key s t hs hse het ht hgen
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hleft : ∀ v, K (0, v) = Φ s := fun v => Link.ext fun l θ => by
    rw [hval 0 (left_mem_Icc.2 zero_le_one)]
    simp [freeze]
  have htop : ∀ w ∈ Icc (0 : ℝ) 1, K (w, 1) = Φ (s + (t - s) * w) := fun w hw =>
    Link.ext fun l θ => by rw [hval w hw, Real.smoothTransition.one, Diagram.freeze_one]
  refine ⟨K, hK, hleft 0, by rw [htop 1 h11, mul_one, add_sub_cancel], hval, hregK, hover, hrest,
    ?_⟩
  -- the diagonal is the motion
  let g : ℝ → ℝ × ℝ := fun r =>
    (Link.Isotopy.profile r, Link.Isotopy.profile (3 * r))
  refine Link.Isotopy.isIsotopic_of_paths hK (η := 1 / 9) (a := ((0 : ℝ), (0 : ℝ)))
    (b := ((1 : ℝ), (1 : ℝ))) (by norm_num)
    (w := fun r => ((0 : ℝ), (0 : ℝ)) + Link.Isotopy.profile r • (((1 : ℝ), (1 : ℝ)) - (0, 0)))
    (w' := g) (contDiff_const.add (Link.Isotopy.contDiff_profile.smul contDiff_const))
    (Link.Isotopy.contDiff_profile.prodMk
      (Link.Isotopy.contDiff_profile.comp (contDiff_const.mul contDiff_id)))
    (fun r hr => by simp [Link.Isotopy.profile_of_le (show r ≤ 1 / 3 by linarith)])
    (fun r hr => by
      simp [g, Link.Isotopy.profile_of_le (show r ≤ 1 / 3 by linarith),
        Link.Isotopy.profile_of_le (show 3 * r ≤ 1 / 3 by linarith)])
    (fun r hr => by simp [Link.Isotopy.profile_of_ge (show 2 / 3 ≤ r by linarith)])
    (fun r hr => by
      simp [g, Link.Isotopy.profile_of_ge (show 2 / 3 ≤ r by linarith),
        Link.Isotopy.profile_of_ge (show 2 / 3 ≤ 3 * r by linarith)])
    (fun r => Link.Isotopy.alongTo_apply hK _ _ r) (fun r => ?_)
  rw [Link.Isotopy.alongTo_apply]
  show Φ (s + Link.Isotopy.profile r • (t - s)) = K (g r)
  by_cases hr : r ≤ 1 / 3
  · rw [Link.Isotopy.profile_of_le hr, zero_smul, add_zero]
    simp only [g, Link.Isotopy.profile_of_le hr, hleft]
  · simp only [g, Link.Isotopy.profile_of_ge (show 2 / 3 ≤ 3 * r by linarith [not_le.1 hr])]
    rw [htop _ (Link.Isotopy.profile_mem_Icc r), smul_eq_mul, mul_comm]

end FurtherProofs.LasagnaBraid

end
