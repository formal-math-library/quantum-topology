/-
Maps that carry the closed sides before and after a bend to each other.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Steps.Proofs.SideFunctor
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.BendPush
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.StageVertex
import Canon.Lemmas.FurtherProofs.FloerNaturality.Bumps.Proofs.BendPairs

/-!
# The closed sides before and after a bend

A bend changes a side in a ball only. Its closure before the bend goes continuously to the closure
afterwards, and back, by maps that move points in the ball only and keep them there.

## Main result

* `FurtherProofs.FloerNaturality.exists_isBallMap`: the two maps.
-/

noncomputable section

open Set Metric Canon FloerAnalysis FurtherTheory.FloerNaturality

namespace FurtherProofs.FloerNaturality

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X : BasedThreeManifold} {V W : BasedSide X} {ψ : OpenPartialHomeomorph X.carrier E3}

/-- The closed sides before and after a bend go to each other by maps that move points in a ball of
the chart only. -/
theorem exists_isBallMap (hψ : IsBendIn ψ V.carrier W.carrier) {r : ℝ} (hr : 128 < r)
    (hr' : closedBall 0 r ⊆ ψ.target) : ∃ p q : X.carrier → X.carrier,
      IsBallMap p (closure V.carrier) (closure W.carrier) (ψ.symm '' ball 0 r) ∧
        IsBallMap q (closure W.carrier) (closure V.carrier) (ψ.symm '' ball 0 r) := by
  have hO : IsOpen (ψ.symm '' ball 0 r) :=
    ψ.isOpen_image_symm_of_subset_target isOpen_ball (ball_subset_closedBall.trans hr')
  -- the chart cut down to the ball misses the complement of the ball
  have h : MOV.IsBendChart (M := X.toClosed) (ψ.symm '' ball 0 r)ᶜ V.carrier W.carrier
      (ψ.restrOpen _ hO) := by
    have h₀ : MOV.IsBendChart (M := X.toClosed) ∅ V.carrier W.carrier ψ :=
      ⟨hψ.mem_maximalAtlas, hψ.closedBall_subset, hψ.mem_iff, hψ.mem_iff_of_notMem,
        disjoint_empty _⟩
    obtain ⟨h1, h2, h3, h4, -⟩ := h₀.restrOpen hO (image_mono (closedBall_subset_ball hr))
    exact ⟨h1, h2, h3, h4, disjoint_compl_right_iff_subset.2 inter_subset_right⟩
  obtain ⟨p, hp, hpm, hps, hpO⟩ := h.exists_pushDown
  obtain ⟨q, hq, hqm, hqs, hqO⟩ := h.exists_pullDown
  exact ⟨p, q,
    ⟨hp, hpm, fun x hx => hps x fun hx' => hx hx'.2,
      fun x hx => not_not.1 fun hx' => hpO x hx.1 hx' hx.2⟩,
    ⟨hq, hqm, fun x hx => hqs x fun hx' => hx hx'.2,
      fun x hx => not_not.1 fun hx' => hqO x hx.1 hx' hx.2⟩⟩

end FurtherProofs.FloerNaturality

end
