/-
A tangle with an arc that returns to its end disc has even sutured Khovanov rank.
-/
import Canon.Lemmas.FurtherTheory.TangleClosure.SeamDirection
import Canon.Lemmas.FurtherTheorems.BraidDetection.SeamCount
import Canon.Lemmas.FurtherTheorems.BraidDetection.TurnBound

/-!
# Returning arcs and the rank

If an arc of a tangle on `n` strands has both ends in one end disc, the components of the closure
turn fewer than `n` times about the annulus in total.  Then the part of annular degree `n` of the
sutured annular Khovanov homology has even rank.

## Main results

* `FurtherTheorems.BraidDetection.height_ends_ne`: a tangle of odd rank has no returning arc.
-/

open Set Knot KhovanovB Diagram FurtherTheory.TangleClosure FloerLinks.GrigsbyNi.Seam
  FloerLinks.GrigsbyNi.Braiding
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherTheorems.BraidDetection

variable {n c m : ℕ} {T : BalancedTangle n c} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
  {e : Fin m → ℝ → ℂ × ℝ}

/-- The height of the lift of a component changes by the same whole number over each period. -/
theorem exists_turns (he : IsTubeLift L e) :
    ∃ w : Fin m → ℤ, ∀ j t, (e j (t + 2 * π)).2 = (e j t).2 + w j := by
  have hc : ∀ j, Continuous fun t => (e j (t + 2 * π)).2 - (e j t).2 := fun j =>
    (continuous_snd.comp ((he.contDiff j).continuous.comp (continuous_id.add continuous_const))).sub
      (continuous_snd.comp (he.contDiff j).continuous)
  have hint : ∀ j t, (e j (t + 2 * π)).2 - (e j t).2 ∈ range ((↑) : ℤ → ℝ) := fun j t => by
    obtain ⟨-, k, hk⟩ := he.exists_add_period j t
    exact ⟨k, by rw [hk, add_sub_cancel_left]⟩
  choose w hw using fun j => hint j 0
  refine ⟨w, fun j t => ?_⟩
  have := isPreconnected_univ.constant_of_mapsTo
    Int.isClosedEmbedding_coe_real.isEmbedding.isInducing.isDiscrete_range (hc j).continuousOn
    (fun t _ => hint j t) (mem_univ t) (mem_univ 0)
  linarith [hw j]

/-- The height of the lift of a component is its angle, in turns. -/
theorem isAngle_height (he : IsTubeLift L e) (j : Fin m) :
    IsAngle (fun t => L j t 0) (fun t => L j t 1) fun t => 2 * π * (e j t).2 := by
  refine ⟨continuous_const.mul (continuous_snd.comp (he.contDiff j).continuous), fun t =>
    ⟨3 / 2 + (e j t).1.re / 2, ?_, ?_, ?_⟩⟩
  · have := (abs_le.1 ((Complex.abs_re_le_norm _).trans (he.norm_lt j t).le)).1
    linarith
  all_goals simp [he.apply_eq, closureMap]

/-- **A tangle of odd rank has no returning arc.**  If the points of a tangle on `n` strands, its
end discs glued, form a link with an annular diagram whose sutured annular homology has odd rank in
annular degree `n`, then every arc has its ends in different discs. -/
theorem height_ends_ne (h : L.carrier = closureMap '' T.carrier) {A : AnnularPD}
    {o : A.toPD.Orientation} (hA : A.IsDiagramOf o L) (F : Type*) [Field F]
    (hodd : ¬ Even (Module.finrank F (tangleSKh F n A))) (i : Fin n) :
    (T.arc i 0).2 ≠ (T.arc i 1).2 := by
  intro hi
  obtain ⟨K, P, hLK, hP, hpres⟩ := hA
  obtain ⟨e, he⟩ := exists_isTubeLift_of_subset h.le
  obtain ⟨w, hw⟩ := exists_turns he
  obtain ⟨σ, hσ⟩ := exists_increment_eq hLK
  have hK : K.IsAnnular := by
    obtain ⟨-, F, -, -, h1, hF⟩ := hLK
    exact h1 ▸ hF 1
  choose θ hθ using exists_isAngle hK
  have hθP : ∀ j, IsAngle (fun t => P j t 0) (fun t => P j t 1) (θ j) := fun j => by
    simpa [hP.1 j, vertProj] using hθ j
  refine hodd (even_finrank_of_sum_abs_lt hpres hθP (w := fun j => w (σ j)) (fun j => ?_) ?_ F)
  · rw [← hσ j _ _ (isAngle_height he (σ j)) (hθ j)]
    have := hw (σ j) 0
    rw [zero_add] at this
    rw [this]
    ring
  · rw [Equiv.sum_comp σ fun j => |w j|]
    have := sum_natAbs_lt h he hw hi
    zify at this
    simpa using this

end FurtherTheorems.BraidDetection

end
