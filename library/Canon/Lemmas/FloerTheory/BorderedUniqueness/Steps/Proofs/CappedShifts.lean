/-
Lemmas only: small waves of the right bands are nodes with copies on both capped pieces.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.Witness
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.Isotopy
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Proofs.WaveShifts

/-!
# Shifts on the capped pieces

When the cores of bands of the right piece are a node with the zeros of the sine off the glued
lower circles, every family of small waves consists of nodes, which are shifts of the cores by
waves on both capped pieces.

## Main results

* `FloerTheory.BorderedUniqueness.exists_cappedShifts`: the nodes and the copies.
-/

open Set Function Filter Topology HeegaardFloer Manifold3 FloerAnalysis BorderedFloer
  BorderedFloer.Gluing
open FloerAnalysis.Isotopy (IsBandFamily bandCurve)
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles isDiagramFamily_lower)
open FloerTheory.BorderedUniqueness.Glue FloerTheory.BorderedUniqueness.Cap
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

/-- **Small waves on both capped pieces.** -/
theorem exists_cappedShifts {ι : Type} {Q : Set (GluedSurface L H)}
    {G : Fin H.genus → ℝ × ℝ → GluedSurface L H} (hQ : Q.Finite)
    (hG : IsBandFamily (fixedSide L H ∪ Q) G) (h₀ : IsRightNode L H Q (bandCurve G 0))
    (hoff : ∀ i u, Real.sin u = 0 → G i (u, 0) ∉ circleSet (gluedBased L H).lower) :
    ∃ τ > 0, ∃ ε : Fin 2 → ℝ, (∀ i, 0 < ε i) ∧ ∀ b : ι → ℝ, (∀ k, |b k| < τ) →
      (∀ k, IsRightNode L H Q (bandCurve G (b k, 0))) ∧
      ∀ i, ∃ (hd : ∀ k, IsDiagramFamily (cappedBased L H i) (bandCurve G (b k, 0)))
        (hx : ∀ k, CurveFamily.Crosses (cappedBased L H i).lower (bandCurve G (b k, 0)))
        (e : ∀ k, (withCircles (isDiagramFamily_lower (cappedBased L H i)) (capped_of_node h₀ i).1
            (capped_of_node h₀ i).2.1).Generator ≃
          (withCircles (isDiagramFamily_lower (cappedBased L H i)) (hd k) (hx k)).Generator),
        IsWaveShifts (cappedBased L H i) G Q (fun _ => univ) (ε i) b e := by
  have hlow : ∀ i, circleSet (cappedBased L H i).lower ⊆ circleSet (gluedBased L H).lower :=
    fun i => iUnion_subset fun k => by
      rw [← lower_pieceLower L H i k]
      exact subset_iUnion (fun j => range ((gluedBased L H).lower j)) _
  have hband : ∀ i, IsBandFamily (range (cappedBased L H i).w ∪ Q) G := fun i =>
    ⟨hG.isBand, hG.eq_of_apply_eq, fun j p hp h => hG.notMem j p hp <| h.imp_left <| by
      rintro ⟨k, hk⟩
      exact (hk : gluedBasepoint L H = _) ▸ gluedBasepoint_mem_fixedSide⟩
  choose τ hτ ε hε hwave using fun i => exists_waveShifts (ι := ι) (capped_of_node h₀ i).1
    (capped_of_node h₀ i).2.1 hQ (capped_of_node h₀ i).2.2 (hband i)
    (fun j u hu hm => hoff j u hu (hlow i hm)) (U := fun _ => univ) fun _ _ => univ_mem
  refine ⟨min 1 (min (τ 0) (τ 1)), lt_min one_pos (lt_min (hτ 0) (hτ 1)), ε, hε, fun b hb => ?_⟩
  have hbτ : ∀ i k, |b k| < τ i := Fin.forall_fin_two.2
    ⟨fun k => (hb k).trans_le ((min_le_right _ _).trans (min_le_left _ _)),
      fun k => (hb k).trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  choose hd hx e hW using fun i => hwave i b (hbτ i)
  refine ⟨fun k => ?_, fun i => ⟨hd i, hx i, e i, hW i⟩⟩
  have hv : |((b k, 0) : ℝ × ℝ).1| + |((b k, 0) : ℝ × ℝ).2| < 1 := by
    simpa using (hb k).trans_le (min_le_left _ _)
  have hs := hG.isCircleSystem_waveGraph hv
  have hiso := hG.isSmoothCircleIsotopy_bandCurve (v := 0) (by simp) hv
  have hsys : IsRightSystem L H (bandCurve G (b k, 0)) :=
    h₀.system.move (FloerAnalysis.Isotopy.isSmoothCircleIsotopy_mono hiso subset_union_left)
      hs.isSmoothEmbedding_circleDescent (hd 0 k).disjoint
  exact h₀.move hQ hiso hs.isSmoothEmbedding_circleDescent (hd 0 k).disjoint
    (crossesLower_of_capped hsys.notMem fun i => hx i k)

end FloerTheory.BorderedUniqueness

end
