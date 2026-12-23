/-
The slid position of the α-curves of a right piece, with a witness.
-/
import Canon.Lemmas.FloerApplications.Signs.Tangency.Sublevels
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.BandSumWitness
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.CopyTransverse
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.SlidCurves
import Canon.Lemmas.FloerAnalysis.ISO.Segment

/-!
# The slid position

For a band path of neck bands off the fixed side, a finite set and the glued upper circles, the
band sums of small width and height are the glued lower circles of α-curves of the right piece,
which cross its β-circles, and a witness of the glued diagram still serves them.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.eventually_exists_slidPosition`: the slid position.
-/

open Set Filter Function HeegaardFloer Manifold3 FloerAnalysis BorderedFloer BorderedFloer.Gluing
open FloerAnalysis.Isotopy (IsBandFamily IsCircleWitness isCircleSystem_comp_exp
  isTransverse_comp_exp)
open FloerTheory.BorderedMoves (AlphaCurves BetaCurves)
open FloerTheory.BorderedUniqueness.Cap
open FloerTheory.BorderedUniqueness.Glue (fixedSide)
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W} {Q : Set (GluedSurface L H)}
  {G : Fin (L.genus + H.genus) → ℝ × ℝ → GluedSurface L H}

/-- The small copies of a middle circle cross the glued upper circles. -/
theorem eventually_crosses_copy (hG : IsNeckBands L H Q G) (j : Fin (L.genus + H.genus)) :
    ∀ᶠ η in 𝓝 (0 : ℝ), ∀ k σ θ, upperCircle L H (.inr k) (Circle.exp σ) = G j (θ, η) →
      signedArea (curveVelocity (upperCircle L H (.inr k) ∘ Circle.exp) σ)
        (curveVelocity (fun u => G j (u, η)) θ) ≠ 0 := by
  have : CompactSpace (GluedSurface L H) := (isOfType_gluedSurface L H).compactSpace
  have hup := upperCircle_spec L H
  have hlow := lowerCircle_spec L H
  have ht : Isotopy.IsTransverse (fun k => upperCircle L H k ∘ Circle.exp)
      fun l => lowerCircle L H (lowerIndex L H l) ∘ Circle.exp := by
    intro k l σ θ hmeet
    refine isTransverse_comp_exp (a := fun i => upperCircle L H (upperIndex L H i))
      (b := fun i => lowerCircle L H (lowerIndex L H i)) (fun i => hup.1 _) (fun i => hlow.1 _)
      (fun i i' u v he h0 => crosses L H _ _ v u he.symm ?_) ((upperIndex L H).symm k) l σ θ
      (by simpa using hmeet) |> fun h => by simpa using h
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h0 ⊢
    linarith
  have hcore := ht.of_range_eq
    (isCircleSystem_comp_exp (K := ∅) (fun l => hlow.1 (lowerIndex L H l))
      (fun _ _ h => hlow.2 ((lowerIndex L H).injective.ne h)) fun _ => disjoint_empty _)
    (FarFloer.Signs.isCircleSystem_core hG.bands)
    fun l => ⟨l, by rw [Circle.exp_surjective.range_comp]; exact hG.core l⟩
  refine eventually_all.2 fun k => ?_
  obtain ⟨hsm, hper, -, -⟩ := (hup.1 (.inr k)).comp_circleExp (by simp)
  exact eventually_transverse_copy (hG.bands.isBand j) hsm hper fun σ θ h =>
    hcore (.inr k) j σ θ h

/-- **The slid position**: small band sums are α-curves of the right piece, with the witness. -/
theorem eventually_exists_slidPosition (hQ : Q.Finite)
    (hwit : IsCircleWitness (range (gluedBased L H).w) Q (gluedBased L H).lower
      (gluedBased L H).upper)
    (hG : IsNeckBands L H Q G)
    {s j : Fin (L.genus + H.genus)}
    {ψ : ℝ × ℝ → GluedSurface L H} {u₀ w₀ δ : ℝ}
    (hψ : IsBandPath G (circleSet (gluedBased L H).upper) s j ψ u₀ w₀ δ)
    (hψK : Disjoint (pathRect ψ δ 1) (fixedSide L H ∪ Q))
    (hjfix : ∀ p : ℝ × ℝ, |p.2| < 1 → G j p ∉ fixedSide L H) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∃ (A : AlphaCurves H 1) (hx : A.Crosses (BetaCurves.self H)),
        IsBandSum G s j ψ u₀ w₀ ε η (slidLower A hx) ∧
        IsCircleWitness (range (gluedBased L H).w) Q (gluedBased L (Glue.alphaDiagram A hx)).lower
          (gluedBased L H).upper := by
  have : CompactSpace (GluedSurface L H) := (isOfType_gluedSurface L H).compactSpace
  filter_upwards [Ioo_mem_nhdsGT hψ.pos] with ε ⟨hε, hεδ⟩
  filter_upwards [Ioo_mem_nhdsGT hψ.pos,
    (eventually_crosses_copy hG j).filter_mono nhdsWithin_le_nhds] with η ⟨hη, hηδ⟩ hcopy
  obtain ⟨A, hα, hc⟩ := exists_slidCurves hG hψ hψK hjfix hε hεδ hη hηδ
  have hupper : circleSet (gluedBased L H).upper = circleSet (upperCircle L H) :=
    circleSet_comp _ (upperIndex L H)
  have hx : A.Crosses (BetaCurves.self H) :=
    crosses_slidCurves hG hψ hψK hjfix hε hεδ hη hηδ hupper.ge hcopy hα hc
  obtain ⟨g, hgc, hg0, hg1, hgb, hgd, hgs⟩ :=
    exists_strandWidth (η := η) hε (height_lt_one hψ hηδ)
  have hfix := eqOn_detourMap (η := η) hG hψ hψK hε hεδ
  have hoff := mapsTo_detourMap hG hψ hψK hjfix hε hεδ hη hηδ
  have hrange : ∀ k, range (slidLower A hx k) =
      detourMap G s j ψ u₀ w₀ δ ε η '' range fun u => G k (u, 0) := fun k => by
    rw [hG.core k]
    exact image_lowerCircle hfix hoff hα hc _
  have hsum : IsBandSum G s j ψ u₀ w₀ ε η (slidLower A hx) :=
    { pos := ⟨hε, hη⟩
      isSmoothEmbedding := fun k => (lowerCircle_spec L (Glue.alphaDiagram A hx)).1 _
      disjointCircles := fun k l h => (lowerCircle_spec L (Glue.alphaDiagram A hx)).2
        ((lowerIndex L H).injective.ne h)
      range_other := fun k hk => (hrange k).trans (image_detourMap_other hG.bands hψ hε hεδ hk)
      range_slid := ⟨g, hgc, hg0, hg1, hgb, hgd,
        (hrange s).trans (image_detourMap_slid hG.bands hψ hε hεδ hη hηδ hgs)⟩ }
  refine ⟨A, hx, hsum, ?_⟩
  have hw : range (gluedBased L H).w ∪ Q ⊆ insert (gluedBasepoint L H) Q :=
    union_subset (range_subset_iff.2 fun _ => mem_insert _ _) (subset_insert _ _)
  exact hsum.isCircleWitness (a := (gluedBased L H).lower) hψ hεδ hηδ (finite_range _) hQ
    ⟨hG.bands.isBand, hG.bands.eq_of_apply_eq, fun k p hp h => hG.bands.notMem k p hp (hw h)⟩
    (fun k => (hG.core k).symm) hwit
    (disjoint_left.2 fun p hp hpr => disjoint_left.1 hψK hpr
      (hp.imp (fun h => Glue.range_w_subset_fixedSide h) id))

end FloerTheory.BorderedUniqueness.Lower

end
