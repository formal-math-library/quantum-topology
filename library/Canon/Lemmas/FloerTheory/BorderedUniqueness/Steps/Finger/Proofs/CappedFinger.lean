/-
Lemmas only: fingers and their pushes on both capped pieces of a glued diagram.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.Witness
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.Isotopy
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Finger.Proofs.Finger
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Finger.Pushed
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Proofs.CappedShifts
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Proofs.WaveShifts

/-!
# A finger on the capped pieces

At a small finger of the right piece across the glued lower circles the waves are on each capped
piece a birth, also where the tangency is on the arc that the cap leaves out, and small pushes of
the first are nodes and copies of it on both pieces.

## Main results

* `FloerTheory.BorderedUniqueness.Finger.eventually_cappedFinger`: the data.
-/

open Set Function Filter Topology HeegaardFloer Manifold3 FloerAnalysis BorderedFloer
  BorderedFloer.Gluing
open FloerAnalysis.Isotopy (IsBandFamily IsCircleWitness bandCurve)
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles isDiagramFamily_lower)
open FarFloer.Signs (IsTangencyAt)
open FloerTheory.BorderedUniqueness.Glue FloerTheory.BorderedUniqueness.Cap
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedUniqueness.Finger

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}

/-- **A finger on both capped pieces.** -/
theorem eventually_cappedFinger {H : AnalyticBorderedDiagram W} {Q : Set (GluedSurface L H)}
    {G : Fin H.genus → ℝ × ℝ → GluedSurface L H} {a : ℝ} {i₀ : Fin H.genus} {u₀ : ℝ}
    {q : ℝ → ℝ} {ρ : ℝ} (hQ : Q.Finite) (hG : IsBandFamily (fixedSide L H ∪ Q) G)
    (hwit : IsCircleWitness (range (gluedBased L H).w) Q (gluedBased L H).lower
      (upperWith L H (bandCurve G 0)))
    (htan : IsTangencyAt G (fun _ u => a * Real.sin u)
      (fun i => (gluedBased L H).lower i ∘ Circle.exp) i₀ u₀ q ρ) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), IsRightNode L H Q (bandCurve G (-(c * a), 0)) →
      IsRightNode L H Q (bandCurve G (c * a, 0)) →
      (∀ i, ∃ (hX : IsDiagramFamily (cappedBased L H i) (bandCurve G (-(c * a), 0)))
        (hxX : CurveFamily.Crosses (cappedBased L H i).lower (bandCurve G (-(c * a), 0)))
        (hY : IsDiagramFamily (cappedBased L H i) (bandCurve G (c * a, 0)))
        (hxY : CurveFamily.Crosses (cappedBased L H i).lower (bandCurve G (c * a, 0)))
        (E : Type) (_ : Fintype E)
        (e : Slide.CoreGenerator hX hxX ⊕ (E ⊕ E) ≃ Slide.CoreGenerator hY hxY),
        IsFingerBirth (cappedBased L H i) G (-(c * a), 0) (c * a, 0) hX hY hxX hxY e) ∧
      ∃ ε : Fin 2 → ℝ, (∀ i, 0 < ε i) ∧ ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        IsRightNode L H Q (bandCurve (tiltedBands G (-(c * a))) (t, 0)) ∧
        ∀ i, ∃ (hd₀ : IsDiagramFamily (cappedBased L H i)
            (bandCurve (tiltedBands G (-(c * a))) 0))
          (hx₀ : CurveFamily.Crosses (cappedBased L H i).lower
            (bandCurve (tiltedBands G (-(c * a))) 0))
          (hd : ∀ k : Fin 2, IsDiagramFamily (cappedBased L H i)
            (bandCurve (tiltedBands G (-(c * a))) (![t, 0] k, 0)))
          (hx : ∀ k : Fin 2, CurveFamily.Crosses (cappedBased L H i).lower
            (bandCurve (tiltedBands G (-(c * a))) (![t, 0] k, 0)))
          (e : ∀ k, (withCircles (isDiagramFamily_lower (cappedBased L H i)) hd₀ hx₀).Generator ≃
            (withCircles (isDiagramFamily_lower (cappedBased L H i)) (hd k) (hx k)).Generator),
          IsWaveShifts (cappedBased L H i) (tiltedBands G (-(c * a))) Q (fun _ => univ) (ε i)
            ![t, 0] e := by
  classical
  have hK : ∀ i, range (cappedBased L H i).w ∪ Q ⊆ fixedSide L H ∪ Q := fun i =>
    union_subset_union_left _ fun p hp => by
      obtain ⟨_, rfl⟩ := hp
      exact gluedBasepoint_mem_fixedSide
  have hband : ∀ {G' : Fin H.genus → ℝ × ℝ → GluedSurface L H},
      IsBandFamily (fixedSide L H ∪ Q) G' → ∀ i,
      IsBandFamily (range (cappedBased L H i).w ∪ Q) G' := fun hG' i =>
    ⟨hG'.isBand, hG'.eq_of_apply_eq, fun j p hp h => hG'.notMem j p hp (hK i h)⟩
  have hsmall : ∀ᶠ c in 𝓝[>] (0 : ℝ), |c * a| ≤ 1 / 2 :=
    nhdsWithin_le_nhds ((Continuous.tendsto' (f := fun c : ℝ => |c * a|) (by fun_prop) 0 0
      (by simp)).eventually_le_const (by norm_num))
  by_cases hnode : ∃ v : ℝ × ℝ, |v.1| + |v.2| < 1 ∧ IsRightNode L H Q (bandCurve G v)
  swap
  · filter_upwards [hsmall] with c hc h₁
    exact absurd ⟨_, show |-(c * a)| + |(0 : ℝ)| < 1 by rw [abs_neg, abs_zero]; linarith, h₁⟩ hnode
  obtain ⟨v, hv, hnode⟩ := hnode
  have hs₀ := hG.isCircleSystem_waveGraph (show |(0 : ℝ × ℝ).1| + |(0 : ℝ × ℝ).2| < 1 by simp)
  have hdis : Pairwise fun j k => Disjoint (range (bandCurve G 0 j)) (range (bandCurve G 0 k)) :=
    fun j k hjk => by
      simp only [bandCurve, Manifold.range_circleDescent (hs₀.periodic _)]
      exact hs₀.disjoint hjk
  have hcore : ∀ i, IsDiagramFamily (cappedBased L H i) (bandCurve G 0) ∧
      IsCircleWitness (range (cappedBased L H i).w) Q (cappedBased L H i).lower
        (bandCurve G 0) := fun i => by
    refine ⟨(capped_of_node hnode i).1.move
      ((finite_range (cappedBased L H i).w).union hQ).isClosed subset_union_left
      ((hband hG i).isSmoothCircleIsotopy_bandCurve hv (by simp))
      hs₀.isSmoothEmbedding_circleDescent hdis, isCircleWitness_of_subfamilies hwit
        (fun k l hkl => (cappedBased L H i).lower_disjoint hkl) hdis ?_ ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact ⟨pieceLower L H i (.inr k), congrArg range (lower_pieceLower L H i k)⟩
    · rintro _ ⟨j, rfl⟩
      refine ⟨(upperIndex L H).symm (.inr j), ?_⟩
      show range (Sum.elim _ (bandCurve G 0) (upperIndex L H _)) = _
      rw [Equiv.apply_symm_apply]
      rfl
  have hbirth : ∀ i, _ := fun i => eventually_isFingerBirth (D := cappedBased L H i)
    (α := (gluedBased L H).lower) (ι := fun k => pieceLower L H i (.inr k))
    (fun j => ((gluedBased L H).lower_isSmoothEmbedding j).isEmbedding.continuous)
    (gluedBased L H).lower_disjoint (fun k => lower_pieceLower L H i k) (hcore i).1 hQ (hcore i).2
    (hband hG i) htan
  filter_upwards [eventually_all.2 hbirth, hsmall] with c hc hca h₁ h₂
  refine ⟨fun i => ⟨(capped_of_node h₁ i).1, (capped_of_node h₁ i).2.1, (capped_of_node h₂ i).1,
    (capped_of_node h₂ i).2.1, (hc i _ _ _ _).2.2⟩, ?_⟩
  have hband' := isBandFamily_tiltedBands hG (s := -(c * a)) (by rwa [abs_neg])
  have h₀ : IsRightNode L H Q (bandCurve (tiltedBands G (-(c * a))) 0) :=
    (bandCurve_tiltedBands_zero G _).symm ▸ h₁
  obtain ⟨τ, hτ, ε, hε, hwave⟩ := exists_cappedShifts (ι := Fin 2) hQ hband' h₀ fun j u hu h => by
    rw [tiltedBands_of_sin_eq_zero G _ j hu] at h
    obtain ⟨k, z, hz⟩ := mem_iUnion.1 h
    obtain ⟨σ, rfl⟩ := Circle.exp_surjective z
    exact htan.ne_of_eq_zero j k σ u (by simp [hu]) hz
  refine ⟨ε, hε, ?_⟩
  filter_upwards [nhdsWithin_le_nhds ((continuous_abs.tendsto' (0 : ℝ) 0
    abs_zero).eventually_lt_const hτ)] with t ht
  obtain ⟨hnodes, hW⟩ := hwave ![t, 0] (Fin.forall_fin_two.2 ⟨ht, by simpa using hτ⟩)
  refine ⟨hnodes 0, fun i => ?_⟩
  obtain ⟨hd, hx, e, hW⟩ := hW i
  exact ⟨_, _, hd, hx, e, hW⟩

end FloerTheory.BorderedUniqueness.Finger

end
