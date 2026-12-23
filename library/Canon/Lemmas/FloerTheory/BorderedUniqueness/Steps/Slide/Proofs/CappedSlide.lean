/-
Lemmas only: pushed cores and thin families on both capped pieces of a glued diagram.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.Witness
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.Isotopy
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Proofs.WaveShifts
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Slide.Proofs.ThinSlide

/-!
# A thin slide on the capped pieces

For a frame of a thin slide of the right piece whose cores are the middle lines of bands off the
fixed side and a witness, the cores pushed by small sines and the thin families for small
parameters are nodes, on each capped piece the pushed cores are copies of the cores and the slide
is matched.

## Main results

* `FloerTheory.BorderedUniqueness.Slide.eventually_cappedSlide`: the data.
-/

open Set Function Filter Topology HeegaardFloer Manifold3 FloerAnalysis BorderedFloer
  BorderedFloer.Gluing
open FloerAnalysis.Isotopy (IsBandFamily bandCurve IsCircleWitness)
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles isDiagramFamily_lower)
open FarFloer.Signs (SlideFrame thinFamily IsThinParam thinCorners)
open FloerTheory.BorderedUniqueness.Glue FloerTheory.BorderedUniqueness.Cap
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedUniqueness.Slide

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}

/-- **A thin slide on both capped pieces.** -/
theorem eventually_cappedSlide {H : AnalyticBorderedDiagram W} {Q K : Set (GluedSurface L H)}
    (B : SlideFrame (GluedSurface L H) H.genus K) {G : Fin H.genus → ℝ × ℝ → GluedSurface L H}
    (hQ : Q.Finite) (hQK : fixedSide L H ∪ Q ⊆ K) (hG : IsBandFamily (fixedSide L H ∪ Q) G)
    (hBG : B.coreCurve = bandCurve G 0) (h₀ : IsRightNode L H Q (bandCurve G 0))
    (hoff : ∀ i u, Real.sin u = 0 → G i (u, 0) ∉ circleSet (gluedBased L H).lower)
    (harc : Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft)
      (circleSet (gluedBased L H).lower))
    (hcor : Disjoint (thinCorners B) (circleSet (gluedBased L H).lower))
    (hthin : ∀ ν η, IsThinParam B ν η → IsRightSystem L H (thinFamily B ν η) ∧
      IsCircleWitness (range (gluedBased L H).w) Q (gluedBased L H).lower
        (upperWith L H (thinFamily B ν η)))
    {U : GluedSurface L H → Set (GluedSurface L H)}
    (hU : ∀ p ∈ circleSet (gluedBased L H).lower ∩ circleSet (bandCurve G 0), U p ∈ 𝓝 p) :
    ∃ ε : Fin 2 → ℝ, (∀ i, 0 < ε i) ∧ ∀ᶠ c in 𝓝[≠] (0 : ℝ),
      IsRightNode L H Q (bandCurve G (c, 0)) ∧
      (∀ i, ∃ (hd₀ : IsDiagramFamily (cappedBased L H i) (bandCurve G 0))
          (hx₀ : CurveFamily.Crosses (cappedBased L H i).lower (bandCurve G 0))
          (hd : ∀ k : Fin 2, IsDiagramFamily (cappedBased L H i) (bandCurve G (![c, 0] k, 0)))
          (hx : ∀ k : Fin 2,
            CurveFamily.Crosses (cappedBased L H i).lower (bandCurve G (![c, 0] k, 0)))
          (e : ∀ k, (withCircles (isDiagramFamily_lower (cappedBased L H i)) hd₀ hx₀).Generator ≃
            (withCircles (isDiagramFamily_lower (cappedBased L H i)) (hd k) (hx k)).Generator),
          IsWaveShifts (cappedBased L H i) G Q U (ε i) ![c, 0] e) ∧
      ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ), IsThinParam B ν η ∧
        IsRightNode L H Q (thinFamily B ν η) ∧
        ∀ i, ∃ (hb : IsDiagramFamily (cappedBased L H i) B.coreCurve)
          (hab : CurveFamily.Crosses (cappedBased L H i).lower B.coreCurve)
          (hc : IsDiagramFamily (cappedBased L H i) (thinFamily B ν η))
          (hac : CurveFamily.Crosses (cappedBased L H i).lower (thinFamily B ν η))
          (hbc : CurveFamily.Crosses B.coreCurve (thinFamily B ν η))
          (h3 : circleSet (cappedBased L H i).lower ∩ circleSet B.coreCurve ∩
            circleSet (thinFamily B ν η) = ∅)
          (E : Type) (_ : Fintype E) (e : CoreGenerator hb hab ⊕ (E ⊕ E) ≃ CoreGenerator hc hac),
          IsThinMatched (D := cappedBased L H i) e
            (SymmetricProductSpace.mk (FarFloer.Signs.thinTop B ν η)) hbc h3 U := by
  classical
  have hsub : ∀ i, circleSet (cappedBased L H i).lower ⊆ circleSet (gluedBased L H).lower :=
    fun i => iUnion_subset fun k => by
      rw [← lower_pieceLower L H i k]
      exact subset_iUnion (fun j => range ((gluedBased L H).lower j)) _
  have hw : ∀ i, range (cappedBased L H i).w ⊆ fixedSide L H := fun i => by
    rintro _ ⟨_, rfl⟩
    exact gluedBasepoint_mem_fixedSide
  have hU' : ∀ i, ∀ p ∈ circleSet (cappedBased L H i).lower ∩ circleSet (bandCurve G 0),
      U p ∈ 𝓝 p := fun i p hp => hU p ⟨hsub i hp.1, hp.2⟩
  choose hd₀ hx₀ hwit using fun i => capped_of_node h₀ i
  choose τ hτ ε hε hwave using fun i => exists_waveShifts (ι := Fin 2) (hd₀ i) (hx₀ i) hQ (hwit i)
    ⟨hG.isBand, hG.eq_of_apply_eq, fun j q hq h =>
      hG.notMem j q hq (h.imp (fun h => hw i h) id)⟩
    (fun j u hu h => hoff j u hu (hsub i h)) (hU' i)
  have hmatched : ∀ i, ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ), IsThinParam B ν η ∧
      CurveFamily.Crosses (cappedBased L H i).lower (thinFamily B ν η) ∧
      ∀ hc : IsDiagramFamily (cappedBased L H i) (thinFamily B ν η),
        IsCircleWitness (range (cappedBased L H i).w) Q (cappedBased L H i).lower
          (thinFamily B ν η) →
        ∃ (hb : IsDiagramFamily (cappedBased L H i) B.coreCurve)
          (hab : CurveFamily.Crosses (cappedBased L H i).lower B.coreCurve)
          (hac : CurveFamily.Crosses (cappedBased L H i).lower (thinFamily B ν η))
          (hbc : CurveFamily.Crosses B.coreCurve (thinFamily B ν η))
          (h3 : circleSet (cappedBased L H i).lower ∩ circleSet B.coreCurve ∩
            circleSet (thinFamily B ν η) = ∅)
          (E : Type) (_ : Fintype E) (e : CoreGenerator hb hab ⊕ (E ⊕ E) ≃ CoreGenerator hc hac),
          IsThinMatched (D := cappedBased L H i) e
            (SymmetricProductSpace.mk (FarFloer.Signs.thinTop B ν η)) hbc h3 U := fun i => by
    filter_upwards [eventually_isThinMatched (D := cappedBased L H i) B
      ((hw i).trans (subset_union_left.trans hQK)) (subset_union_right.trans hQK)
      (hBG ▸ hd₀ i) (hBG ▸ hx₀ i) (hBG ▸ hwit i) (harc.mono_right (hsub i))
      (hcor.mono_right (hsub i)) (U := U) (hBG ▸ hU' i)] with ν hν
    filter_upwards [hν] with η ⟨P, hx, h⟩
    refine ⟨P, hx, fun hc hwc => ?_⟩
    obtain ⟨hac, hbc, h3, E, hE, e, hm⟩ := h hc hwc
    exact ⟨hBG ▸ hd₀ i, hBG ▸ hx₀ i, hac, hbc, h3, E, hE, e, hm⟩
  refine ⟨ε, hε, ?_⟩
  have hsmall : ∀ᶠ c in 𝓝[≠] (0 : ℝ), |c| < 1 ∧ ∀ i, |c| < τ i :=
    nhdsWithin_le_nhds <| (((continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually_lt_const
      one_pos).and (eventually_all.2 fun i =>
        (continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually_lt_const (hτ i)))
  filter_upwards [hsmall] with c ⟨hc1, hcτ⟩
  have hb : ∀ i, ∀ k : Fin 2, |(![c, 0] : Fin 2 → ℝ) k| < τ i := fun i => Fin.forall_fin_two.2
    ⟨hcτ i, by simpa using hτ i⟩
  choose hd hx e hW using fun i => hwave i ![c, 0] (hb i)
  have hv : |((c, 0) : ℝ × ℝ).1| + |((c, 0) : ℝ × ℝ).2| < 1 := by simpa using hc1
  have hs := hG.isCircleSystem_waveGraph hv
  have hiso := hG.isSmoothCircleIsotopy_bandCurve (v := 0) (by simp) hv
  have hsys : IsRightSystem L H (bandCurve G (c, 0)) :=
    h₀.system.move (FloerAnalysis.Isotopy.isSmoothCircleIsotopy_mono hiso subset_union_left)
      hs.isSmoothEmbedding_circleDescent (hd 0 0).disjoint
  refine ⟨h₀.move hQ hiso hs.isSmoothEmbedding_circleDescent (hd 0 0).disjoint
    (crossesLower_of_capped hsys.notMem fun i => hx i 0),
    fun i => ⟨hd₀ i, hx₀ i, hd i, hx i, e i, hW i⟩, ?_⟩
  filter_upwards [eventually_all.2 hmatched] with ν hν
  filter_upwards [eventually_all.2 hν] with η hη
  obtain ⟨hP, -, -⟩ := hη 0
  obtain ⟨hsys', hwit'⟩ := hthin ν η hP
  have hnode : IsRightNode L H Q (thinFamily B ν η) :=
    ⟨hsys', crossesLower_of_capped hsys'.notMem fun i => (hη i).2.1, hwit'⟩
  refine ⟨hP, hnode, fun i => ?_⟩
  obtain ⟨hdc, -, hwc⟩ := capped_of_node hnode i
  obtain ⟨hb, hab, hac, h⟩ := (hη i).2.2 hdc hwc
  exact ⟨hb, hab, hdc, hac, h⟩

end FloerTheory.BorderedUniqueness.Slide

end
