/-
Lemmas only: the glued triple of two pushed waves on each side is admissible.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.WaveTriple
import Canon.Lemmas.FloerApplications.Signs.Tangency.Sublevels
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.WaveTop

/-!
# Triples of pushed waves

Bands of both sides, each sheared so that its first wave is the middle line and its second a wave
of one common slope, make two pushed families with any slopes two waves of one family of bands.
So with a witness of the first family the triple with the lower circles is admissible.

## Main results

* `FloerTheory.BorderedUniqueness.isAdmissible_pushedWaves`: the triple.
-/

open Set Function HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
open Manifold3 (circleSet)
open FloerAnalysis.Isotopy (IsBandFamily bandCurve IsCircleWitness wave waveGraph)
open FarFloer.Based.Isotopy (IsDiagramFamily withTriple isDiagramFamily_lower)
open FloerTheory.BorderedUniqueness.Cap FloerTheory.BorderedUniqueness.Glue
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.BorderedUniqueness

section Shear

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {n : Type*}
  {K : Set S} {G : n → ℝ × ℝ → S}

/-- Bands in which one wave is the middle line and another the wave of slope `1 / 4`. -/
private theorem exists_shearedBands (hG : IsBandFamily K G) {v v' ρ : ℝ}
    (hρ : ρ ≤ 1) (hvv : |v| + 4 * |v' - v| ≤ ρ) (hne : v ≠ v') :
    ∃ G' : n → ℝ × ℝ → S, IsBandFamily K G' ∧
      (∀ i p, |Prod.snd p| < 1 → ∃ q : ℝ × ℝ, |q.2| < ρ ∧ G' i p = G i q) ∧
      bandCurve G' ((0 : ℝ), 0) = bandCurve G (v, 0) ∧
      bandCurve G' ((1 / 4 : ℝ), 0) = bandCurve G (v', 0) := by
  have hlow : ∀ (u : ℝ) {y : ℝ}, |y| < 1 → |v * Real.sin u + 4 * (v' - v) * y| < ρ :=
    fun u y hy => by
      have h1 : |v * Real.sin u| ≤ |v| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg v) (Real.abs_sin_le_one u)
      have h2 : |4 * (v' - v) * y| < 4 * |v' - v| := by
        rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
        exact (mul_lt_iff_lt_one_right (by
          have := abs_pos.2 (sub_ne_zero.2 hne.symm); positivity)).2 hy
      linarith [abs_add_le (v * Real.sin u) (4 * (v' - v) * y)]
  refine ⟨fun i p => G i (p.1, v * Real.sin p.1 + 4 * (v' - v) * p.2),
    FarFloer.Signs.isBandFamily_shear hG (f := fun _ u => v * Real.sin u)
      (g := fun _ _ => 4 * (v' - v)) (fun _ => contDiff_const.mul Real.contDiff_sin)
      (fun _ => contDiff_const) (fun _ u => by simp [Real.sin_add_two_pi]) (fun _ _ => rfl)
      (fun _ _ => mul_ne_zero (by norm_num) (sub_ne_zero.2 hne.symm))
      fun _ u y hy => (hlow u hy).trans_le hρ,
    fun i p hp => ⟨_, hlow p.1 hp, rfl⟩, ?_, ?_⟩ <;>
  · refine funext fun i => congrArg Manifold.circleDescent (funext fun u => congrArg (G i)
      (Prod.ext rfl ?_))
    simp only [wave]
    ring

end Shear

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- **The triple of two pushed waves** with any small slopes is admissible with a witness of the
first family that the thinned bands miss. -/
theorem isAdmissible_pushedWaves {GB : Fin L.genus → ℝ × ℝ → GluedSurface L H}
    (hGL : IsLeftBands L H GB) {G : Fin H.genus → ℝ × ℝ → GluedSurface L H}
    {Qw : Set (GluedSurface L H)} (hG : IsBandFamily (fixedSide L H ∪ Qw) G) {ρ : ℝ} (hρ : ρ ≤ 1)
    (hGQ : ∀ l (p : ℝ × ℝ), |p.2| < ρ → GB l p ∉ Qw) {v v' s s' : ℝ}
    (hv : |v| + 4 * |v' - v| ≤ ρ) (hne : v ≠ v') (hs : |s| + 4 * |s' - s| ≤ 1) (hne' : s ≠ s')
    {hd : IsDiagramFamily (gluedBased L H) (pushedWith L H GB v (bandCurve G (s, 0)))}
    {hd' : IsDiagramFamily (gluedBased L H) (pushedWith L H GB v' (bandCurve G (s', 0)))}
    {hx : CurveFamily.Crosses (gluedBased L H).lower
      (pushedWith L H GB v (bandCurve G (s, 0)))}
    {hx' : CurveFamily.Crosses (gluedBased L H).lower
      (pushedWith L H GB v' (bandCurve G (s', 0)))}
    {hxx : CurveFamily.Crosses (pushedWith L H GB v (bandCurve G (s, 0)))
      (pushedWith L H GB v' (bandCurve G (s', 0)))}
    {h3 : circleSet (gluedBased L H).lower ∩
      circleSet (pushedWith L H GB v (bandCurve G (s, 0))) ∩
      circleSet (pushedWith L H GB v' (bandCurve G (s', 0))) = ∅}
    (hwit : IsCircleWitness (range (gluedBased L H).w) Qw (gluedBased L H).lower
      (pushedWith L H GB v (bandCurve G (s, 0)))) :
    (withTriple (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3).IsAdmissible := by
  obtain ⟨Gl, hl, hlq, hl0, hl1⟩ := exists_shearedBands hGL.bands hρ hv hne
  obtain ⟨Gr, hr, -, hr0, hr1⟩ := exists_shearedBands hG le_rfl hs hne'
  set GG : Fin (gluedBased L H).d → ℝ × ℝ → GluedSurface L H :=
    fun k => Sum.elim Gl Gr (upperIndex L H k)
  have hp := isBandFamily_pushed hl
    ⟨hr.isBand, hr.eq_of_apply_eq, fun i p hp h => hr.notMem i p hp (Or.inl h)⟩
  have hbands : IsBandFamily (range (gluedBased L H).w ∪ Qw) GG := by
    refine ⟨hp.isBand, hp.eq_of_apply_eq, fun k p hp' hm => ?_⟩
    rcases hm with hm | hm
    · exact hp.notMem k p hp' hm
    · rcases hk : upperIndex L H k with l | j <;>
        simp only [GG, hk, Sum.elim_inl, Sum.elim_inr] at hm
      · obtain ⟨q, hq, he⟩ := hlq l p hp'
        exact hGQ l q hq (he ▸ hm)
      · exact hr.notMem j p hp' (Or.inr hm)
  have hcurve : ∀ {t t₁ t₂ : ℝ}, bandCurve Gl (t, 0) = bandCurve GB (t₁, 0) →
      bandCurve Gr (t, 0) = bandCurve G (t₂, 0) →
      pushedWith L H GB t₁ (bandCurve G (t₂, 0)) = bandCurve GG (t, 0) := fun h1 h2 => by
    funext k
    show Sum.elim _ _ (upperIndex L H k) = Manifold.circleDescent fun u => GG k (u, wave (_, 0) u)
    simp only [GG]
    rw [← h1, ← h2]
    rcases upperIndex L H k with l | j <;> rfl
  revert hwit
  revert h3
  revert hd hd' hx hx' hxx
  rw [hcurve hl0 hr0, hcurve hl1 hr1]
  intro hd hd' hx hx' hxx h3 hwit
  exact FarFloer.Based.Isotopy.isAdmissible_waveTriple (D := gluedBased L H) hbands (by norm_num)
    (isDiagramFamily_lower (gluedBased L H)) hd hd' hx hxx hx' h3 hwit

end FloerTheory.BorderedUniqueness

end
