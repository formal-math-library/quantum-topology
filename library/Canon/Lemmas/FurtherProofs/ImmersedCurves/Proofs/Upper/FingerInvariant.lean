/-
Lemmas only: unit cycles do not see small fingers.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Finger.Proofs.CappedFinger
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Upper.TranslateInvariant

/-!
# Fingers

The push of the wave before a small finger is a copy of it, and the finger is a birth on both
capped pieces.  So there are steps from the push through that wave to the wave after the finger,
a translate and a birth, and back, a death and a translate.

These are lemmas of `Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.FingerInvariant`,
over fewer files.

## Main results

* `FloerTheory.BorderedUniqueness.isFingerInvariant_hasUnitCycle`: fingers.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
open Manifold3 (circleSet)
open FloerAnalysis.Isotopy (IsBandFamily bandCurve wave topPoint)
open FarFloer.Based hiding MultiDiagram
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles withTriple isDiagramFamily_lower)
open FloerTheory.BorderedUniqueness.Cap FloerTheory.BorderedUniqueness.Glue
open FloerTheory.BorderedUniqueness.Slide (NodeGenerator Partners Pairs)
open FloerTheory.BorderedUniqueness.Finger (tiltedBands)
open FloerTheory.BorderedUniqueness

noncomputable section

namespace FurtherProofs.ImmersedCurves

namespace FloerTheory.BorderedUniqueness

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W} {Q : Set (GluedSurface L H)}
  {G : Fin H.genus → ℝ × ℝ → GluedSurface L H}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- Two small waves make admissible triples on both capped pieces. -/
private theorem exists_waveTriples (hG : IsBandFamily (fixedSide L H ∪ Q) G)
    (hoff : ∀ i u, Real.sin u = 0 → G i (u, 0) ∉ circleSet (gluedBased L H).lower) {s s' : ℝ}
    (hs : |s| + 4 * |s' - s| < 1 / 2) (hne : s ≠ s')
    (h : IsRightNode L H Q (bandCurve G (s, 0))) (h' : IsRightNode L H Q (bandCurve G (s', 0))) :
    ∃ (hxx : CurveFamily.Crosses (S := (gluedBased L H).Surface) (bandCurve G (s, 0))
        (bandCurve G (s', 0)))
      (h3 : ∀ i, circleSet (cappedBased L H i).lower ∩ circleSet (bandCurve G (s, 0)) ∩
        circleSet (bandCurve G (s', 0)) = ∅),
      ∀ i, (withTriple (isDiagramFamily_lower (cappedBased L H i)) (capped_of_node h i).1
        (capped_of_node h' i).1 (capped_of_node h i).2.1 hxx (capped_of_node h' i).2.1
        (h3 i)).IsAdmissible := by
  have hs' : |s'| < 1 := by
    have := abs_add_le s (s' - s)
    rw [add_sub_cancel] at this
    linarith [abs_nonneg (s' - s)]
  have hv : |((s, 0) : ℝ × ℝ).1| + |((s, 0) : ℝ × ℝ).2| < 1 := by
    simpa using (show |s| < 1 by linarith [abs_nonneg (s' - s)])
  have hv' : |((s', 0) : ℝ × ℝ).1| + |((s', 0) : ℝ × ℝ).2| < 1 := by simpa using hs'
  have hband : ∀ i, IsBandFamily (range (cappedBased L H i).w ∪ Q) G := fun i =>
    ⟨hG.isBand, hG.eq_of_apply_eq, fun j p hp hm => hG.notMem j p hp <| hm.imp_left <| by
      rintro ⟨k, hk⟩
      exact (hk : gluedBasepoint L H = _) ▸ gluedBasepoint_mem_fixedSide⟩
  refine ⟨fun i j x y e => (hG.isTransverse_waveGraph hv hv' fun he =>
      hne (congrArg Prod.fst he)).velocity_circleDescent (hG.isCircleSystem_waveGraph hv)
        (hG.isCircleSystem_waveGraph hv') i j x y e,
    fun i => FarFloer.Based.Isotopy.inter_waves_eq_empty hG hv hv' fun j u hu hm => ?_,
    fun i => FarFloer.Based.Isotopy.isAdmissible_waveTriple (v := (s, 0)) (v' := (s', 0)) (hband i)
      (by simp only [sub_zero, abs_zero, add_zero]; linarith [abs_nonneg (s' - s)])
      (isDiagramFamily_lower _) _ _ _ _ _ _ (capped_of_node h i).2.2⟩
  have h0 : Real.sin u = 0 := (mul_eq_zero.1 (show (s - s') * Real.sin u = 0 by
    simpa [wave] using hu)).resolve_left (sub_ne_zero.2 hne)
  refine hoff j u h0 ?_
  obtain ⟨k, hk⟩ := mem_iUnion.1 hm
  rw [show ((u, (0 : ℝ)) : ℝ × ℝ) = (u, wave (s', 0) u) by simp [wave, h0]]
  exact mem_iUnion.2 ⟨_, (lower_pieceLower L H i k).symm ▸ hk⟩

variable {A : Type} [Fintype A] [DecidableEq A] {eL : A → L.Generator}
  {dA : Matrix A A (ZMod 2)}

/-- **Fingers.** -/
theorem isFingerInvariant_hasUnitCycle (hadm : L.IsAdmissible) (hN : IsNiceBordered L)
    (heL : Injective eL) (hsh : IsShielded L eL) (hA : dA * dA = 0)
    (hA' : IsIdemCompatible (chosenIdem L eL) (chosenIdem L eL) dA)
    (hsplit : ∀ {H : AnalyticBorderedDiagram W} {Q : Set (GluedSurface L H)}
      {a : Fin H.genus → Circle → GluedSurface L H} (h : IsRightNode L H Q a), Q.Finite →
      HasSplitCounts L h.diagram eL dA) :
    IsFingerInvariant L fun H => HasUnitCycle L H eL dA := by
  refine Finger.isFingerInvariant_of_pushed
    (isTranslateInvariant_hasUnitCycle hadm hN heL hsh hA hA' hsplit) ?_
  intro H Q G a i₀ u₀ q ρ hQ hG hwit W'
  have hoff : ∀ i u, Real.sin u = 0 → G i (u, 0) ∉ circleSet (gluedBased L H).lower :=
    fun i u hu hm => by
      obtain ⟨k, z, hz⟩ := mem_iUnion.1 hm
      obtain ⟨σ, rfl⟩ := Circle.exp_surjective z
      exact W'.ne_of_eq_zero i k σ u (by simp [hu]) hz
  filter_upwards [Finger.eventually_cappedFinger hQ hG hwit W', self_mem_nhdsWithin,
    nhdsWithin_le_nhds ((Continuous.tendsto' (f := fun c : ℝ => |c * a|) (by fun_prop) 0 0
      (by simp)).eventually_lt_const (show (0 : ℝ) < 1 / 20 by norm_num))]
    with c hc (hc0 : 0 < c) hca h₁ h₂
  have hca0 : c * a ≠ 0 :=
    mul_ne_zero hc0.ne' fun ha => by simpa [ha] using W'.birth
  obtain ⟨hb, ε, -, hpush⟩ := hc h₁ h₂
  choose hX hxX hY hxY E hE e hm using hb
  filter_upwards [hpush, self_mem_nhdsWithin, nhdsWithin_le_nhds ((continuous_abs.tendsto' (0 : ℝ)
    0 abs_zero).eventually_lt_const (show (0 : ℝ) < 1 / 20 by norm_num))]
    with t ⟨h, hsh'⟩ (ht : t ≠ 0) htlt
  refine ⟨h, ?_⟩
  have hG' := Finger.isBandFamily_tiltedBands hG (s := -(c * a)) (by rw [abs_neg]; linarith)
  choose hd₀ hx₀ hd hx e' hW using hsh'
  have hk : bandCurve G (-(c * a), 0) = bandCurve (tiltedBands G (-(c * a))) (![t, 0] 1, 0) :=
    (Finger.bandCurve_tiltedBands_zero G _).symm
  have hz : IsRightNode L H Q (bandCurve (tiltedBands G (-(c * a))) 0) :=
    (Finger.bandCurve_tiltedBands_zero G _).symm ▸ h₁
  have hne : (![t, 0] : Fin 2 → ℝ) 0 ≠ ![t, 0] 1 := ht
  obtain ⟨σ, hxx, h3, hadmσ, htri, hac⟩ :=
    exists_shiftData (h₀ := hz) (e := e') hW hne rfl hk h h₁
  obtain ⟨σ', hxx', h3', hadmσ', htri', hac'⟩ :=
    exists_shiftData (h₀ := hz) (e := e') hW hne.symm hk rfl h₁ h
  have hnec : -(c * a) ≠ c * a := fun he => hca0 (by linarith)
  have habs : |c * a - -(c * a)| ≤ 2 * |c * a| := by
    have h2 := abs_add_le (c * a) (c * a)
    rw [sub_neg_eq_add]
    linarith
  have hb1 : |-(c * a)| + 4 * |c * a - -(c * a)| < 1 / 2 := by rw [abs_neg]; linarith
  have hb2 : |c * a| + 4 * |-(c * a) - c * a| < 1 / 2 := by rw [abs_sub_comm]; linarith
  obtain ⟨hxxb, h3b, hadmb⟩ := exists_waveTriples hG hoff hb1 hnec h₁ h₂
  obtain ⟨hxxd, h3d, hadmd⟩ := exists_waveTriples hG hoff hb2 hnec.symm h₂ h₁
  have hpairs : HasPairUnits h₂
      (Pairs (h := h₂) fun i m => (e i (.inr (.inl m)), e i (.inr (.inr m)))) := by
    intro i A
    filter_upwards [(hm i).unitsPair A] with J hJ
    rintro z z' ⟨m, hz, hz'⟩
    rw [← Subtype.ext hz, ← Subtype.ext hz']
    exact hJ m
  have hnone : HasPairUnits h fun _ _ _ => False :=
    fun _ _ => Eventually.of_forall fun _ _ _ h => h.elim
  have hpass : ∀ {a a' : Fin H.genus → Circle → GluedSurface L H} (ha : IsRightNode L H Q a)
      (ha' : IsRightNode L H Q a'), IsStep L ha.diagram ha'.diagram eL dA univ →
      HasUnitCycle L ha.diagram eL dA → HasUnitCycle L ha'.diagram eL dA := fun ha ha' hs hu => by
    have := (gluedBased L ha.diagram).finite_generator
    have := finite_generators (H := ha.diagram)
    intro _ _ _
    exact HasUnitCycleWith.of_isStep hu hA hA' hs
  have hs1 : |t| + 4 * |(0 : ℝ) - t| < 1 / 2 := by rw [zero_sub, abs_neg]; linarith
  have hs2 : |(0 : ℝ)| + 4 * |t - 0| < 1 / 2 := by rw [sub_zero, abs_zero]; linarith
  refine ⟨hpass h h₂ ?_, hpass h₂ h ?_⟩
  · -- a translate and a birth
    intro _ _ _ _ _ _
    exact isStep_of_waves hadm hN heL hsh hQ hG' hG hs1 hb1 ht hnec hk rfl h h₁ h₂ hadmσ hadmb
      htri (R₂ := Partners (h := h₁) (h' := h₂) fun i g => e i (.inl g))
      (fun i Δ T hT J hJ hJlim Kf hK hKlim =>
        ((hm i).matched _ _).units Δ T hT J hJ hJlim Kf hK hKlim)
      hnone hpairs (hsplit _ hQ) (hsplit _ hQ)
      fun G₁ G₂ dR₀ dR₂ hG₁ hG₂ hR₀ hR₂ hc₁ hc₂ _ hcR hsq hsq₂ hcomm =>
        isMatrixEquivalence_of_birthCounts h h₁ h₂
          (θ := topPoint (tiltedBands G (-(c * a))) (![t, 0] 0, 0) (![t, 0] 1, 0)) σ hac e
          (fun i p => (hm i).acyclic _ p)
          hG₁ hG₂ hR₀ hR₂ hc₁ hc₂ hcR hsq hsq₂ hcomm
  · -- a death and a translate
    intro _ _ _ _ _ _
    exact isStep_of_waves hadm hN heL hsh hQ hG hG' hb2 hs2 hnec.symm ht.symm rfl hk h₂ h₁ h hadmd
      hadmσ' (R₁ := fun i y x => ∃ g, g.1 = x ∧ (e i (.inl g)).1 = y)
      (fun i Δ T hT J hJ hJlim Kf hK hKlim =>
        ((hm i).matched_death _ _).units Δ T hT J hJ hJlim Kf hK hKlim)
      htri' hpairs hnone (hsplit _ hQ) (hsplit _ hQ)
      fun G₁ G₂ dR₀ dR₂ hG₁ hG₂ hR₀ hR₂ hc₁ hc₂ hcR _ hsq hsq₂ hcomm =>
        isMatrixEquivalence_of_deathCounts h₂ h₁ h
          (θ' := topPoint (tiltedBands G (-(c * a))) (![t, 0] 1, 0) (![t, 0] 0, 0)) e
          (fun i p => (hm i).acyclic_death _ p) σ' hac'
          hG₁ hG₂ hR₀ hR₂ hc₁ hc₂ hcR hsq hsq₂ hcomm

end FloerTheory.BorderedUniqueness

end FurtherProofs.ImmersedCurves
