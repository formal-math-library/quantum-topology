/-
Lemmas only: unit cycles do not see small translates of the right circles.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Proofs.CappedShifts
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.WaveCounts
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Upper.WaveStep

/-!
# Translates

Small waves of bands of the right piece are joined by steps through a third one, in either order,
so unit cycles pass both ways between a node and its small translates.

These are lemmas of the file `TranslateInvariant` of
`Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs`, over fewer files.

## Main results

* `FloerTheory.BorderedUniqueness.exists_shiftData`: what a half step has on the capped pieces.
* `FloerTheory.BorderedUniqueness.isStep_of_shifts`: the step through a wave.
* `FloerTheory.BorderedUniqueness.isTranslateInvariant_hasUnitCycle`: translates.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
open Manifold3 (circleSet)
open FloerAnalysis.Isotopy (IsBandFamily bandCurve topPoint)
open FarFloer.Based hiding MultiDiagram
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles withTriple isDiagramFamily_lower)
open FloerTheory.BorderedUniqueness.Cap FloerTheory.BorderedUniqueness.Glue
open FloerTheory.BorderedUniqueness.Slide (NodeGenerator Partners)
open FloerTheory.BorderedUniqueness

noncomputable section

namespace FurtherProofs.ImmersedCurves

namespace FloerTheory.BorderedUniqueness

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W} {Q : Set (GluedSurface L H)}
  {G : Fin H.genus → ℝ × ℝ → GluedSurface L H} {A : Type} [Fintype A] [DecidableEq A]
  {eL : A → L.Generator} {dA : Matrix A A (ZMod 2)}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- **The data of a half step** between two waves of a family of shifts. -/
theorem exists_shiftData {ι : Type} {U : GluedSurface L H → Set (GluedSurface L H)}
    {ε : Fin 2 → ℝ} {b : ι → ℝ} {h₀ : IsRightNode L H Q (bandCurve G 0)}
    {hd : ∀ i k, IsDiagramFamily (cappedBased L H i) (bandCurve G (b k, 0))}
    {hx : ∀ i k, CurveFamily.Crosses (cappedBased L H i).lower (bandCurve G (b k, 0))}
    {e : ∀ i k, NodeGenerator h₀ i ≃
      (withCircles (isDiagramFamily_lower (cappedBased L H i)) (hd i k) (hx i k)).Generator}
    (hW : ∀ i, IsWaveShifts (cappedBased L H i) G Q U (ε i) b (e i)) {k l : ι} (hkl : b k ≠ b l)
    {a a' : Fin H.genus → Circle → GluedSurface L H} (hk : a = bandCurve G (b k, 0))
    (hl : a' = bandCurve G (b l, 0)) (ha : IsRightNode L H Q a) (ha' : IsRightNode L H Q a') :
    ∃ (σ : ∀ i, NodeGenerator ha i ≃ NodeGenerator ha' i)
      (hxx : CurveFamily.Crosses (S := (gluedBased L H).Surface) a a')
      (h3 : ∀ i, circleSet (cappedBased L H i).lower ∩ circleSet a ∩ circleSet a' = ∅),
      (∀ i, (withTriple (isDiagramFamily_lower (cappedBased L H i)) (capped_of_node ha i).1
        (capped_of_node ha' i).1 (capped_of_node ha i).2.1 hxx (capped_of_node ha' i).2.1
        (h3 i)).IsAdmissible) ∧
      HasTriangleUnits ha ha' hxx h3 (topPoint G (b k, 0) (b l, 0)) (Partners fun i => σ i) ∧
      ∀ i g, ¬ Relation.TransGen (fun x x' => x ≠ x' ∧ ∃ f,
        HS.IsTriangleDomain (S := (cappedBased L H i).Surface) (cappedBased L H i).lower a a' x.1
          (SymmetricProductSpace.mk (topPoint G (b k, 0) (b l, 0))) (σ i x').1 f ∧
        (∀ u ∈ range (cappedBased L H i).w, f u = 0) ∧
        ∀ u ∈ (univ \ (circleSet (cappedBased L H i).lower ∪ circleSet a)) \ circleSet a',
          0 ≤ f u) g g := by
  subst hk hl
  refine ⟨fun i => (e i k).symm.trans (e i l), ((hW 0).generic k l hkl).1,
    fun i => ((hW i).generic k l hkl).2, fun i => ((hW i).matched k l hkl _ _).1, ?_, ?_⟩
  · intro i Δ T hT J hJ hJlim Kf hK hKlim
    filter_upwards [((hW i).matched k l hkl _ _).2.units Δ T hT J hJ hJlim Kf hK hKlim] with n hn
    rintro z z' ⟨g, hg, hg'⟩
    exact hn z z' ⟨(e i k).symm g,
      (congrArg Subtype.val ((e i k).apply_symm_apply g)).trans hg, hg'⟩
  · intro i g hg
    refine (hW i).acyclic ((e i k).symm g) (Relation.TransGen.lift (e i k).symm (fun x x' hx =>
      ⟨fun he => hx.1 ((e i k).symm.injective he), ?_⟩) _ _ hg)
    obtain ⟨f, hf, hfw, hnn⟩ := hx.2
    exact ⟨k, l, _, f, by erw [Equiv.apply_symm_apply]; exact hf, hfw, hnn⟩

/-- **A step through a wave**: between two waves of a family of shifts. -/
theorem isStep_of_shifts (hadm : L.IsAdmissible) (hN : IsNiceBordered L) (heL : Injective eL)
    (hsh : IsShielded L eL) (hQ : Q.Finite) (hG : IsBandFamily (fixedSide L H ∪ Q) G)
    {ι : Type} {U : GluedSurface L H → Set (GluedSurface L H)} {ε : Fin 2 → ℝ} {b : ι → ℝ}
    {h₀ : IsRightNode L H Q (bandCurve G 0)}
    (hnodes : ∀ k, IsRightNode L H Q (bandCurve G (b k, 0)))
    {e : ∀ i k, NodeGenerator h₀ i ≃ NodeGenerator (hnodes k) i}
    (hW : ∀ i, IsWaveShifts (cappedBased L H i) G Q U (ε i) b (e i)) (k l m : ι)
    (hkl : b k ≠ b l) (hlm : b l ≠ b m) (hs : |b k| + 4 * |b l - b k| < 1 / 2)
    (hs' : |b l| + 4 * |b m - b l| < 1 / 2)
    (hsk : HasSplitCounts L (hnodes k).diagram eL dA)
    (hsm : HasSplitCounts L (hnodes m).diagram eL dA) :
    IsStep L (hnodes k).diagram (hnodes m).diagram eL dA univ := by
  obtain ⟨σ, hxx, h3, hadm₁, htri, hac⟩ :=
    exists_shiftData hW hkl rfl rfl (hnodes k) (hnodes l)
  obtain ⟨σ', hxx', h3', hadm₂, htri', hac'⟩ :=
    exists_shiftData hW hlm rfl rfl (hnodes l) (hnodes m)
  intro _ _ _ _ _ _
  exact isStep_of_waves hadm hN heL hsh hQ hG hG hs hs' hkl hlm rfl rfl (hnodes k) (hnodes l)
    (hnodes m) hadm₁ hadm₂ htri htri'
    (S₀ := fun _ _ _ => False) (S₂ := fun _ _ _ => False)
    (fun _ _ => Eventually.of_forall fun _ _ _ h => h.elim)
    (fun _ _ => Eventually.of_forall fun _ _ _ h => h.elim) hsk hsm
    fun G₁ G₂ dR₀ dR₂ hG₁ hG₂ hR₀ hR₂ hc₁ hc₂ _ hcR hsq hsq₂ hcomm =>
      isMatrixEquivalence_of_translateCounts (hnodes k) (hnodes l) (hnodes m) σ hac σ' hac'
        hG₁ hG₂ hR₀ hR₂ hc₁ hc₂ hcR hsq hsq₂ hcomm

/-- **Translates.** -/
theorem isTranslateInvariant_hasUnitCycle (hadm : L.IsAdmissible) (hN : IsNiceBordered L)
    (heL : Injective eL) (hsh : IsShielded L eL) (hA : dA * dA = 0)
    (hA' : IsIdemCompatible (chosenIdem L eL) (chosenIdem L eL) dA)
    (hsplit : ∀ {H : AnalyticBorderedDiagram W} {Q : Set (GluedSurface L H)}
      {a : Fin H.genus → Circle → GluedSurface L H} (h : IsRightNode L H Q a), Q.Finite →
      HasSplitCounts L h.diagram eL dA) :
    IsTranslateInvariant L fun H => HasUnitCycle L H eL dA := by
  intro H Q G hQ hG h₀ hoff
  obtain ⟨τ, hτ, ε, -, hwave⟩ := exists_cappedShifts (ι := Fin 3) hQ hG h₀ hoff
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((continuous_abs.tendsto' (0 : ℝ) 0
    abs_zero).eventually_lt_const (lt_min hτ (show (0 : ℝ) < 1 / 10 by norm_num)))]
    with c (hc : c ≠ 0) hct h
  obtain ⟨hcτ, hc1⟩ := lt_min_iff.1 hct
  have hhalf : |c / 2| = |c| / 2 := by rw [abs_div, abs_two]
  obtain ⟨hnodes, hW⟩ := hwave ![0, c / 2, c] fun k => by
    fin_cases k
    · simpa using hτ
    · show |c / 2| < τ
      linarith [abs_nonneg c]
    · exact hcτ
  choose hd hx e hW using hW
  have hstep := isStep_of_shifts (h₀ := h₀) (e := e) (U := fun _ => univ) (ε := ε) hadm hN heL
    hsh hQ hG hnodes hW (dA := dA)
  have hne : c / 2 ≠ c := fun he => hc (by linarith)
  have hne0 : c / 2 ≠ 0 := div_ne_zero hc two_ne_zero
  have hpass : ∀ {a a' : Fin H.genus → Circle → GluedSurface L H} (ha : IsRightNode L H Q a)
      (ha' : IsRightNode L H Q a'), IsStep L ha.diagram ha'.diagram eL dA univ →
      HasUnitCycle L ha.diagram eL dA → HasUnitCycle L ha'.diagram eL dA := fun ha ha' hs hu => by
    have := (gluedBased L ha.diagram).finite_generator
    have := finite_generators (H := ha.diagram)
    intro _ _ _
    exact HasUnitCycleWith.of_isStep hu hA hA' hs
  refine ⟨hpass (hnodes 0) (hnodes 2) (hstep 0 1 2 hne0.symm hne ?_ ?_ (hsplit _ hQ) (hsplit _ hQ)),
    hpass (hnodes 2) (hnodes 0) (hstep 2 1 0 hne.symm hne0 ?_ ?_ (hsplit _ hQ) (hsplit _ hQ))⟩
  · show |(0 : ℝ)| + 4 * |c / 2 - 0| < 1 / 2
    rw [abs_zero, sub_zero]; linarith
  · show |c / 2| + 4 * |c - c / 2| < 1 / 2
    rw [show c - c / 2 = c / 2 by ring]; linarith
  · show |c| + 4 * |c / 2 - c| < 1 / 2
    rw [show c / 2 - c = -(c / 2) by ring, abs_neg]; linarith
  · show |c / 2| + 4 * |0 - c / 2| < 1 / 2
    rw [zero_sub, abs_neg]; linarith

end FloerTheory.BorderedUniqueness

end FurtherProofs.ImmersedCurves
