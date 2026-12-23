/-
Lemmas only: unit cycles pass along thin slides.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Quotient.LeftPiece
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.SplitCounts
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Proofs.LeftMatrix
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.RangeInvariant
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Slide.Algebra
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Slide.Proofs.SlideCounts
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Slide.Pushed
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.LeftBands
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.PushedSplit
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.PushedStep
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.PushedThreshold
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.UpperMap
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Slide.ThinMiddle
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Upper.LeftPieceMoves
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Upper.WaveMaps

/-!
# Thin slides keep unit cycles

A thin slide is a step through the cores with the left circles pushed a little: first from small
waves of the cores, then to the thin family.  The slope of the left push is chosen last.

These are lemmas of `Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Slide.Proofs.Invariant`, over
fewer files.

## Main results

* `FloerTheory.BorderedUniqueness.inv_thin`: the invariance.
-/

open Set Function Filter Topology HeegaardFloer Manifold3 FloerAnalysis BorderedFloer
  BorderedFloer.Gluing BorderedFloer.CodeGluing
open BorderedFloer.AnalyticDiagramTest (torusCircle)
open FloerAnalysis.Isotopy (IsBandFamily bandCurve topPoint)
open FarFloer.Based.Isotopy (withTriple isDiagramFamily_lower)
open FloerTheory.BorderedUniqueness.Cap FloerTheory.BorderedUniqueness.Glue
open scoped Manifold ContDiff
open FloerTheory.BorderedUniqueness

noncomputable section

namespace FurtherProofs.ImmersedCurves

namespace FloerTheory.BorderedUniqueness

variable {m g : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}
  {L : AnalyticBorderedDiagram torusCircle.reverse} {N : TypeD (BorderedGenerators p₀ low up)}
  {hi : ∀ x, N.idem x = generatorIdem low x.1} {eL : BorderedGenerators p₀ low up → L.Generator}

/-- **Thin slides keep unit cycles** at a left piece. -/
theorem inv_thin (h₀ : IsLoopCode p₀ edge low P)
    (hup : ∀ d, ¬IsAlphaEnd p₀ d → up (edge d).1 = up d.1)
    (hδ : N.δ = typeDMatrix p₀ edge low up P) (hL : IsLeftPiece L N hi edge P eL) :
    IsThinSlideInvariant L fun H => HasUnitCycle L H eL (unitMatrix N.idem N.δ) := by
  classical
  refine Slide.isThinSlideInvariant_of_pushed (isRangeInvariant_hasUnitCycle eL _)
    (inv_translate h₀ hup hδ hL) ?_
  intro H Q K B G hQ hQK hG hBG hn₀ hoff harc hcor hthin
  cases B
  dsimp only at hBG
  subst hBG
  have : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩
  obtain ⟨GB, hGB⟩ := exists_leftBands L H
  obtain ⟨τ, hτ, U, hU, hUd, hmap⟩ := exists_upperMap hGB hL.admissible hL.nice
  have hfix : fixedSide L H ⊆ K := subset_union_left.trans hQK
  have hQsub : Q ⊆ K := subset_union_right.trans hQK
  have hGf : IsBandFamily (fixedSide L H) G :=
    ⟨hG.isBand, hG.eq_of_apply_eq, fun i p hp h => hG.notMem i p hp (Or.inl h)⟩
  -- thinner left bands miss the witness
  obtain ⟨ρ, hρ0, hρ1, hGQ⟩ : ∃ ρ > (0 : ℝ), ρ ≤ 1 ∧
      ∀ l (p : ℝ × ℝ), |p.2| < ρ → GB l p ∉ Q := by
    have hoffQ : ∀ l s, GB l (s, 0) ∉ Q := fun l s hs => by
      refine disjoint_left.1 hn₀.witness.1 (Or.inr hs)
        (Or.inr (mem_iUnion.2 ⟨(upperIndex L H).symm (Sum.inl l), ?_⟩))
      show GB l (s, 0) ∈ range (Sum.elim _ (bandCurve G 0) (upperIndex L H _))
      rw [Equiv.apply_symm_apply, Sum.elim_inl, ← hGB.core l, hGB.bands.range_bandCurve_zero]
      exact mem_range_self s
    choose τ' hτ' hmiss using fun l =>
      HS.exists_pos_forall_notMem (hGB.bands.isBand l) hQ.isClosed (hoffQ l)
    obtain ⟨r, ⟨hr1, hrl⟩, hr⟩ : ∃ r, (r ≤ 1 ∧ ∀ l, r ≤ τ' l) ∧ r ∈ Ioi (0 : ℝ) :=
      (((eventually_le_nhds one_pos).filter_mono nhdsWithin_le_nhds).and (eventually_all.2 fun l =>
        (eventually_le_nhds (hτ' l)).filter_mono nhdsWithin_le_nhds)
        |>.and (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact ⟨r, hr, hr1, fun l p hp => hmiss l _ _ (hp.trans_le (hrl l))⟩
  filter_upwards [Slide.eventually_slideCounts _ hQ hQK hG rfl hn₀ hoff harc hcor hthin,
    ((continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually_lt_const
      (show (0 : ℝ) < 1 / 10 by norm_num)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with c ⟨hn, hxx, h3, hev⟩ hc (hc0 : c ≠ 0)
  obtain ⟨ν, hν⟩ := hev.exists
  obtain ⟨η, Pη, hn', hxx', h3', R, R', Rp, hadm, hadm', htop, htri, htri', hpair, hpart⟩ :=
    hν.exists
  refine ⟨hn, ν, η, Pη, hn', fun hcyc => ?_⟩
  -- the slope of the middle
  have hnode := eventually_middle_node (Qw := Q) hGB hQ hU hUd
  obtain ⟨v, ⟨⟨hmid, hfwd⟩, hback⟩, hvb, hv0⟩ : ∃ v : ℝ, (_ ∧ _) ∧
      |v| < min (min τ (ρ / 10)) (ρ / 2 * η) ∧ v ∈ ({0}ᶜ : Set ℝ) :=
    ((((hnode.and (hL.isShielded.eventually_pushed_threshold hGB hQ hU hUd hn)).and
      (hL.isShielded.eventually_pushed_back_threshold hGB hQ hU hUd hn')).filter_mono
        nhdsWithin_le_nhds).and
      (((continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually_lt_const
        (lt_min (lt_min hτ (by positivity)) (mul_pos (half_pos hρ0) Pη.η_pos))).filter_mono
          nhdsWithin_le_nhds |>.and (eventually_mem_nhdsWithin (s := ({0}ᶜ : Set ℝ))))).exists
  have hvτ : |v| < τ := hvb.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hvρ : |v| < ρ / 10 := hvb.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hvη : |v| < ρ / 2 * η := hvb.trans_le (min_le_right _ _)
  have hv0' : v ≠ 0 := hv0
  have hτ0 : |(0 : ℝ)| < τ := by rwa [abs_zero]
  have hv2 : |v| < 1 / 2 := by linarith
  have h02 : |(0 : ℝ)| < 1 / 2 := by norm_num
  obtain ⟨hd₁, hx₁, hwit₁, -, -, hnum⟩ := hmid hn₀
  obtain ⟨hd₀, hx₀, hwit₀, -, -, -⟩ := hnode.self_of_nhds hn
  obtain ⟨hd₂, hx₂, -, -, -, -⟩ := hnode.self_of_nhds hn'
  -- the first map: waves
  have hX₁ := crosses_pushedWith hGB hn.system.notMem hn₀.system.notMem hxx
    (show |(0 : ℝ)| < 1 by norm_num) (show |v| < 1 by linarith) hv0'.symm
  have h3₁ := Slide.circleSet_inter_pushedThin hGB hn.system.notMem hn₀.system.notMem h3
    (show |(0 : ℝ)| < 1 by norm_num) (show |v| < 1 by linarith) hv0'.symm
  have hadm₁ : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd₀ hd₁ hx₀ hX₁ hx₁
      h3₁).IsAdmissible :=
    isAdmissible_pushedWaves hGB hG hρ1 hGQ (s := c) (s' := 0)
      (by rw [abs_zero, sub_zero]; linarith [abs_nonneg v]) hv0'.symm
      (by rw [zero_sub, abs_neg]; linarith) hc0 hwit₀
  have htp : SymmetricProductSpace.mk (topPoint G (c, 0) 0) ∈
      torus (range ∘ bandCurve G (c, 0)) ∩ torus (range ∘ bandCurve G 0) :=
    ⟨⟨_, fun k => (FloerAnalysis.Isotopy.topPoint_mem hG _ _ k).1, rfl⟩,
      ⟨_, fun k => (FloerAnalysis.Isotopy.topPoint_mem hG _ _ k).2, rfl⟩⟩
  have hmap₁ : ∀ eA eA', (∀ p, IsPushedPair L H U (eA p).1 (eL p.1.1).1 p.1.2.1.1) →
      (∀ p, IsPushedPair L H U (eA' p).1 (eL p.1.1).1 p.1.2.1.1) →
      HasUpperMap hn hn₀ hxx h3 hd₀ hx₀ hd₁ hx₁ (topPoint G (c, 0) 0) eL eA eA' :=
    fun eA eA' heA heA' => hmap 0 v hτ0 hvτ hv0'.symm (Or.inl rfl) hn hn₀ hxx h3 hd₀ hx₀ hd₁
      hx₁ hX₁ h3₁ hadm₁ hadm eL hL.injective eA eA' heA heA' _ htp
      (exists_middle_waves hGB hGf h02 hv2 (by linarith) (by norm_num) hv0'.symm hc0 hn hn₀ _ rfl)
      fun x p' f => hfwd hn₀ eA eA' heA heA' _ x p' f
  -- the second map: the thin family
  have hX₂ := crosses_pushedWith hGB hn₀.system.notMem hn'.system.notMem hxx'
    (show |v| < 1 by linarith) (show |(0 : ℝ)| < 1 by norm_num) hv0'
  have h3₂ := Slide.circleSet_inter_pushedThin hGB hn₀.system.notMem hn'.system.notMem h3'
    (show |v| < 1 by linarith) (show |(0 : ℝ)| < 1 by norm_num) hv0'
  have hadm₂ : (withTriple (isDiagramFamily_lower (gluedBased L H)) hd₁ hd₂ hx₁ hX₂ hx₂
      h3₂).IsAdmissible :=
    Slide.isAdmissible_pushedThin hGB hfix hQsub hρ1 hGQ Pη (by linarith) hv0'
      (by rw [zero_sub, abs_neg]; linarith) hwit₁
  have hmidpath := Slide.exists_middle_thin hGB hfix Pη (v := v) (v' := 0) (by linarith) hv0'
    (by rw [zero_sub, abs_neg]; nlinarith [Pη.η_pos]) hn₀ hn'
    (hd := hd₁) (hd' := hd₂) (hxx := hX₂) (hcxx := hxx')
    (hadm₂.pair (i := 1) (j := 2) (by decide))
    ((hadm' 0).pair (i := 1) (j := 2) (by decide))
  have hmap₂ := fun eA eA' (heA : ∀ p, IsPushedPair L H U (eA p).1 (eL p.1.1).1 p.1.2.1.1)
      (heA' : ∀ p, IsPushedPair L H U (eA' p).1 (eL p.1.1).1 p.1.2.1.1) =>
    hmap v 0 hvτ hτ0 hv0' (Or.inr rfl) hn₀ hn' hxx' h3' hd₁ hx₁ hd₂ hx₂ hX₂ h3₂
      hadm₂ hadm' eL hL.injective eA eA' heA heA' _ htop (hmidpath _)
      fun x p' f => hback hn₀ eA eA' heA heA' _ x p' f
  have hsplit : ∀ {a} (h : IsRightNode L H Q a),
      HasSplitCounts L h.diagram eL (unitMatrix N.idem N.δ) := fun h =>
    hL.hasSplitCounts h₀ hup hδ (isAdmissible_gluedDiagram h) (isAdmissible_cappedDiagram h)
  have hCsub : crossings L ⊆ L.alphaSet ∩ L.betaSet := fun p hp => ⟨hp.1.1, hp.2⟩
  have := (gluedBased L hn.diagram).finite_generator
  have := finite_generators (H := hn.diagram)
  have : Finite (MatchedGenerator L hn.diagram eL) := Finite.of_injective _ Subtype.val_injective
  intro _ _ _
  refine HasUnitCycleWith.of_isStep hcyc (unitMatrix_mul_self N) hL.isIdemCompatible
    (isStep_of_pushed hn hn₀ hn' hGB
      (fun p hp => ⟨(hU p (hCsub hp)).2.1, (hU p (hCsub hp)).2.2⟩) (hUd.mono hCsub)
      hxx h3 hxx' h3' hd₀ hx₀ hd₁ hx₁ hd₂ hx₂ hnum _ _
      (R₁ := R) (R₂ := R') (S₀ := fun _ _ _ => False) (S₂ := Rp) htri htri'
      (fun _ _ => Eventually.of_forall fun _ _ _ h => h.elim) hpair eL hL.injective _
      (hsplit hn) (hsplit hn') hmap₁ hmap₂ ?_)
  intro _ _ _ _ _ G₁ G₂ dR₀ dR₂ hG₁ hG₂ hR₀ hR₂ hc₁ hc₂ _ hcR hsq₀ hsq₂ hcomm
  obtain ⟨ι, _, _, σ, σ', one, acyclic, one', born, acyclic'⟩ :=
    hpart eL G₁ G₂ dR₂ hG₁ hG₂ hR₂ hc₁ hc₂ hcR
  exact isMatrixEquivalence_of_translate_birth hR₀ hR₂ hG₁ hG₂ hsq₀ hsq₂ hcomm σ one acyclic σ'
    one' born acyclic'

end FloerTheory.BorderedUniqueness

end FurtherProofs.ImmersedCurves
