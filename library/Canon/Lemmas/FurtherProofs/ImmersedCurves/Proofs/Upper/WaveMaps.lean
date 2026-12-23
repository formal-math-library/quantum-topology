/-
Lemmas only: the maps of an upper step between waves of one family of bands.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.Middle
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.PushedThreshold
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.UpperMap
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.WaveMiddle
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.WaveTriples
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Slide.ThinMiddle

/-!
# Maps between waves

Between the waves of two small slopes of bands on the right, with the left circles not pushed at
one of them and pushed by a small slope at the other, there is the map of half an upper step in
either order: the glued triple is admissible, the complex structure serves as the middle path and
triangles into pairs over chord-free generators start over these.

These are lemmas of `Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.WaveMaps`, over
fewer files.

## Main results

* `FloerTheory.BorderedUniqueness.crosses_pushedWith`: crossings of pushed families.
* `FloerTheory.BorderedUniqueness.exists_waveMaps`: the maps.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
open Manifold3 (circleSet)
open FloerAnalysis.Isotopy (IsBandFamily bandCurve topPoint topPoint_mem)
open FarFloer.Based hiding MultiDiagram
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles withTriple isDiagramFamily_lower)
open FloerTheory.BorderedUniqueness.Cap FloerTheory.BorderedUniqueness.Glue
open FloerTheory.BorderedUniqueness

noncomputable section

namespace FurtherProofs.ImmersedCurves

namespace FloerTheory.BorderedUniqueness

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- **Pushed families cross** when the slopes differ and the right circles cross. -/
theorem crosses_pushedWith {B : Fin L.genus → ℝ × ℝ → GluedSurface L H} (hB : IsLeftBands L H B)
    {a a' : Fin H.genus → Circle → GluedSurface L H} (ha : Disjoint (fixedSide L H) (circleSet a))
    (ha' : Disjoint (fixedSide L H) (circleSet a'))
    (hxx : CurveFamily.Crosses (S := GluedSurface L H) a a') {v v' : ℝ} (hv : |v| < 1)
    (hv' : |v'| < 1) (hne : v ≠ v') :
    CurveFamily.Crosses (S := GluedSurface L H) (pushedWith L H B v a)
      (pushedWith L H B v' a') := by
  have hside : ∀ {t : ℝ}, |t| < 1 → ∀ l s, bandCurve B (t, 0) l s ∈ fixedSide L H := by
    intro t ht l s
    have hmem : bandCurve B (t, 0) l s ∈ range (bandCurve B (t, 0) l) := mem_range_self s
    rw [hB.bands.range_bandCurve] at hmem
    obtain ⟨u, hu⟩ := hmem
    rw [← hu]
    exact leftCore_subset_fixedSide (interior_subset (not_not.1 (hB.bands.notMem l _
      ((FloerAnalysis.Isotopy.abs_wave_le (t, 0) u).trans_lt (by simpa using ht)))))
  have h1 : ∀ {t : ℝ}, |t| < 1 → |((t, 0) : ℝ × ℝ).1| + |((t, 0) : ℝ × ℝ).2| < 1 := fun ht => by
    simpa using ht
  intro i j s t
  show Sum.elim _ a (upperIndex L H i) s = Sum.elim _ a' (upperIndex L H j) t →
    (starRingEnd ℂ (velocity (Sum.elim _ a (upperIndex L H i)) s) *
      velocity (Sum.elim _ a' (upperIndex L H j)) t).im ≠ 0
  rcases upperIndex L H i with l | k <;> rcases upperIndex L H j with l' | k'
  · exact (hB.bands.isTransverse_waveGraph (h1 hv) (h1 hv') fun e =>
      hne (congrArg Prod.fst e)).velocity_circleDescent (hB.bands.isCircleSystem_waveGraph (h1 hv))
        (hB.bands.isCircleSystem_waveGraph (h1 hv')) l l' s t
  · exact fun e => absurd (mem_iUnion.2 ⟨k', t, e.symm⟩ :
      bandCurve B (v, 0) l s ∈ circleSet a') (disjoint_left.1 ha' (hside hv l s))
  · exact fun e => absurd (mem_iUnion.2 ⟨k, s, e⟩ :
      bandCurve B (v', 0) l' t ∈ circleSet a) (disjoint_left.1 ha (hside hv' l' t))
  · exact hxx k k' s t

/-- **The maps between waves.**  There are sets around the left crossings such that, for waves
with admissible capped triples and all small slopes of the left circles, both half steps have
their maps. -/
theorem exists_waveMaps {B : Fin L.genus → ℝ × ℝ → GluedSurface L H} (hB : IsLeftBands L H B)
    (hadm : L.IsAdmissible) (hN : IsNiceBordered L) :
    ∃ U : L.Surface → Set (GluedSurface L H),
    (∀ p ∈ L.alphaSet ∩ L.betaSet, IsOpen (U p) ∧ left L H p ∈ U p ∧
      U p ⊆ interior (leftCore L H)) ∧
    (L.alphaSet ∩ L.betaSet).Pairwise (Disjoint on U) ∧
    ∀ {Qw : Set (GluedSurface L H)} {G : Fin H.genus → ℝ × ℝ → GluedSurface L H}, Qw.Finite →
      IsBandFamily (fixedSide L H ∪ Qw) G →
    ∀ {s s' : ℝ}, |s| + 4 * |s' - s| < 1 / 2 → s ≠ s' →
    ∀ (h : IsRightNode L H Qw (bandCurve G (s, 0))) (h' : IsRightNode L H Qw (bandCurve G (s', 0)))
      (hxx : CurveFamily.Crosses (S := (gluedBased L H).Surface) (bandCurve G (s, 0))
        (bandCurve G (s', 0)))
      (h3 : ∀ i, circleSet (cappedBased L H i).lower ∩ circleSet (bandCurve G (s, 0)) ∩
        circleSet (bandCurve G (s', 0)) = ∅),
      (∀ i, (withTriple (isDiagramFamily_lower (cappedBased L H i)) (capped_of_node h i).1
        (capped_of_node h' i).1 (capped_of_node h i).2.1 hxx (capped_of_node h' i).2.1
        (h3 i)).IsAdmissible) →
    ∀ {A : Type} [Fintype A] [DecidableEq A] {eL : A → L.Generator}, Injective eL →
      IsShielded L eL →
    ∀ᶠ v in 𝓝[≠] (0 : ℝ),
      (∀ hd hx hd' hx' eA eA', (∀ p, IsPushedPair L H U (eA p).1 (eL p.1.1).1 p.1.2.1.1) →
        (∀ p, IsPushedPair L H U (eA' p).1 (eL p.1.1).1 p.1.2.1.1) →
        HasUpperMap h h' hxx h3 (b := pushedWith L H B 0 (bandCurve G (s, 0)))
          (b' := pushedWith L H B v (bandCurve G (s', 0))) hd hx hd' hx'
          (topPoint G (s, 0) (s', 0)) eL eA eA') ∧
      ∀ hd hx hd' hx' eA eA', (∀ p, IsPushedPair L H U (eA p).1 (eL p.1.1).1 p.1.2.1.1) →
        (∀ p, IsPushedPair L H U (eA' p).1 (eL p.1.1).1 p.1.2.1.1) →
        HasUpperMap h h' hxx h3 (b := pushedWith L H B v (bandCurve G (s, 0)))
          (b' := pushedWith L H B 0 (bandCurve G (s', 0))) hd hx hd' hx'
          (topPoint G (s, 0) (s', 0)) eL eA eA' := by
  obtain ⟨τ, hτ, U, hU, hUd, hmap⟩ := exists_upperMap hB hadm hN
  refine ⟨U, hU, hUd, fun {Qw G} hQ hG {s s'} hs hne h h' hxx h3 hadm3 {A} _ _ {eL} heL hsh => ?_⟩
  have hG' : IsBandFamily (fixedSide L H) G :=
    ⟨hG.isBand, hG.eq_of_apply_eq, fun i p hp hm => hG.notMem i p hp (Or.inl hm)⟩
  have hs₁ : |s| < 1 / 2 := by linarith [abs_nonneg (s' - s)]
  have hs₂ : |s'| < 1 / 2 := by
    have := abs_add_le s (s' - s)
    rw [add_sub_cancel] at this
    linarith [abs_nonneg (s' - s)]
  -- the middle lines miss the witness
  have hcore : ∀ l u, B l (u, 0) ∉ Qw := fun l u hu => by
    have hc : B l (u, 0) ∈ range (left L H ∘ L.beta l) := by
      rw [← hB.core l, hB.bands.range_bandCurve_zero]
      exact mem_range_self u
    refine disjoint_left.1 h.witness.1 (Or.inr hu) (Or.inr (mem_iUnion.2
      ⟨(upperIndex L H).symm (Sum.inl l), ?_⟩))
    show _ ∈ range (Sum.elim _ _ (upperIndex L H _))
    rw [Equiv.apply_symm_apply]
    exact hc
  choose r hr hmiss using fun l => HS.exists_pos_forall_notMem (hB.bands.isBand l) hQ.isClosed
    (hcore l)
  obtain ⟨ρ, hρ, hρ1, hρr⟩ : ∃ ρ > (0 : ℝ), ρ ≤ 1 ∧ ∀ l, ρ ≤ r l := by
    have he : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ≤ 1 ∧ ∀ l, ρ ≤ r l :=
      Filter.Eventually.and (nhdsWithin_le_nhds (eventually_le_nhds one_pos))
        (eventually_all.2 fun l => nhdsWithin_le_nhds (eventually_le_nhds (hr l)))
    obtain ⟨ρ, hh, hρ⟩ := (he.and eventually_mem_nhdsWithin).exists
    exact ⟨ρ, hρ, hh⟩
  have hGQ : ∀ l (p : ℝ × ℝ), |p.2| < ρ → B l p ∉ Qw := fun l p hp =>
    hmiss l p.1 p.2 (hp.trans_le (hρr l))
  have hsmall : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ v in 𝓝[≠] (0 : ℝ), |v| < ε := fun hε =>
    nhdsWithin_le_nhds ((continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually_lt_const hε)
  have hmid := eventually_middle_node hB hQ hU hUd
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hmid, hsmall hτ,
    hsmall (show 0 < ρ / 5 by linarith),
    hsmall (show (0 : ℝ) < 1 / 2 by norm_num),
    nhdsWithin_le_nhds (hsh.eventually_pushed_threshold hB hQ hU hUd h),
    nhdsWithin_le_nhds (hsh.eventually_pushed_back_threshold hB hQ hU hUd h')]
    with v (hv0 : v ≠ 0) hnode hvτ hvρ hv2 hfwd hback
  have hv1 : |v| < 1 := by linarith
  have h0 : |(0 : ℝ)| < 1 / 2 := by rw [abs_zero]; norm_num
  have hθ : SymmetricProductSpace.mk (topPoint G (s, 0) (s', 0)) ∈
      torus (range ∘ bandCurve G (s, 0)) ∩ torus (range ∘ bandCurve G (s', 0)) :=
    ⟨⟨_, fun k => (topPoint_mem hG _ _ k).1, rfl⟩, ⟨_, fun k => (topPoint_mem hG _ _ k).2, rfl⟩⟩
  refine ⟨fun hd hx hd' hx' eA eA' heA heA' => ?_, fun hd hx hd' hx' eA eA' heA heA' => ?_⟩
  · have hX := crosses_pushedWith hB h.system.notMem h'.system.notMem hxx
      (show |(0 : ℝ)| < 1 by simp) hv1 hv0.symm
    have h3' := Slide.circleSet_inter_pushedThin hB h.system.notMem h'.system.notMem h3
      (show |(0 : ℝ)| < 1 by simp) hv1 hv0.symm
    obtain ⟨_, _, hwit, -⟩ := hmid.self_of_nhds h
    exact hmap 0 v (by rwa [abs_zero]) hvτ hv0.symm (Or.inl rfl) h h' hxx h3 hd hx hd' hx' hX h3'
      (isAdmissible_pushedWaves hB hG hρ1 hGQ (by rw [abs_zero, sub_zero]; linarith [abs_nonneg v])
        hv0.symm (by linarith) hne hwit)
      hadm3 eL heL eA eA' heA heA' _ hθ
      (exists_middle_waves hB hG' h0 hv2 hs₁ hs₂ hv0.symm hne h h' _ rfl)
      fun x p' f => hfwd h' eA eA' heA heA' _ x p' f
  · have hX := crosses_pushedWith hB h.system.notMem h'.system.notMem hxx hv1
      (show |(0 : ℝ)| < 1 by simp) hv0
    have h3' := Slide.circleSet_inter_pushedThin hB h.system.notMem h'.system.notMem h3 hv1
      (show |(0 : ℝ)| < 1 by simp) hv0
    obtain ⟨_, _, hwit, -⟩ := hnode h
    exact hmap v 0 hvτ (by rwa [abs_zero]) hv0 (Or.inr rfl) h h' hxx h3 hd hx hd' hx' hX h3'
      (isAdmissible_pushedWaves hB hG hρ1 hGQ (by rw [zero_sub, abs_neg]; linarith)
        hv0 (by linarith) hne hwit)
      hadm3 eL heL eA eA' heA heA' _ hθ
      (exists_middle_waves hB hG' hv2 h0 hs₁ hs₂ hv0 hne h h' _ rfl)
      fun x p' f => hback h eA eA' heA heA' _ x p' f

end FloerTheory.BorderedUniqueness

end FurtherProofs.ImmersedCurves
