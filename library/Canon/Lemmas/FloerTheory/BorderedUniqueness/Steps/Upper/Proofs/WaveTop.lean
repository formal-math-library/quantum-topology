/-
Lemmas only: the tops of pushed waves are cycles and the discs of two waves have positive index.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.HatGroups
import Canon.Lemmas.FloerApplications.Based.MultiDiagram
import Canon.Lemmas.FloerApplications.Based.NICE.Proofs.Parity
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.SplitPiece
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.Isotopy
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Proofs.TopCycle
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Pushed

/-!
# Tops of pushed waves

Waves in the left bands and waves in bands of right circles form one band pair on the glued
surface, whatever the slopes on the two sides, as the two kinds of bands are apart.  So their top
is a cycle near the complex structure.  In a band pair a non-negative domain that avoids the
basepoints and has index at most zero is zero, so a non-constant holomorphic disc has index at
least one.

## Main results

* `FloerTheory.BorderedUniqueness.leftCore_subset_fixedSide`: the left core is on the fixed side.
* `FloerTheory.BorderedUniqueness.isBandFamily_pushed`: the bands of the two sides as one family.
* `FloerTheory.BorderedUniqueness.eventually_hatDifferential_pushedTop_eq_zero`: the cycle.
* `FloerTheory.BorderedUniqueness.exists_one_le_index_wavePair`: the index.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
open FloerAnalysis.Isotopy (IsBandFamily bandCurve topPoint pairValue choiceDiff)
open FarFloer.Based hiding MultiDiagram
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles isDiagramFamily_lower)
open FloerTheory.BorderedUniqueness.Cap FloerTheory.BorderedUniqueness.Glue

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- A band pair has no flat domain. -/
theorem hasNoFlatDomainsBelow_of_isBandPair {D : BasedDiagram}
    {G : Fin D.d → ℝ × ℝ → D.Surface} (h : FarFloer.Based.Isotopy.IsBandPair D G)
    (g : D.Surface → ℤ) : Cells.HasNoFlatDomainsBelow D g := by
  classical
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  obtain ⟨R, -⟩ := h.exists_pairRealisation
  intro x y φ f μ hf hw hnn _ hμ hμ0
  obtain ⟨a, rfl⟩ := R.bijective_generator.surjective x
  obtain ⟨b, rfl⟩ := R.bijective_generator.surjective y
  have hconst : ∀ z ∉ curveUnion (range ∘ D.lower) ∪ curveUnion (range ∘ D.upper),
      ∀ q ∈ connectedComponentIn
        (curveUnion (range ∘ D.lower) ∪ curveUnion (range ∘ D.upper))ᶜ z, f q = f z :=
    fun z hz q hq => hf.eq_of_mem_connectedComponentIn (fun k => (D.isClosed_circles k).1)
      (fun k => (D.isClosed_circles k).2) hz hq
  have heq := R.table.eqOn_spread hconst (forall_mem_range.2 hw)
  set u := fun n => regionValue f (R.table.region n)
  have hu0 : ∀ n, 0 ≤ u n := fun n => by
    obtain ⟨p, hp⟩ := R.table.region_nonempty n
    have hpo := RegionTable.mem_offCurves (R.table.region_mem n) hp
    exact (heq hpo).trans (R.table.spread_apply u hp) ▸ hnn p hpo
  have hfu : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ (R.table.spread u) := fun p hp n => by
    rw [← heq hp]; exact hf p hp n
  have hpair := (R.hasCorners_spread_iff u a b).1
    (hfu.hasCorners D.isCurveFamily_lower D.isCurveFamily_upper D.crosses)
  obtain ⟨ν, hν⟩ := (TR.existsUnique_isMaslovIndex φ).exists
  have hνμ : ν = μ := by
    have e := D.maslovIndex_eq_measures (R.generator a) (R.generator b) hν hf
    exact_mod_cast e.trans hμ.symm
  have hsum : μ = ∑ i, pairValue u i := hνμ ▸ R.index_eq hfu hν
  have hzero : ∀ i, pairValue u i = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ => add_nonneg (hu0 _) (hu0 _)).1
      (le_antisymm (hsum.symm.le.trans hμ0)
        (Finset.sum_nonneg fun k _ => add_nonneg (hu0 _) (hu0 _)))
      i (Finset.mem_univ i)
  have hu : u = 0 := by
    funext ⟨i, s⟩
    have h1 := hzero i
    have h2 := hu0 (i, true)
    have h3 := hu0 (i, false)
    simp only [pairValue] at h1
    cases s <;> simp only [Pi.zero_apply] <;> omega
  refine ⟨fun q hq => (heq hq).trans ?_, congrArg R.generator (funext fun i => ?_)⟩
  · show R.table.spread u q = 0
    rw [hu, RegionTable.spread]
    split_ifs <;> rfl
  · have h1 := (hzero i).symm.trans (hpair i)
    simp only [choiceDiff] at h1
    cases ha : a i <;> cases hb : b i <;> simp [ha, hb] at h1 ⊢

/-- Non-constant discs at the complex structure in a band pair have index at least one. -/
theorem exists_one_le_index_of_isBandPair {D : BasedDiagram} {G : Fin D.d → ℝ × ℝ → D.Surface}
    (h : FarFloer.Based.Isotopy.IsBandPair D G) {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    (hφ : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ)
      (complexStructurePath (SymmetricProductSpace D.Surface D.d))
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ)
    (hne : ∃ z z', u z ≠ u z') :
    ∃ ν, 1 ≤ ν ∧ IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ ν := by
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  obtain ⟨A⟩ := FarFloer.Based.nonempty_analyticData D
  obtain ⟨ν, hν⟩ := (TR.existsUnique_isMaslovIndex φ).exists
  obtain ⟨f, hf⟩ := exists_isDomain φ
  obtain ⟨F, ⟨-, hoff, -⟩, -⟩ := A.exists_isNearlySymmetric
  refine ⟨ν, NICE.one_le_of_mem_moduliSpace A (hasNoFlatDomainsBelow_of_isBandPair h f) hf
    (fun m => ((hf _ (D.w_notMem m) 0).1 ((hφ m 0).2 rfl)).symm)
    A.toNearlySymmetricData.isPath_complexStructurePath (fun z hz n hn => ?_) hu hne hν, hν⟩
  exact ((hf z (fun hm => disjoint_left.1 hoff hz (by rwa [iUnion_union_distrib])) n).1 hn).le

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- The left core is on the fixed side. -/
theorem leftCore_subset_fixedSide : leftCore L H ⊆ fixedSide L H := by
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  obtain ⟨z, hz, hz1, rfl, rfl⟩ := (left_eq_right_iff L H
    (mem_left_of_notMem L H le_rfl (notMem_disc_of_ball (by norm_num) hx))
    (mem_source_of_notMem_closure L H hy)).1 he.symm
  refine hy (subset_closure (H.endChart.map_target (mem_endChart_target H ?_)))
  rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, div_lt_one (by linarith)]
  linarith

/-- The glued basepoint is outside the interior of the left core. -/
theorem gluedBasepoint_notMem_leftCore : gluedBasepoint L H ∉ interior (leftCore L H) := fun h =>
  disjoint_left.1 (isSplitPiece_cappedBased L H 0).neck_disjoint (mem_insert _ _) (Or.inr h)

/-- **Bands in the left core and bands off the fixed side are one family** of the glued
surface, off the basepoint. -/
theorem isBandFamily_pushed {B : Fin L.genus → ℝ × ℝ → GluedSurface L H}
    (hB : IsBandFamily (interior (leftCore L H))ᶜ B) {G : Fin H.genus → ℝ × ℝ → GluedSurface L H}
    (hG : IsBandFamily (fixedSide L H) G) :
    IsBandFamily (range (gluedBased L H).w) fun k => Sum.elim B G (upperIndex L H k) := by
  have hside : ∀ l p, |Prod.snd p| < 1 → B l p ∈ fixedSide L H := fun l p hp =>
    leftCore_subset_fixedSide (interior_subset (not_not.1 (hB.notMem l p hp)))
  refine ⟨fun k => ?_, fun k k' p q hp hq he => (upperIndex L H).injective ?_,
    fun k p hp ⟨m, hm⟩ => ?_⟩
  · rcases upperIndex L H k with l | j
    exacts [hB.isBand l, hG.isBand j]
  · rcases hk : upperIndex L H k with l | j <;> rcases hk' : upperIndex L H k' with l' | j' <;>
      rw [hk, hk'] at he
    · exact congrArg Sum.inl (hB.eq_of_apply_eq l l' p q hp hq he)
    · exact absurd (hside l p hp) ((show B l p = G j' q from he) ▸ hG.notMem j' q hq)
    · exact absurd (hside l' q hq) ((show G j p = B l' q from he) ▸ hG.notMem j p hp)
    · exact congrArg Sum.inr (hG.eq_of_apply_eq j j' p q hp hq he)
  · rcases hk : upperIndex L H k with l | j <;>
      rw [hk] at hm
    · exact hB.notMem l p hp
        ((show gluedBasepoint L H = B l p from hm) ▸ gluedBasepoint_notMem_leftCore)
    · exact hG.notMem j p hp
        ((show gluedBasepoint L H = G j p from hm) ▸ gluedBasepoint_mem_fixedSide)

/-- [WAVE-TOP] **The top of two waves on each side is a cycle** near the complex structure. -/
theorem eventually_hatDifferential_pushedTop_eq_zero {B : Fin L.genus → ℝ × ℝ → GluedSurface L H}
    (hB : IsLeftBands L H B) {G : Fin H.genus → ℝ × ℝ → GluedSurface L H}
    (hG : IsBandFamily (fixedSide L H) G) {v v' s s' : ℝ} (hv : |v| < 1 / 2) (hv' : |v'| < 1 / 2)
    (hs : |s| < 1 / 2) (hs' : |s'| < 1 / 2) (hne : v ≠ v') (hne' : s ≠ s')
    {hd : IsDiagramFamily (gluedBased L H) (pushedWith L H B v (bandCurve G (s, 0)))}
    {hd' : IsDiagramFamily (gluedBased L H) (pushedWith L H B v' (bandCurve G (s', 0)))}
    {hxx : CurveFamily.Crosses (pushedWith L H B v (bandCurve G (s, 0)))
      (pushedWith L H B v' (bandCurve G (s', 0)))}
    (E : AnalyticData (withCircles hd hd' hxx)) (θg : (withCircles hd hd' hxx).Generator)
    (hθ : θg.1 = SymmetricProductSpace.mk fun k => Sum.elim (topPoint B (v, 0) (v', 0))
      (topPoint G (s, 0) (s', 0)) (upperIndex L H k)) :
    ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
        (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)) in
      𝓝[{K | E.IsPath K}] complexStructurePath (d := (gluedBased L H).d)
        (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d),
      (withCircles hd hd' hxx).hatDifferential K (Finsupp.single θg 1) = 0 := by
  have h1 : ∀ {t : ℝ}, |t| < 1 / 2 → |(t, (0 : ℝ)).1| + |(t, (0 : ℝ)).2| < 1 := fun ht => by
    simp only [abs_zero, add_zero]; linarith
  obtain ⟨Gl, hGL, hLp, hL0, hL1, hLt, -⟩ := hB.bands.exists_waveBands (h1 hv) (h1 hv')
    (fun e => hne (congrArg Prod.fst e))
  obtain ⟨Gr, hGR, hRp, hR0, hR1, hRt, -⟩ := hG.exists_waveBands (h1 hs) (h1 hs')
    (fun e => hne' (congrArg Prod.fst e))
  set GG : Fin (gluedBased L H).d → ℝ × ℝ → GluedSurface L H :=
    fun k => Sum.elim Gl Gr (upperIndex L H k)
  have hbands : IsBandFamily (range (gluedBased L H).w) GG := isBandFamily_pushed hGL hGR
  have hpair : FarFloer.Based.Isotopy.IsBandPair (withCircles hd hd' hxx) GG := by
    refine ⟨hbands, fun k => ?_, fun k => ?_, fun k => ?_⟩
    · show FloerAnalysis.Isotopy.IsPositiveAt (Sum.elim Gl Gr (upperIndex L H k)) 0
      rcases upperIndex L H k with l | j
      exacts [hLp l, hRp j]
    · show range (Sum.elim (bandCurve B (v, 0)) (bandCurve G (s, 0)) (upperIndex L H k)) =
        range fun u => Sum.elim Gl Gr (upperIndex L H k) (u, 0)
      rcases upperIndex L H k with l | j
      exacts [(hL0 l).symm, (hR0 j).symm]
    · show range (Sum.elim (bandCurve B (v', 0)) (bandCurve G (s', 0)) (upperIndex L H k)) =
        range fun u => Sum.elim Gl Gr (upperIndex L H k)
          (u, FloerAnalysis.Isotopy.lensHeight u)
      rcases upperIndex L H k with l | j
      exacts [(hL1 l).symm, (hR1 j).symm]
  refine eventually_hatDifferential_top_eq_zero hpair E θg (hθ.trans
    (congrArg SymmetricProductSpace.mk (funext fun k => ?_)))
  show _ = Sum.elim Gl Gr (upperIndex L H k) (0, 0)
  rcases upperIndex L H k with l | j
  exacts [(hLt l).symm, (hRt j).symm]

/-- [WAVE-TOP] **The discs of two waves of the right bands have positive index.** -/
theorem exists_one_le_index_wavePair {G : Fin H.genus → ℝ × ℝ → GluedSurface L H}
    (hG : IsBandFamily (fixedSide L H) G) {s s' : ℝ} (hs : |s| < 1) (hs' : |s'| < 1)
    (hne : s ≠ s') (hd : IsDiagramFamily (cappedBased L H 0) (bandCurve G (s, 0)))
    (hd' : IsDiagramFamily (cappedBased L H 0) (bandCurve G (s', 0)))
    (hxx : CurveFamily.Crosses (S := (gluedBased L H).Surface) (bandCurve G (s, 0))
      (bandCurve G (s', 0)))
    (g g' : (withCircles hd hd' hxx).Generator)
    (φ : WhitneyClass (torus (range ∘ bandCurve G (s, 0))) (torus (range ∘ bandCurve G (s', 0)))
      g.1 g'.1)
    (hφ : IsWFree (range ∘ bandCurve G (s, 0)) (range ∘ bandCurve G (s', 0))
      (cappedBased L H 0).w φ)
    (u : C(Metric.closedBall (0 : ℂ) 1,
      SymmetricProductSpace (cappedBased L H 0).Surface (cappedBased L H 0).d))
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (cappedBased L H 0).d → ℂ)
      (complexStructurePath
        (SymmetricProductSpace (cappedBased L H 0).Surface (cappedBased L H 0).d))
      (torus (range ∘ bandCurve G (s, 0))) (torus (range ∘ bandCurve G (s', 0))) g.1 g'.1 φ)
    (hu0 : ∃ z z', u z ≠ u z') :
    ∃ ν, 1 ≤ ν ∧ IsMaslovIndex (range ∘ bandCurve G (s, 0)) (range ∘ bandCurve G (s', 0)) φ ν := by
  have hw : IsBandFamily (range (withCircles hd hd' hxx).w) G :=
    ⟨hG.isBand, hG.eq_of_apply_eq, fun i p hp ⟨m, hm⟩ =>
      hG.notMem i p hp (hm ▸ gluedBasepoint_mem_fixedSide)⟩
  obtain ⟨G', hG', -⟩ := FarFloer.Based.Isotopy.exists_isBandPair_wave
    (D := withCircles hd hd' hxx) hw (v := (s, 0)) (v' := (s', 0))
    (by simpa using hs) (by simpa using hs') (fun e => hne (congrArg Prod.fst e))
    (fun i => rfl) (fun i => rfl)
  exact exists_one_le_index_of_isBandPair hG' hφ hu hu0

end FloerTheory.BorderedUniqueness

end
