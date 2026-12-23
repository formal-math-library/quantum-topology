/-
Lemmas only: triangles of the two maps of an upper step over chord-free generators.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.LowerGlued
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Quotient.BackTriangles
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Quotient.NeckPoints
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.Middle
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.Transfer

/-!
# Thresholds at pushed families

For small slopes of the left bands, a non-negative triangle between a node and a pushed middle
family that is free of the basepoint and has its last vertex over a chord-free generator of the
left piece has its first vertex over one as well, and vanishes at the neck marks.

## Main results

* `FloerTheory.BorderedUniqueness.IsShielded.eventually_pushed_threshold`: from the node.
* `FloerTheory.BorderedUniqueness.IsShielded.eventually_pushed_back_threshold`: to the node.
-/

open scoped Manifold Topology Real
open Set Filter Function Metric HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
open Manifold3 (circleSet)
open FarFloer.Based hiding MultiDiagram
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles isDiagramFamily_lower)
open FloerAnalysis.Isotopy (bandCurve)
open FloerTheory.BorderedPairing
open FloerTheory.BorderedUniqueness.Cap FloerTheory.BorderedUniqueness.Glue
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W} {Qw : Set (GluedSurface L H)}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- Small waves miss a closed set that the middle lines miss. -/
private theorem eventually_disjoint_wave {B : Fin L.genus → ℝ × ℝ → GluedSurface L H}
    (hB : IsLeftBands L H B) {X : Set (GluedSurface L H)} (hX : IsClosed X)
    (h0 : ∀ l s, B l (s, 0) ∉ X) :
    ∀ᶠ v in 𝓝 (0 : ℝ), Disjoint (circleSet (bandCurve B (v, 0))) X := by
  choose τ hτ hmiss using fun l => HS.exists_pos_forall_notMem (hB.bands.isBand l) hX (h0 l)
  filter_upwards [eventually_all.2 fun l => (continuous_abs.tendsto' (0 : ℝ) 0
    abs_zero).eventually_lt_const (hτ l)] with v hv
  refine disjoint_left.2 fun q hq => ?_
  obtain ⟨l, hl⟩ := mem_iUnion.1 hq
  rw [hB.bands.range_bandCurve] at hl
  obtain ⟨s, rfl⟩ := hl
  exact hmiss l s _ ((FloerAnalysis.Isotopy.abs_wave_le (v, 0) s).trans_lt (by simpa using hv l))

/-- The middle lines of left bands meet the lower circles only at the left crossings. -/
private theorem exists_crossing_eq {B : Fin L.genus → ℝ × ℝ → GluedSurface L H}
    (hB : IsLeftBands L H B) {q : GluedSurface L H} (hq : q ∈ circleSet (bandCurve B (0, 0)))
    (hlow : q ∈ circleSet (gluedBased L H).lower) :
    ∃ p ∈ L.alphaSet ∩ L.betaSet, left L H p = q := by
  obtain ⟨l, hl⟩ := mem_iUnion.1 hq
  obtain ⟨s, rfl⟩ : q ∈ range (left L H ∘ L.beta l) := hB.core l ▸ hl
  refine ⟨_, ⟨?_, mem_iUnion.2 ⟨l, s, rfl⟩⟩, rfl⟩
  have hd : 0 < L.genus + H.genus := by simp only [AnalyticBorderedDiagram.genus]; omega
  have hl' : circleSet (gluedBased L H).lower = circleSet (lowerCircle L H) :=
    circleSet_lower_eq L H hd
  rw [hl'] at hlow
  exact ((isPieceOf_left L H).mem_lower _
    (notMem_disc L (beta_notMem L l s) (ball_subset_ball (by norm_num)))).1 hlow

/-- The right points of a generator of a node are on its circles. -/
private theorem mem_circleSet_of_generator {c : Fin H.genus → Circle → GluedSurface L H}
    (h : IsRightNode L H Qw c) {y : h.diagram.Generator} {q : GluedSurface L H}
    (hq : q ∈ right L H '' y.1) : q ∈ circleSet c := by
  obtain ⟨r, hr, rfl⟩ := hq
  obtain ⟨j, s, rfl⟩ := mem_iUnion.1 (y.2.1 hr).2
  exact mem_iUnion.2 ⟨j, s, ((right L H).right_inv (h.system.mem_target j s).1).symm⟩

/-- The left pieces outside the half disc and the neck are off the circles of a system. -/
private theorem notMem_circleSet_of_mem {c : Fin H.genus → Circle → GluedSurface L H}
    (h : IsRightSystem L H c) {q : GluedSurface L H}
    (hq : q ∈ left L H '' (L.endChart.symm '' ball 0 (1 / 2))ᶜ ∪
      {q | ∃ r ∈ Ioo (1 / 16 : ℝ) 1, ∃ θ, q = neckAt L H r θ}) : q ∉ circleSet c := by
  refine disjoint_left.1 h.notMem ?_
  rcases hq with ⟨x, hx, rfl⟩ | ⟨r, hr, θ, rfl⟩
  · exact left_mem_fixedSide_of_notMem hx
  · have hn := norm_neckAt (θ := θ) (show (0 : ℝ) ≤ r by linarith [hr.1])
    exact left_symm_mem_fixedSide (by rw [hn]; exact hr.1) (by rw [hn]; exact hr.2)

/-- The points of a generator of pushed circles are on both families. -/
private theorem mem_circleSets {D : BasedDiagram} (z : D.Generator) {q : D.Surface}
    (hq : q ∈ points z.1) : q ∈ circleSet D.lower ∧ q ∈ circleSet D.upper := by
  obtain ⟨s, hs, hsz⟩ := z.2.1
  obtain ⟨t, ht, htz⟩ := z.2.2
  constructor
  · rw [← hsz, SymmetricProductSpace.mem_points_mk] at hq
    obtain ⟨i, rfl⟩ := hq
    exact mem_iUnion.2 ⟨i, hs i⟩
  · rw [← htz, SymmetricProductSpace.mem_points_mk] at hq
    obtain ⟨i, rfl⟩ := hq
    exact mem_iUnion.2 ⟨i, ht i⟩

variable {U : L.Surface → Set (GluedSurface L H)}

/-- For small slopes a tuple over a pair meets exactly the windows of its left part, and without
a slope it is their glued pair. -/
private theorem eventually_windows {B : Fin L.genus → ℝ × ℝ → GluedSurface L H}
    (hB : IsLeftBands L H B)
    (hU : ∀ p ∈ L.alphaSet ∩ L.betaSet, IsOpen (U p) ∧ left L H p ∈ U p ∧
      U p ⊆ interior (leftCore L H))
    (hUd : (L.alphaSet ∩ L.betaSet).Pairwise (Disjoint on U))
    {V : L.Surface → Set (GluedSurface L H)}
    (hV : ∀ p ∈ L.alphaSet ∩ L.betaSet, IsOpen (V p) ∧ left L H p ∈ V p ∧
      V p ⊆ left L H '' (L.endChart.symm '' ball 0 (1 / 2))ᶜ ∧
      ∀ p' ∈ L.alphaSet ∩ L.betaSet, left L H p' ∈ closure (V p) → p' = p) :
    ∀ᶠ v in 𝓝 (0 : ℝ), ∀ {c : Fin H.genus → Circle → GluedSurface L H}
      (h : IsRightNode L H Qw c) {hd : IsDiagramFamily (gluedBased L H) (pushedWith L H B v c)}
      {hx : CurveFamily.Crosses (gluedBased L H).lower (pushedWith L H B v c)}
      (z : (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx).Generator)
      (x : L.Generator) (y : h.diagram.Generator), IsPushedPair L H U z.1 x.1 y.1 →
      (∀ p ∈ L.alphaSet ∩ L.betaSet, (∃ q ∈ points z.1, q ∈ V p) ↔ p ∈ x.1) ∧
      (v = 0 → ∀ t, SymmetricProductSpace.mk t = z.1 →
        range t = left L H '' x.1 ∪ right L H '' y.1) := by
  set C := L.alphaSet ∩ L.betaSet with hCdef
  have hC : C.Finite := BorderedFloer.finite_crossings L
  set N : L.Surface → Set (GluedSurface L H) :=
    fun p => U p ∩ V p ∩ ⋂ p' ∈ C \ {p}, (closure (V p'))ᶜ with hNdef
  have hNo : IsOpen (⋃ p ∈ C, N p) := isOpen_biUnion fun p hp =>
    ((hU p hp).1.inter (hV p hp).1).inter
      ((hC.sdiff (t := {p})).isOpen_biInter fun _ _ => isClosed_closure.isOpen_compl)
  have hX : IsClosed (circleSet (gluedBased L H).lower \ ⋃ p ∈ C, N p) :=
    (isClosed_iUnion_of_finite fun k => (isCompact_range ((gluedBased
      L H).lower_isSmoothEmbedding k).isEmbedding.continuous).isClosed).sdiff hNo
  have h0 : ∀ l s, B l (s, 0) ∉ circleSet (gluedBased L H).lower \ ⋃ p ∈ C, N p := by
    rintro l s ⟨hs, hN⟩
    obtain ⟨p, hp, he⟩ := exists_crossing_eq hB (mem_iUnion.2 ⟨l, by
      rw [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, hB.bands.range_bandCurve_zero]
      exact mem_range_self s⟩) hs
    refine hN (mem_iUnion₂.2 ⟨p, hp, ?_⟩)
    rw [← he]
    exact ⟨⟨(hU p hp).2.1, (hV p hp).2.1⟩, mem_iInter₂.2 fun p' hp' h =>
      hp'.2 ((hV p' hp'.1).2.2.2 p hp h).symm⟩
  filter_upwards [eventually_disjoint_wave hB hX h0] with v hv c h hd hx z x y hxy
  have hxC : x.1 ⊆ C := fun p hp => ⟨(x.2.1 hp).1.1, (x.2.1 hp).2⟩
  have heq : ∀ {p p' : L.Surface} {q}, p ∈ C → p' ∈ C → q ∈ U p → q ∈ U p' → p = p' :=
    fun hp hp' hq hq' => by_contra fun hne => disjoint_left.1 (hUd hp hp' hne) hq hq'
  -- a left point is on the wave, so near its crossing
  have hleft : ∀ {q}, q ∈ points z.1 → ∀ {p}, p ∈ x.1 → q ∈ U p →
      q ∈ circleSet (bandCurve B (v, 0)) ∧ q ∈ N p := by
    intro q hq p hp hqU
    obtain ⟨hlow, hup⟩ := mem_circleSets z hq
    have hw : q ∈ circleSet (bandCurve B (v, 0)) := (circleSet_pushedWith.le hup).resolve_right
      (disjoint_left.1 h.system.notMem
        (leftCore_subset_fixedSide (interior_subset ((hU p (hxC hp)).2.2 hqU))))
    obtain ⟨p', hp', hN⟩ := mem_iUnion₂.1 (by_contra fun hn => disjoint_left.1 hv hw ⟨hlow, hn⟩ :
      q ∈ ⋃ p ∈ C, N p)
    exact ⟨hw, heq (hxC hp) hp' hqU hN.1.1 ▸ hN⟩
  obtain ⟨t, ht⟩ := SymmetricProductSpace.mk_surjective z.1
  have hpts : ∀ k, t k ∈ points z.1 := fun k => by
    rw [← ht, SymmetricProductSpace.mem_points_mk]
    exact ⟨k, rfl⟩
  obtain ⟨h1, -, h3⟩ := hxy t ht
  refine ⟨fun p hp => ⟨?_, fun hpx => ?_⟩, fun hv0 t' ht' => ?_⟩
  · rintro ⟨q, hq, hqV⟩
    rw [← ht, SymmetricProductSpace.mem_points_mk] at hq
    obtain ⟨k, rfl⟩ := hq
    rcases h3 k with ⟨p', hp', hk⟩ | hk
    · by_contra hne
      exact mem_iInter₂.1 (hleft (hpts k) hp' hk).2.2 p
        ⟨hp, fun e => hne (mem_singleton_iff.1 e ▸ hp')⟩ (subset_closure hqV)
    · exact absurd (mem_circleSet_of_generator h hk)
        (notMem_circleSet_of_mem h.system (Or.inl ((hV p hp).2.2.1 hqV)))
  · obtain ⟨k, hk, -⟩ := h1 p hpx
    exact ⟨t k, hpts k, (hleft (hpts k) hpx hk).2.1.2⟩
  · subst hv0
    obtain ⟨h1', h2', h3'⟩ := hxy t' ht'
    have hpt : ∀ k p, p ∈ x.1 → t' k ∈ U p → left L H p = t' k := by
      intro k p hp hk
      have hq : t' k ∈ points z.1 := by
        rw [← ht', SymmetricProductSpace.mem_points_mk]
        exact ⟨k, rfl⟩
      obtain ⟨p', hp', he⟩ := exists_crossing_eq hB (hleft hq hp hk).1 (mem_circleSets z hq).1
      rw [heq (hxC hp) hp' hk (he ▸ (hU p' hp').2.1)]
      exact he
    refine Subset.antisymm ?_ (union_subset ?_ h2')
    · rintro _ ⟨k, rfl⟩
      rcases h3' k with ⟨p, hp, hk⟩ | hk
      exacts [Or.inl ⟨p, hp, hpt k p hp hk⟩, Or.inr hk]
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨k, hk, -⟩ := h1' p hp
      exact ⟨k, (hpt k p hp hk).symm⟩

variable {A : Type} {eL : A → L.Generator}

/-- **Triangles from a node to a middle family**, for small slopes of the middle. -/
theorem IsShielded.eventually_pushed_threshold (hL : IsShielded L eL)
    {B : Fin L.genus → ℝ × ℝ → GluedSurface L H} (hB : IsLeftBands L H B) (hQ : Qw.Finite)
    (hU : ∀ p ∈ L.alphaSet ∩ L.betaSet, IsOpen (U p) ∧ left L H p ∈ U p ∧
      U p ⊆ interior (leftCore L H))
    (hUd : (L.alphaSet ∩ L.betaSet).Pairwise (Disjoint on U))
    {a : Fin H.genus → Circle → GluedSurface L H} (h : IsRightNode L H Qw a) :
    ∀ᶠ v in 𝓝 (0 : ℝ), ∀ {a' : Fin H.genus → Circle → GluedSurface L H}
      (h' : IsRightNode L H Qw a')
      {hd : IsDiagramFamily (gluedBased L H) (pushedWith L H B 0 a)}
      {hx : CurveFamily.Crosses (gluedBased L H).lower (pushedWith L H B 0 a)}
      {hd' : IsDiagramFamily (gluedBased L H) (pushedWith L H B v a')}
      {hx' : CurveFamily.Crosses (gluedBased L H).lower (pushedWith L H B v a')}
      (eA : {p : A × MatchedGenerator L h.diagram eL //
          chosenIdem L eL p.1 = matchedIdem L h.diagram p.2} →
          (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx).Generator)
      (eA' : {p : A × MatchedGenerator L h'.diagram eL //
          chosenIdem L eL p.1 = matchedIdem L h'.diagram p.2} →
          (withCircles (isDiagramFamily_lower (gluedBased L H)) hd' hx').Generator),
      (∀ p, IsPushedPair L H U (eA p).1 (eL p.1.1).1 p.1.2.1.1) →
      (∀ p, IsPushedPair L H U (eA' p).1 (eL p.1.1).1 p.1.2.1.1) →
      ∀ (θ : SymmetricProductSpace (GluedSurface L H) (gluedBased L H).d)
        (x : (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx).Generator) p'
        (f : GluedSurface L H → ℤ),
        HS.IsTriangleDomain (S := (gluedBased L H).Surface) (gluedBased L H).lower
          (pushedWith L H B 0 a) (pushedWith L H B v a') x.1 θ (eA' p').1 f →
        (∀ q ∉ circleSet (gluedBased L H).lower ∪ circleSet (pushedWith L H B 0 a) ∪
          circleSet (pushedWith L H B v a'), 0 ≤ f q) →
        f (gluedBasepoint L H) = 0 → x ∈ range eA ∧ ∀ z ∈ neckMarks L H, f z = 0 := by
  obtain ⟨M, hM, hMem, hMz⟩ := exists_neckPoints L H
  obtain ⟨K, V, hKc, hKsub, hKb, hV, hthr⟩ :=
    hL.exists_triangle_threshold (H := h.diagram) hM hMem
  have hu : ∀ k, range (pushedWith L H B 0 a k) = range (upperWith L H a k) :=
    range_pushedWith_zero hB
  have hup : circleSet (pushedWith L H B 0 a) = circleSet (gluedBased L h.diagram).upper :=
    iUnion_congr fun k => (range_upper_gluedDiagram h hu k).symm
  have hK0 : ∀ l s, B l (s, 0) ∉ K := fun l s hs => disjoint_left.1 hKb hs <| hup.le <|
    circleSet_pushedWith.ge <| Or.inl <| mem_iUnion.2 ⟨l, by
      rw [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, hB.bands.range_bandCurve_zero]
      exact mem_range_self s⟩
  filter_upwards [eventually_windows (Qw := Qw) hB hU hUd hV,
    eventually_disjoint_wave hB hKc.isClosed hK0] with v hwin hKv a' h' hd hx hd' hx' eA eA'
    heA heA' θ x p' f hf hpos hbp
  have hnode := eventually_middle_node hB hQ hU hUd
  obtain ⟨_, _, -, -, hex, huniq⟩ := hnode.self_of_nhds h
  obtain ⟨x₀, y₀, hidem, hxy⟩ := hex x
  let z : (gluedBased L h.diagram).Generator :=
    ⟨x.1, x.2.1, (upperTorus_gluedDiagram h hd hx hu).ge x.2.2⟩
  have hz : IsGluedPair L h.diagram z x₀ y₀ :=
    ((eventually_windows (Qw := Qw) hB hU hUd hV).self_of_nhds h x x₀ y₀ hxy).2 rfl
  have hvc : ∀ q ∈ points (eA' p').1, q ∈ circleSet (pushedWith L H B v a') :=
    fun q hq => (mem_circleSets _ hq).2
  have hcK : Disjoint (circleSet (pushedWith L H B v a')) K := by
    rw [circleSet_pushedWith]
    exact disjoint_union_left.2 ⟨hKv, disjoint_right.2 fun q hq =>
      notMem_circleSet_of_mem h'.system (hKsub hq)⟩
  obtain ⟨⟨a₀, rfl⟩, hzero⟩ := hthr (pushedWith L H B v a')
    (isClosed_iUnion_of_finite fun k =>
      (isCompact_range (hd'.isSmoothEmbedding k).isEmbedding.continuous).isClosed)
    hcK z x₀ y₀ hz (eA' p').1 f (hup ▸ hf.const) (hup ▸ hf.lower) (hup ▸ hpos) hbp hvc p'.1.1
    (hwin h' (eA' p') (eL p'.1.1) p'.1.2.1 (heA' p')).1
  refine ⟨⟨⟨(a₀, ⟨y₀, a₀, hidem⟩), hidem⟩,
    (huniq _ y₀ hidem).unique (heA ⟨(a₀, ⟨y₀, a₀, hidem⟩), hidem⟩) hxy⟩, fun z' hz' => ?_⟩
  rcases hMz z' hz' with rfl | ⟨m, hm, rfl⟩
  exacts [hbp, hzero m hm]

/-- **Triangles from a middle family back to a node**, for small slopes of the middle. -/
theorem IsShielded.eventually_pushed_back_threshold (hL : IsShielded L eL)
    {B : Fin L.genus → ℝ × ℝ → GluedSurface L H} (hB : IsLeftBands L H B) (hQ : Qw.Finite)
    (hU : ∀ p ∈ L.alphaSet ∩ L.betaSet, IsOpen (U p) ∧ left L H p ∈ U p ∧
      U p ⊆ interior (leftCore L H))
    (hUd : (L.alphaSet ∩ L.betaSet).Pairwise (Disjoint on U))
    {a' : Fin H.genus → Circle → GluedSurface L H} (h' : IsRightNode L H Qw a') :
    ∀ᶠ v in 𝓝 (0 : ℝ), ∀ {a : Fin H.genus → Circle → GluedSurface L H}
      (h : IsRightNode L H Qw a)
      {hd : IsDiagramFamily (gluedBased L H) (pushedWith L H B v a)}
      {hx : CurveFamily.Crosses (gluedBased L H).lower (pushedWith L H B v a)}
      {hd' : IsDiagramFamily (gluedBased L H) (pushedWith L H B 0 a')}
      {hx' : CurveFamily.Crosses (gluedBased L H).lower (pushedWith L H B 0 a')}
      (eA : {p : A × MatchedGenerator L h.diagram eL //
          chosenIdem L eL p.1 = matchedIdem L h.diagram p.2} →
          (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx).Generator)
      (eA' : {p : A × MatchedGenerator L h'.diagram eL //
          chosenIdem L eL p.1 = matchedIdem L h'.diagram p.2} →
          (withCircles (isDiagramFamily_lower (gluedBased L H)) hd' hx').Generator),
      (∀ p, IsPushedPair L H U (eA p).1 (eL p.1.1).1 p.1.2.1.1) →
      (∀ p, IsPushedPair L H U (eA' p).1 (eL p.1.1).1 p.1.2.1.1) →
      ∀ (θ : SymmetricProductSpace (GluedSurface L H) (gluedBased L H).d)
        (x : (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx).Generator) p'
        (f : GluedSurface L H → ℤ),
        HS.IsTriangleDomain (S := (gluedBased L H).Surface) (gluedBased L H).lower
          (pushedWith L H B v a) (pushedWith L H B 0 a') x.1 θ (eA' p').1 f →
        (∀ q ∉ circleSet (gluedBased L H).lower ∪ circleSet (pushedWith L H B v a) ∪
          circleSet (pushedWith L H B 0 a'), 0 ≤ f q) →
        f (gluedBasepoint L H) = 0 → x ∈ range eA ∧ ∀ z ∈ neckMarks L H, f z = 0 := by
  obtain ⟨M, hM, hMem, hMz⟩ := exists_neckPoints L H
  obtain ⟨K, V, hKc, hKsub, hKb, hV, hthr⟩ :=
    hL.exists_back_triangle_threshold (H := h'.diagram) hM hMem
  have hu : ∀ k, range (pushedWith L H B 0 a' k) = range (upperWith L H a' k) :=
    range_pushedWith_zero hB
  have hup : circleSet (pushedWith L H B 0 a') = circleSet (gluedBased L h'.diagram).upper :=
    iUnion_congr fun k => (range_upper_gluedDiagram h' hu k).symm
  have hK0 : ∀ l s, B l (s, 0) ∉ K := fun l s hs => disjoint_left.1 hKb hs <| hup.le <|
    circleSet_pushedWith.ge <| Or.inl <| mem_iUnion.2 ⟨l, by
      rw [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, hB.bands.range_bandCurve_zero]
      exact mem_range_self s⟩
  filter_upwards [eventually_windows (Qw := Qw) hB hU hUd hV,
    eventually_disjoint_wave hB hKc.isClosed hK0, eventually_middle_node hB hQ hU hUd]
    with v hwin hKv hnode a h hd hx hd' hx' eA eA' heA heA' θ x p' f hf hpos hbp
  obtain ⟨_, _, -, -, hex, huniq⟩ := hnode h
  obtain ⟨x₀, y₀, hidem, hxy⟩ := hex x
  let z : (gluedBased L h'.diagram).Generator :=
    ⟨(eA' p').1, (eA' p').2.1, (upperTorus_gluedDiagram h' hd' hx' hu).ge (eA' p').2.2⟩
  have hz : IsGluedPair L h'.diagram z (eL p'.1.1) p'.1.2.1 :=
    ((eventually_windows (Qw := Qw) hB hU hUd hV).self_of_nhds h' (eA' p') (eL p'.1.1) p'.1.2.1
      (heA' p')).2 rfl
  have hcK : Disjoint (circleSet (pushedWith L H B v a)) K := by
    rw [circleSet_pushedWith]
    exact disjoint_union_left.2 ⟨hKv, disjoint_right.2 fun q hq =>
      notMem_circleSet_of_mem h.system (hKsub hq)⟩
  obtain ⟨⟨a₀, rfl⟩, hzero⟩ := hthr (pushedWith L H B v a)
    (isClosed_iUnion_of_finite fun k =>
      (isCompact_range (hd.isSmoothEmbedding k).isEmbedding.continuous).isClosed)
    hcK z p'.1.1 p'.1.2.1 hz x.1 f (hup ▸ hf.const) (hup ▸ hf.lower)
    (fun q hq => hpos q fun h => hq (h.elim
      (fun h => h.elim (fun h => Or.inl (Or.inl h)) Or.inr) fun h => Or.inl (Or.inr (hup.le h))))
    hbp (fun q hq => (mem_circleSets x hq).2) x₀ (hwin h x x₀ y₀ hxy).1
  refine ⟨⟨⟨(a₀, ⟨y₀, a₀, hidem⟩), hidem⟩,
    (huniq _ y₀ hidem).unique (heA ⟨(a₀, ⟨y₀, a₀, hidem⟩), hidem⟩) hxy⟩, fun z' hz' => ?_⟩
  rcases hMz z' hz' with rfl | ⟨m, hm, rfl⟩
  exacts [hbp, hzero m hm]

end FloerTheory.BorderedUniqueness

end
