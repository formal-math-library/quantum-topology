/-
Charts for the classes of monopoles by the small zeros of the slice map.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.SecondSlice
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.Slice
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.TestJets
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.BoundedSolutions
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.SliceSolutions
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Phase.Gap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Phase.NearTransforms

/-!
# Monopoles near a given one

On a manifold with cylindrical ends the bounded monopoles near an irreducible one are, up to gauge
transformations, its sums with the small zeros of the equation with gauge fixing.

## Main results

* `FurtherProofs.MonopoleKnot.exists_forall_eq_zero`: near monopoles as small zeros.
* `FurtherProofs.MonopoleKnot.exists_isTranslateChart`: the zeros as a chart.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory WithLp Module Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- A ball of small vectors as a chart. -/
private theorem isTranslateChart_of_norm_le {Λ X F Y G : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [PseudoEMetricSpace Y] [Group G] [MulAction G Y] {t : Λ × X → Y → Prop}
    {z : Y} {Ψ : Λ × X → F} (hΨ : ContDiff ℝ 1 Ψ) (h1 : ∀ᶠ x in 𝓝 0, Ψ x = 0 → ∃ y, t x y)
    {C : ℝ≥0} {δ : ℝ} (hδ : 0 < δ)
    (h2 : ∀ x x' y y', ‖x.2‖ ≤ δ → ‖x'.2‖ ≤ δ → t x y → t x' y' → edist y y' ≤ C * edist x x')
    (h3 : ∀ N ∈ 𝓝 (0 : Λ × X), ∀ᶠ y in 𝓝 z, ∃ x ∈ N, Ψ x = 0 ∧ ∃ g : G, t x (g • y))
    (h4 : ∀ x x' (g : G) y, ‖x‖ ≤ δ → ‖x'‖ ≤ δ → Ψ x = 0 → Ψ x' = 0 → t x y → t x' (g • y) →
      x = x') : ∃ U, IsTranslateChart G t z Ψ U := by
  obtain ⟨ε, hε, hU⟩ := Metric.nhds_basis_ball.eventually_iff.1 h1
  have h5 {x : Λ × X} (hx : x ∈ Metric.ball 0 (min ε δ)) : ‖x‖ ≤ δ :=
    (mem_ball_zero_iff.1 hx).le.trans (min_le_right _ _)
  exact ⟨Metric.ball 0 (min ε δ), Metric.isOpen_ball, Metric.mem_ball_self (lt_min hε hδ),
    hΨ.contDiffOn, fun x hx => hU (Metric.ball_subset_ball (min_le_left _ _) hx),
    ⟨C, fun x hx x' hx' y y' => h2 x x' y y' ((norm_snd_le x).trans (h5 hx))
      ((norm_snd_le x').trans (h5 hx'))⟩, h3,
    fun x hx x' hx' h h' g y => h4 x x' g y (h5 hx) (h5 hx') h h'⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedAddCommGroup Φ] {P : Problem S.theory Λ Φ}
  {K : Set (Λ × (M → PairSpace))} [P.IsInvariant K] {z : boundedSolutions P K}
  {Ψ : Λ × S.pairs.secondJets → S.targets.jets × Φ}

/-- Small zeros of the slice map are bounded solutions. -/
private theorem exists_boundedPair_eq (hterm : ∀ l v x, (P.term l v x).fst 0 = 0)
    (hs : ∀ l v, S.pairs.IsSmooth v → S.targets.IsSmooth (P.term l v))
    (h : P.IsSecondSliceMap S.targets (boundedPair z) Ψ) {l : Λ} {J : S.pairs.secondJets}
    (h0 : Ψ (l, J) = 0) {w : M → PairSpace} (hJ : S.pairs.IsSecondJet J.1 w)
    (hb : S.pairs.IsBounded w) (hK : boundedPair z + (l, w) ∈ K) :
    ∃ y : boundedSolutions P K, boundedPair y = boundedPair z + (l, w) := by
  have hw : ∃ C, ∀ x, ‖w x‖ ≤ C := hb.exists_bound.imp fun C hC x => (hC x).1
  exact ⟨⟨⟨boundedPair z + (l, w), (isSolution_of_eq_zero hterm hs (z := boundedPair z)
    z.1.isSolution.isField h h0 hJ hw).1, hK⟩, z.2.add hb⟩, rfl⟩

omit [BoundarylessManifold I M] in
/-- Distances of small translates. -/
private theorem exists_edist_le {C : ℝ≥0} (hC : PropertyP.IsSobolevPiece I T.frame univ C) :
    ∃ D : ℝ≥0, ∀ l l' (J J' : S.pairs.secondJets) w w' (y y' : boundedSolutions P K),
      ‖J‖ ≤ 1 → ‖J'‖ ≤ 1 → S.pairs.IsSecondJet J.1 w → S.pairs.IsSecondJet J'.1 w' →
        boundedPair y = boundedPair z + (l, w) → boundedPair y' = boundedPair z + (l', w') →
          edist y y' ≤ D * max (edist l l') (edist J J') := by
  obtain ⟨D, hD⟩ := SpincBundle.exists_distance_le z.2 hC
  refine ⟨max 1 D, fun l l' J J' w w' y y' h h' hw hw' hy hy' => ?_⟩
  have h1 : edist y y' = max (edist (boundedPair y).1 (boundedPair y').1)
    (S.distance (boundedPair y).2 (boundedPair y').2) := rfl
  rw [h1, hy, hy']
  refine max_le ?_ ?_
  · refine (edist_add_left _ l l').trans_le ((le_max_left _ (edist J J')).trans ?_)
    exact le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.2 (le_max_left 1 D))
  · exact (hD w w' J J' hw hw' h h').trans (mul_le_mul' (ENNReal.coe_le_coe.2 (le_max_right 1 D))
      ((edist_eq_enorm_sub J J').symm.trans_le (le_max_right _ _)))

variable [T2Space M] [SigmaCompactSpace M] [NormedSpace ℝ Λ] [NormedSpace ℝ Φ] {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {κ : Type*} [Finite κ] {τ : M → ℝ} {e : κ → T.End J} {C : ℝ≥0} {K' : Set M}

omit [P.IsInvariant K] in
/-- **Near solutions have transforms which are small zeros** of the slice map, for near
parameters. -/
theorem exists_forall_eq_zero (hE : finrank ℝ E = 4) (he : IsEndSystem τ e)
    (hG : MetricFrame.IsSmoothFamily P.metric) (hK' : IsCompact K')
    (h1 : ∀ l, ∀ x ∉ K', (P.metric l).toFun x = 1) (hP : IsGaugeInvariant P)
    {z : Λ × (M → PairSpace)} (hz : S.pairs.IsBounded z.2)
    (hC : HasPhaseGap T (fun x => (z.2 x).snd) C)
    (hb : S.plus.forms.IsBounded (S.plus.gradient fun x => (z.2 x).snd))
    (h : P.IsSecondSliceMap S.targets z Ψ) {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ≥0, 0 < δ ∧ ∀ᶠ l in 𝓝 z.1,
      ∀ y, y.1 = l → P.IsSolution y → ∀ v, IsGaugeEquivalent T y.2 v → S.distance v z.2 ≤ δ →
        ∃ (J : S.pairs.secondJets) (w : M → PairSpace), ‖J‖ < ε ∧ S.pairs.IsSecondJet J.1 w ∧
          Ψ (y.1 - z.1, J) = 0 ∧ IsGaugeEquivalent T y.2 (z.2 + w) := by
  obtain ⟨δ, hδ, h2⟩ := exists_fixing_eq_zero (u := z.2) hE he hz hb hC hG hK' h1 z.1 (half_pos hε)
  refine ⟨δ, hδ, h2.mono ?_⟩
  rintro _ h2 y rfl hy v hv hvz
  have hvs : S.pairs.IsSmooth v := by
    obtain ⟨g, hg, hg1, rfl⟩ := hv
    exact SpincBundle.isSmooth_gauge hy.isField.1 hg hg1
  have hu : z.2 + (v - z.2) = v := add_sub_cancel _ _
  have hl : z.1 + (y.1 - z.1) = y.1 := add_sub_cancel _ _
  obtain ⟨g, w, J, hg, hw, -, hJ, hJε⟩ := h2 (v - z.2) (hvs.sub hz.isSmooth) (hu.symm ▸ hvz)
  have h6 : IsGaugeEquivalent T y.2 (z.2 + w) := (equivalence_isGaugeEquivalent T).trans hv
    ⟨g, hg.contMDiff, hg.norm_eq_one, by rw [← hg.gauge_eq, hu]⟩
  refine ⟨J, w, hJε.trans_lt (half_lt_self hε), hJ,
    eq_zero_of_isSolution h hJ ?_ (hl.symm ▸ hw) ?_, h6⟩
  · exact (congrArg (fun l => P.equation (l, _)) hl).trans (hP.equation_eq_zero hy h6)
  · rw [hl]
    exact (hP.isCondition.eq_of_isGaugeEquivalent _ hy.isField h6).symm.trans hy.condition_eq_zero

/-- Near solutions have transforms which are small zeros. -/
private theorem eventually_exists_eq_zero (hE : finrank ℝ E = 4) (he : IsEndSystem τ e)
    (hG : MetricFrame.IsSmoothFamily P.metric) (hK' : IsCompact K')
    (h1 : ∀ l, ∀ x ∉ K', (P.metric l).toFun x = 1) (hP : IsGaugeInvariant P)
    (hC : HasPhaseGap T (fun x => ((boundedPair z).2 x).snd) C)
    (hb : S.plus.forms.IsBounded (S.plus.gradient fun x => ((boundedPair z).2 x).snd))
    (h : P.IsSecondSliceMap S.targets (boundedPair z) Ψ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 z, ∃ l, ∃ J : S.pairs.secondJets, ∃ w, ‖l‖ < ε ∧ ‖J‖ < ε ∧
      S.pairs.IsSecondJet J.1 w ∧ Ψ (l, J) = 0 ∧ (boundedPair y).1 = (boundedPair z).1 + l ∧
        IsGaugeEquivalent T (boundedPair y).2 ((boundedPair z).2 + w) := by
  obtain ⟨δ, hδ, h2⟩ := exists_forall_eq_zero (z := boundedPair z) hE he hG hK' h1 hP z.2 hC hb h hε
  have h3 : ∀ᶠ y in 𝓝 z, edist y z < min (δ : ℝ≥0∞) (ENNReal.ofReal ε) :=
    Metric.eball_mem_nhds z (lt_min (ENNReal.coe_pos.2 hδ) (ENNReal.ofReal_pos.2 hε))
  have h5 : Tendsto (fun y => (boundedPair y).1) (𝓝 z) (𝓝 (boundedPair z).1) :=
    EMetric.tendsto_nhds_nhds.2 fun ε hε => ⟨ε, hε, fun _ hy => (le_max_left _ _).trans_lt hy⟩
  refine (h3.and (h5.eventually h2)).mono fun y ⟨hy, h2⟩ => ?_
  obtain ⟨J, w, hJε, hJ, h0, h4⟩ := h2 (boundedPair y) rfl y.1.isSolution _
    ((equivalence_isGaugeEquivalent T).refl _)
      ((le_max_right _ _).trans (hy.le.trans (min_le_left _ _)))
  refine ⟨_, J, w, ?_, hJε, hJ, h0, (add_sub_cancel _ _).symm, h4⟩
  have h6 : edist (boundedPair y).1 (boundedPair z).1 < ENNReal.ofReal ε :=
    (le_max_left _ _).trans_lt (hy.trans_le (min_le_right _ _))
  rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff hε, dist_eq_norm] at h6

omit [NormedSpace ℝ Φ] in
/-- Small zeros in one orbit are equal. -/
private theorem exists_forall_eq (he : IsEndSystem τ e) (hG : MetricFrame.IsSmoothFamily P.metric)
    (hK' : IsCompact K') (h1 : ∀ l, ∀ x ∉ K', (P.metric l).toFun x = 1)
    (hterm : ∀ l v x, (P.term l v x).fst 0 = 0)
    (hs : ∀ l v, S.pairs.IsSmooth v → S.targets.IsSmooth (P.term l v))
    (hC : HasPhaseGap T (fun x => ((boundedPair z).2 x).snd) C)
    (h : P.IsSecondSliceMap S.targets (boundedPair z) Ψ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l l' (J J' : S.pairs.secondJets) w w' (g : secondGaugeGroup T)
      (y : boundedSolutions P K), ‖l‖ ≤ δ → ‖J‖ ≤ δ → ‖J'‖ ≤ δ → S.pairs.IsSecondJet J.1 w →
        S.pairs.IsSecondJet J'.1 w' → Ψ (l, J) = 0 → Ψ (l', J') = 0 →
          boundedPair y = boundedPair z + (l, w) → boundedPair (g • y) = boundedPair z + (l', w') →
            l = l' ∧ J = J' := by
  obtain ⟨C', hC'⟩ := he.exists_isSobolevPiece_univ
  obtain ⟨δ, hδ, h2⟩ := exists_forall_eq_one_stretch (u := (boundedPair z).2) he.isExhaustion
    z.1.isSolution.isField.1 (hC.mono ((le_max_left C C').trans le_self_add))
    (S.pairs.isEmbedded (hC'.mono Subset.rfl (le_max_right C C'))) hG hK' h1 (boundedPair z).1
  obtain ⟨r, hr, h2⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h2
  refine ⟨min δ r, lt_min hδ hr, fun l l' J J' w w' g y hl hJδ hJδ' hJ hJ' h0 h0' hy hy' => ?_⟩
  obtain rfl : l = l' := add_left_cancel (a := (boundedPair z).1)
    ((congrArg Prod.fst hy).symm.trans (congrArg Prod.fst hy'))
  have hz := z.1.isSolution.isField
  have hb {y : boundedSolutions P K} {w : M → PairSpace}
      (hy : boundedPair y = boundedPair z + (l, w)) : ∃ C, ∀ x, ‖w x‖ ≤ C := by
    obtain ⟨a, ha⟩ := y.1.isSolution.isField.2
    obtain ⟨b, hb⟩ := hz.2
    have h3 : w = (boundedPair y).2 - (boundedPair z).2 :=
      eq_sub_of_add_eq' (congrArg Prod.snd hy).symm
    exact ⟨a + b, fun x => (congrArg norm (congrFun h3 x)).trans_le
      (norm_sub_le_of_le (ha x) (hb x))⟩
  have hg : IsGaugeBetween T (boundedPair z).2 w w' fun x => (g.1.1 x : ℂ) :=
    ⟨g.1.2.1, fun x => (g.1.1 x).norm_coe,
      (congrArg _ (congrArg Prod.snd hy)).symm.trans (congrArg Prod.snd hy')⟩
  have hg1 := h2 (x := (boundedPair z).1 + l) (by simpa using hl.trans (min_le_right _ _)) w w' J J'
    hJ hJ' (hJδ.trans (min_le_left _ _)) (hJδ'.trans (min_le_left _ _))
    (isSolution_of_eq_zero hterm hs (z := boundedPair z) hz h h0 hJ (hb hy)).2
    (isSolution_of_eq_zero hterm hs (z := boundedPair z) hz h h0' hJ' (hb hy')).2 _ hg
    (he.memLp_sub_one hC ((memLp_congr_ae hJ.fst.fst_ae_eq).1 (Lp.memLp _))
      ((memLp_congr_ae hJ'.fst.fst_ae_eq).1 (Lp.memLp _)) hg)
  have h3 := hg.gauge_eq
  rw [hg1] at h3
  obtain rfl := add_left_cancel ((gauge_one _).symm.trans h3)
  exact ⟨rfl, hJ.eq hJ'⟩

omit [P.IsInvariant K] [NormedSpace ℝ Λ] in
/-- Translates by variations of class `L²_2`. -/
theorem isTranslate_toJet_iff {z y : Λ × (M → PairSpace)} {l : Λ} {J : S.pairs.secondJets} :
    S.theory.IsTranslate z (l, S.pairs.toJet J) y ↔
      ∃ w, S.pairs.IsSecondJet J.1 w ∧ y = z + (l, w) :=
  exists_congr fun _ => and_congr_left fun _ =>
    ⟨fun h => h.isSmooth.isSecondJet (J := J) h.fst_ae_eq, fun h => h.fst⟩

/-- **Monopoles near a given one** are the small zeros of the slice map. -/
theorem exists_isTranslateChart (hE : finrank ℝ E = 4) (he : IsEndSystem τ e)
    (hG : MetricFrame.IsSmoothFamily P.metric) (hK' : IsCompact K')
    (h1 : ∀ l, ∀ x ∉ K', (P.metric l).toFun x = 1) (hP : IsGaugeInvariant P)
    (hterm : ∀ l v x, (P.term l v x).fst 0 = 0)
    (hs : ∀ l v, S.pairs.IsSmooth v → S.targets.IsSmooth (P.term l v)) (z : boundedSolutions P K)
    (hC : HasPhaseGap T (fun x => ((boundedPair z).2 x).snd) C)
    (hb : S.plus.forms.IsBounded (S.plus.gradient fun x => ((boundedPair z).2 x).snd))
    (h : P.IsSecondSlice S.targets K (boundedPair z) Ψ) :
    ∃ U, IsTranslateChart (secondGaugeGroup T) (fun x y =>
      S.theory.IsTranslate (boundedPair z) (x.1, S.pairs.toJet x.2) (boundedPair y)) z Ψ U := by
  refine he.exists_isSobolevPiece_univ.elim fun C' hC' =>
    (exists_edist_le (z := z) hC').elim fun D hD =>
      (exists_forall_eq he hG hK' h1 hterm hs hC h.toIsSecondSliceMap).elim fun δ h2 =>
        isTranslateChart_of_norm_le h.contDiff ?_ (C := D) (lt_min h2.1 one_pos) ?_ ?_ ?_
  · exact h.eventually_exists.mono fun x hx h0 => (hx h0).elim fun w hw =>
      (exists_boundedPair_eq hterm hs h.toIsSecondSliceMap (l := x.1) (J := x.2) h0 hw.1 hw.2.1
        hw.2.2).imp fun y hy => isTranslate_toJet_iff.2 ⟨w, hw.1, hy⟩
  · exact fun x x' y y' hx hx' hy hy' => (isTranslate_toJet_iff.1 hy).elim fun w hw =>
      (isTranslate_toJet_iff.1 hy').elim fun w' hw' => hD x.1 x'.1 x.2 x'.2 w w' y y'
        (hx.trans (min_le_right _ _)) (hx'.trans (min_le_right _ _)) hw.1 hw'.1 hw.2 hw'.2
  · refine fun N hN => (Metric.mem_nhds_iff.1 (inter_mem hN h.eventually_exists)).elim fun ε hε =>
      (eventually_exists_eq_zero hE he hG hK' h1 hP hC hb h.toIsSecondSliceMap hε.1).mono
        fun y hy => hy.elim fun l hl => hl.elim fun J hJ => hJ.elim fun w hw => ?_
    have h3 : (l, J) ∈ Metric.ball 0 ε := mem_ball_zero_iff.2 (max_lt hw.1 hw.2.1)
    refine ((hε.2 h3).2 hw.2.2.2.1).elim fun w' hw' => ?_
    have h4 : w' = w := hw'.1.fst.section_eq hw.2.2.1.fst
    refine (exists_boundedPair_eq hterm hs h.toIsSecondSliceMap hw.2.2.2.1 hw'.1 hw'.2.1
      hw'.2.2).elim fun y' hy' => ?_
    refine ((exists_smul_eq_iff_boundedPair (z := y) (w := y')).2 ?_).elim fun g hg => ?_
    · rw [hy', h4]
      exact hw.2.2.2.2
    · exact ⟨(l, J), (hε.2 h3).1, hw.2.2.2.1, g, isTranslate_toJet_iff.2 ⟨w', hw'.1, hg ▸ hy'⟩⟩
  · exact fun x x' g y hx hx' h0 h0' hy hy' => (isTranslate_toJet_iff.1 hy).elim fun w hw =>
      (isTranslate_toJet_iff.1 hy').elim fun w' hw' =>
        have h3 := h2.2 x.1 x'.1 x.2 x'.2 w w' g y
          ((norm_fst_le x).trans (hx.trans (min_le_left _ _)))
          ((norm_snd_le x).trans (hx.trans (min_le_left _ _)))
          ((norm_snd_le x').trans (hx'.trans (min_le_left _ _))) hw.1 hw'.1 h0 h0' hw.2 hw'.2
        Prod.ext h3.1 h3.2

end FurtherProofs.MonopoleKnot
