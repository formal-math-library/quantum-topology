/-
The map to the split model of a long neck, with its values away from the neck.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.Transfer
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.StabPathExists

/-!
# A fixed long neck

The path of a long neck is carried from the disjoint union of the surface and the torus by a map
that glues the point of the torus to every tuple away from the neck.  The models of a long neck are
stated without this property; here they are constructed again with it, so that longer necks can be
compared with one of them.

## Main results

* `FurtherTheory.FloerNaturality.eventually_exists_isFixedMap`: the map.
* `FurtherTheory.FloerNaturality.exists_eventually_isFixedMap`: the models.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff NNReal

noncomputable section

namespace FurtherTheory.FloerNaturality

open FloerAnalysis FloerAnalysis.Stab FloerAnalysis.PairBlend

variable {D : PointedDiagram} {A : AnalyticData D} {J : MinusContinuation.DiagramPath D}
  (S : StabSetup D A J)

/-- **The map to the model of a long neck exists with its values away from the neck**: for all small
`t` it glues the point of the torus to every outer tuple. -/
theorem eventually_exists_isFixedMap {B : ℝ} (hB : 0 ≤ B)
    {O : Set (SymmetricProductSpace D.Surface D.d)} (hO : IsOpen O) {m : ℕ}
    (hsplit : ∀ x ∈ O, ∃ (b : D.Surface) (x₃ : SymmetricProductSpace D.Surface m),
      points x = b ::ₘ points x₃ ∧ (b ∈ (S.coord.coord 0).source ∧ ‖S.coord.coord 0 b‖ < 1) ∧
        ∀ a ∈ points x₃, a ∈ farSide S.coord) (hm : D.d = m + 1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (c : BoundaryCoordinates D.Surface 1)
      (hc : (c.coord 0).target = ball 0 4)
      (hdis : Disjoint (c.coord 0).source
        (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))
      (β : ℂ → ℝ) (J' : MinusContinuation.DiagramPath (modelDiagram D c hc hdis)),
      IsShrunkCoordinate c S.coord (t ^ 20) → IsNeckCutoff β B (t ^ 5) →
      IsThetaPath c S.coord (t ^ 5) (t ^ 20) β O J J' →
      ∃ Θ, IsNeckMap S O t c hc hdis β J' Θ ∧
        IsFixedMap c S.coord (t ^ 20) (t ^ 5) β O J J' Θ := by
  obtain ⟨ε, M, hrange⟩ := exists_isPairRange hB
  set C := ε⁻¹ + M + 1 with hC
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min (1 / 8) (1 / (|C| + 1)) by positivity)]
    with t ht c hc hdis β J' hs hβ hJ'
  obtain ⟨ht0, ht1⟩ := ht
  have ht8 : t < 1 / 8 := ht1.trans_le (min_le_left _ _)
  have htC : (|C| + 1) * t ≤ 1 := by
    have := ht1.le.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hp : ∀ n : ℕ, 1 ≤ n → t ^ n ≤ t := fun n hn => by
    simpa using pow_le_pow_of_le_one ht0.le (by linarith) hn
  have h205 : t ^ 20 = t ^ 5 * t ^ 15 := by rw [← pow_add]
  have h53 : t ^ 5 = t ^ 3 * t ^ 2 := by rw [← pow_add]
  have hsmall : 8 * t ^ 20 ≤ t ^ 5 := by
    rw [h205]; nlinarith [hp 15 (by norm_num), pow_pos ht0 5]
  have hl : 8 * t ^ 20 ≤ 1 := by linarith [hp 20 (by norm_num)]
  have hr3 : 2 * t ^ 5 ≤ t ^ 3 := by
    rw [h53]; nlinarith [hp 2 (by norm_num), pow_pos ht0 3]
  have h3 : t ^ 3 < 1 := by linarith [hp 3 (by norm_num)]
  have hscale : IsPairScale B ε M (t ^ 20 / 4) (t ^ 5) β := by
    refine ⟨hrange, by positivity, hβ, ?_, by linarith [hp 5 (by norm_num)]⟩
    have hCt : C * t ^ 15 ≤ 1 := by
      refine le_trans ?_ htC
      calc C * t ^ 15 ≤ (|C| + 1) * t ^ 15 :=
            mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left (hp 15 (by norm_num)) (by positivity)
    calc 4 * C * (t ^ 20 / 4) = t ^ 5 * (C * t ^ 15) := by ring
      _ ≤ t ^ 5 := mul_le_of_le_one_right (by positivity) hCt
  have hr4 : 2 * t ^ 5 < 4 := by linarith
  have hl4 : 4 * t ^ 20 ≤ 1 := by linarith [hs.pos]
  have hlr : 4 * t ^ 20 ≤ t ^ 5 := by linarith [hs.pos]
  obtain ⟨Θ₂, hs₂, ht₂, hv₂, hsm₂, hsm₂', hpts₂, hJ₂⟩ :=
    hs.exists_innerMap hm hscale hsmall hl hO hsplit
  obtain ⟨Θ, h, hE₂⟩ := exists_isTupleMap hs hlr hr4 hl4 hs₂ ht₂ hv₂ hsm₂ hsm₂'
  have hJI : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, Scaling.scaleToI 1 (Scaling.modelMap (J s x)) = J s x :=
    fun s hs x => scaleToI_one_of_isPath S.good.1 hs x
  have hold : ∀ x ∈ outerTuples (d := D.d) S.coord (t ^ 5), ∀ a ∈ points x,
      a ∈ (oldMap c).source := fun x hx a ha =>
    mem_oldMap_source_of_mem_outerTuples hs hlr hr4 hx ha
  have hne : ∀ e ∈ crossNbhd 1, e ∈ (newMap c).source := fun e he =>
    (mem_newMap_source_crossNbhd hs.target he).1
  have hcases : ∀ y ∈ Θ.source, (∃ x ∈ outerTuples S.coord (t ^ 5), ∃ e ∈ crossNbhd 1,
      y = sumTuple x e) ∨ y ∈ Θ₂.source := by
    intro y hy
    rw [h.source_eq] at hy
    obtain ⟨⟨x, e⟩, ⟨hx | hx, he⟩, rfl⟩ := hy
    · exact Or.inl ⟨x, hx, e, he, rfl⟩
    · exact Or.inr (hs₂ ▸ mem_image_of_mem _
        (show (x, e) ∈ innerTuples S.coord O ×ˢ crossNbhd 1 from ⟨hx, he⟩))
  have hinter : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ Θ.source, ∀ v : Fin (D.d + 1) → ℂ,
      mfderiv 𝓘(ℝ, Fin (D.d + 1) → ℂ) 𝓘(ℝ, Fin (D.d + 1) → ℂ) Θ y (sumPath J s y v) =
        J' s (Θ y) (mfderiv 𝓘(ℝ, Fin (D.d + 1) → ℂ) 𝓘(ℝ, Fin (D.d + 1) → ℂ) Θ y v) := by
    intro s hs' y hy v
    rcases hcases y hy with ⟨x, hx, e, he, rfl⟩ | hy
    · exact h.intertwines_outer ⟨hJ'.eq_I, hJ'.eq_prod, hJ'.eq_I_of_two,
        fun _ _ _ _ _ _ h => absurd h (notMem_empty _)⟩ hJI s hs' x hx e he v
    · rw [(hE₂.eventuallyEq_of_mem (Θ₂.open_source.mem_nhds hy)).mfderiv_eq, hE₂ hy]
      exact hJ₂ J J' hJ' hJI s hs' y hy v
  refine ⟨Θ, ⟨h.contMDiffOn, h.contMDiffOn_symm, hinter,
    fun y hy => (h.torus_iff hs hlr hr4 hl4 hy).1, fun y hy => (h.torus_iff hs hlr hr4 hl4 hy).2,
    h.map_generator hs hr4, ?_, ?_, ?_, ?_, ?_⟩, ⟨h, hinter⟩⟩
  · intro y hy q hq hcl
    have hin : oldMap c q ∉ innerSide c S.coord 1 := fun h => hcl (subset_closure h)
    rcases hcases y hy with ⟨x, hx, e, he, rfl⟩ | hy
    · rw [h.eq_glue x hx e he]
      show oldMap c q ∈ points (gluePoint (oldMap c) (x, newMap c e)) ↔
        Sum.inl q ∈ points (gluePoint (sumOld D.Surface) (x, Sum.inr e))
      rw [points_gluePoint, points_gluePoint]
      simp only [Multiset.mem_cons, Multiset.mem_map]
      constructor
      · rintro (h | ⟨a, ha, h⟩)
        · exact absurd (h ▸ Or.inl ((newMap c).map_source (hne e he))) hin
        · exact Or.inr ⟨a, ha, congrArg Sum.inl ((oldMap c).injOn (hold x hx a ha) hq h)⟩
      · rintro (h | ⟨a, ha, h⟩)
        · exact absurd h Sum.inl_ne_inr
        · exact Or.inr ⟨a, ha, congrArg (oldMap c) (Sum.inl_injective h)⟩
    · rw [hE₂ hy]
      exact hpts₂ y hy q hq hin
  · intro y hy
    rw [h.source_eq] at hy
    obtain ⟨⟨x, e⟩, ⟨-, he⟩, rfl⟩ := hy
    exact ⟨x, e, he, rfl⟩
  · exact fun x hx e he => h.mem_source hx he
  · intro y hy hsum
    set Φ := splitChart (d := D.d) (outerPiece c S.coord (t ^ 3))
      (isOpen_innerSide c S.coord (t ^ 3)) (disjoint_outerPiece_innerSide c S.coord _)
    obtain ⟨⟨x, z⟩, hxz, rfl⟩ : ∃ p ∈ Φ.source, Φ p = y := ⟨_, Φ.map_target hy, Φ.right_inv hy⟩
    obtain ⟨hxs, hz⟩ := (mem_splitChart_source _ _ _).1 hxz
    have hx : x ∈ outerTuples S.coord (t ^ 5) := fun a ha =>
      (notMem_disc_iff hs.target₀ hr4).2 fun ha' => lt_of_not_ge fun hle =>
        (hs.mem_outerPiece_source (by linarith [hs.pos]) (by linarith)).1 (hxs a ha)
          ⟨ha', hle.trans hr3⟩
    have hpts : points (Φ (x, z)) = z ::ₘ (points x).map (oldMap c) := by
      rw [show Φ (x, z) = gluePoint (outerPiece c S.coord (t ^ 3)) (x, z) from rfl,
        points_gluePoint, coe_outerPiece]
    rw [torusSum_eq_self hpts fun w hw => ?_] at hsum
    · have hzT : z ∈ (newMap c).target := by
        by_contra hzT
        exact notMem_punctureDisc_of_mem_crossNbhd one_le_two hsum (image_mono
          (closedBall_subset_closedBall (show (1 / 4 : ℝ) ≤ 3 by norm_num))
          (hs.pinchMap_mem_closedBall hβ hlr hzT))
      rw [← (newMap c).right_inv hzT, pinchMap_newMap c _ ((newMap c).map_target hzT)] at hsum
      rw [h.target_eq]
      refine Or.inl ⟨(x, (newMap c).symm z), ⟨hx, hsum⟩, ?_⟩
      refine SymmetricProductSpace.ext ?_
      rw [points_gluePoint, hpts, (newMap c).right_inv hzT]
    · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hw
      exact hs.pinchMap_eq_center hβ hlr (hold x hx a ha) fun ha' =>
        ((notMem_disc_iff hs.target₀ hr4).1 (hx a ha) ha').le
  · intro y h2 hmap hsum
    rw [h.target_eq]
    exact Or.inr ⟨h2, hmap, hsum⟩

/-- An open set `O` of tuples with one point in the unit disc of the coordinate `c₀`, the others
being far from the disc and a tuple at which the cut-off `χ₃` is one.  The cut-off vanishes off a
compact set `K₃` of tuples of distinct points that are far from the disc and not in `Mk`. -/
structure IsOthersCutoff {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    [Nonempty X] (c₀ : BoundaryCoordinates X 1) (Mk : Set X) {d m : ℕ}
    (χ₃ : SymmetricProductSpace X m → ℝ) (K₃ : Set (SymmetricProductSpace X m))
    (O : Set (SymmetricProductSpace X d)) : Prop where
  /-- The cut-off is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, ℝ) ∞ χ₃
  /-- Its values are in the unit interval. -/
  mem_Icc : ∀ x, χ₃ x ∈ Icc (0 : ℝ) 1
  /-- It vanishes off the compact set. -/
  eq_zero : ∀ x ∉ K₃, χ₃ x = 0
  /-- The set is compact. -/
  isCompact : IsCompact K₃
  /-- Its tuples are of distinct points. -/
  nodup : ∀ x ∈ K₃, (points x).Nodup
  /-- Their points are far from the disc and not in `Mk`. -/
  far : ∀ x ∈ K₃, ∀ a ∈ points x, a ∈ farSide c₀ ∧ a ∉ Mk
  /-- The set of tuples is open. -/
  isOpen : IsOpen O
  /-- Its tuples have one point in the unit disc. -/
  split : ∀ x ∈ O, ∃ (b : X) (x₃ : SymmetricProductSpace X m), points x = b ::ₘ points x₃ ∧
    (b ∈ (c₀.coord 0).source ∧ ‖c₀.coord 0 b‖ < 1) ∧ χ₃ x₃ = 1 ∧ ∀ a ∈ points x₃, a ∈ farSide c₀

/-- **Long necks exist with the values of the map**, for a given open set about the crossing tuples;
the marked points are those of the data off the neck and one point of the neck. -/
theorem exists_eventually_isFixedMap {m : ℕ} (hm : D.d = m + 1)
    {χ₃ : SymmetricProductSpace D.Surface m → ℝ} {K₃ : Set (SymmetricProductSpace D.Surface m)}
    {O : Set (SymmetricProductSpace D.Surface D.d)}
    (h : IsOthersCutoff S.coord (A.marked ∪ closure S.guard) χ₃ K₃ O) :
    ∃ (B : ℝ) (K : ℝ≥0) (χ : AngleTorus → ℝ), (∀ e ∈ crossNbhd (3 / 2), χ e = 1) ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ (c : BoundaryCoordinates D.Surface 1)
        (hc : (c.coord 0).target = ball 0 4)
        (hdis : Disjoint (c.coord 0).source
          (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))
        (β : ℂ → ℝ) (A' : AnalyticData (modelDiagram D c hc hdis))
        (J' : MinusContinuation.DiagramPath (modelDiagram D c hc hdis))
        (Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
          (SymmetricProductSpace (ModelSurface c) (D.d + 1))),
        IsNeckModel S B K χ O t c hc hdis β A' J' Θ ∧
          IsFixedMap c S.coord (t ^ 20) (t ^ 5) β O J J' Θ ∧
          A'.marked = modelMarked c A.marked := by
  classical
  obtain ⟨g₀, k₀, d, hd₁, hd, Srf, hty, lo, up, wb, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ := D
  obtain rfl : d = m + 1 := hm
  obtain ⟨hχ₃, hχ₃I, hχ₃0, hK₃, hnd, hfarMk, hOo, hO⟩ := h
  have : CompactSpace Srf := hty.compactSpace
  obtain ⟨J₀, ⟨hMk, -, -, -, -, -, hg⟩, -⟩ := A.exists_isNearlySymmetric
  set c₀ := S.coord with hc₀
  have hJI : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : SymmetricProductSpace Srf (m + 1),
      (∃ a ∈ points x, a ∈ (c₀.coord 0).source) → ∀ v : Fin (m + 1) → ℂ,
        J s x v = Complex.I • v :=
    fun s hs x hx => S.good.1.2.1 s hs x (S.mem_nearDiagonal x hx)
  obtain ⟨χ, hχ, hχI, hχ0, hχ1⟩ := exists_torusCutoff
  obtain ⟨κ, hκ, hκI, hκ0, hκ1⟩ := exists_punctureCutoff
  obtain ⟨B, hB, hcut⟩ := exists_neckCutoff
  obtain ⟨μ, M, hμ, h1, hsizes⟩ := exists_neckSize (c₀ := c₀) S.target hg
  obtain ⟨K, hK⟩ := exists_area_le_of_split c₀ S.target A.metric hg AngleTorus.flatMetric
    AngleTorus.flatMetric_mul_I
  obtain ⟨C, hC, hzones⟩ := eventually_isNeckZone (c₀ := c₀) hB hχ₃ hχ₃I hχ₃0 hK₃ hnd
    (fun x hx a ha => (hfarMk x hx a ha).1) hκ hκI hκ0
  have hT : ∀ (a : ℝ) (n : ℕ) (b : ℝ), n ≠ 0 → 0 < b → ∀ᶠ t : ℝ in 𝓝[>] 0, a * t ^ n < b :=
    fun a n b hn hb => (tendsto_nhdsWithin_of_tendsto_nhds
      ((by fun_prop : Continuous fun t : ℝ => a * t ^ n).tendsto' 0 0
        (by simp [hn]))).eventually (Iio_mem_nhds hb)
  refine ⟨B, K + 1, χ, hχ1, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hzones,
    hT (32 * M * C) 10 μ (by norm_num) hμ,
    hT ((m + 2) * 256 / μ * (C + B + 1) ^ 2) 19 1 (by norm_num) one_pos,
    eventually_exists_isFixedMap S hB hOo
      (fun x hx => let ⟨b, x₃, h, h', _, h''⟩ := hO x hx; ⟨b, x₃, h, h', h''⟩) rfl,
    eventually_notMem_annulus (c₀ := c₀) hMk,
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with t (ht : 0 < t)
    hzone hsmall₁₀ hsmall₁₉ hmap hann (ht2 : t < 1 / 2)
  have ht1 : t ^ 20 ≤ 1 := pow_le_one₀ ht.le (by linarith)
  obtain ⟨c, hc, hpt⟩ := exists_isShrunkCoordinate c₀ S.target (pow_pos ht 20) ht1
  obtain ⟨β, hβ⟩ := hcut (t ^ 5) (pow_pos ht 5) (pow_le_one₀ ht.le (by linarith))
  obtain ⟨hz, htwist⟩ := hzone c β hc hβ
  have hsmall : ∀ q ∈ zoneCore (t ^ 5) K₃, 32 * M * ‖neckTwist χ₃ κ (t ^ 20) β q‖ ≤ μ :=
    fun q hq => by
      nlinarith [htwist q hq, zero_le_one.trans h1.2, norm_nonneg (neckTwist χ₃ κ (t ^ 20) β q)]
  have hsub : (c.coord 0).source ⊆ (c₀.coord 0).source := fun x hx => ((hc.mem_source x).1 hx).1
  have hdis := S.disjoint.mono_left hsub
  obtain ⟨g', hg', hold, hnew, harea⟩ := hK (t ^ 20) (pow_pos ht 20) ht1 c hc.target
    fun x hx => ⟨hsub hx, hc.coord_eq x hx⟩
  obtain ⟨hbase, hdata, hmeet, hcl⟩ := isNearlySymmetric_neckBasePath (χ := χ) _ c
    hc.target hdis A (fun x ⟨a, ha, hac⟩ => S.mem_nearDiagonal x ⟨a, ha, hsub hac⟩) hχ hχI hχ0
    hg' hold S.good.1
  have hsize := fun q (hq : q ∈ zoneCore (t ^ 5) K₃) =>
    hz.metricSize_mem hold hnew h1 hsizes hq
  have hMN : ∀ q ∈ zoneCore (t ^ 5) K₃,
      8 * M * ‖neckTwist χ₃ κ (t ^ 20) β q‖ < μ := fun q hq => by
    linarith [hsmall q hq]
  have hpath := hz.isNearlySymmetricPathFor_stabPath S.mem_nearDiagonal hbase hg' hμ
    fun q hq => ⟨(hsize q hq).1, (hsize q hq).2, hMN q hq⟩
  let A' : AnalyticData (modelDiagram _ c hc.target hdis) :=
    { marked := modelMarked c A.marked
      nearDiagonal := neckNearDiagonal c A.nearDiagonal \
        neckZoneChart c c₀ (t ^ 5) '' zoneCore (t ^ 5) K₃
      metric := g'
      isData :=
        ⟨hdata.1, hdata.2.1, isNearlySymmetricData_sdiff_zone _ _ _ _ _ _ _
          hz.isCompact_zoneCore hz.zoneCore_subset (fun q hq => hnd q.1 hq.1) hdata.2.2
          fun q hq a ha => hz.notMem_modelMarked (fun x hx b hb hM => (hfarMk x hx b hb).2
              (Or.inl hM)) hann hq ha⟩
      meetsEveryRegion := hmeet
      disjoint_closure := hcl.mono_left (closure_mono sdiff_subset)
      w_mem := fun i =>
        Or.inr ⟨wb i, ⟨A.w_mem i, (notMem_coord_source _ c hdis).2.2 i⟩, rfl⟩ }
  have p10 : t ^ 10 ≤ t ^ 5 := pow_le_pow_of_le_one ht.le (by linarith) (by norm_num)
  have hl15 : 4 * t ^ 20 ≤ t ^ 15 := by
    nlinarith [pow_le_pow_left₀ ht.le ht2.le 5, pow_pos ht 15]
  have p15 : t ^ 15 ≤ t ^ 4 := pow_le_pow_of_le_one ht.le (by linarith) (by norm_num)
  have p43 : t ^ 4 ≤ t ^ 3 := pow_le_pow_of_le_one ht.le (by linarith) (by norm_num)
  have p3 : t ^ 3 ≤ 3 := (pow_le_one₀ ht.le (by linarith)).trans (by norm_num)
  have h54 : 2 * t ^ 5 < t ^ 4 := by nlinarith [pow_pos ht 4]
  obtain ⟨hneck, hpunct⟩ := hz.le_metricSize hg hold hnew h1 hsizes
  set J' := stabPath c c₀ (t ^ 5) χ χ₃ κ (t ^ 20) β J
  have hJone : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : SymmetricProductSpace Srf (m + 1),
      Scaling.scaleToI 1 (Scaling.modelMap (J s x)) = Scaling.modelMap (J s x) :=
    fun s hs x => scaleToI_one_of_isPath S.good.1 hs x
  have hθ : IsThetaPath c c₀ (t ^ 5) (t ^ 20) β O J J' :=
    { eq_I := hJI
      eq_prod := fun s hs x hx e he v b =>
        hz.stabPath_gluePoint S.mem_nearDiagonal hbase hχ1 hJone hs hx he v b
      eq_I_of_two := fun s hs y h2 hann v =>
        hz.stabPath_eq_I_of_two S.mem_nearDiagonal hbase hJI hs h2 hann v
      eq_zone := fun s hs {m'} append happ q hqO hr1 hr2 hsum v a b hab => by
        have hmm : m' = m := by
          have h := congrArg Multiset.card (happ (q.1, c₀.point 0))
          rw [card_points, Multiset.card_cons, card_points] at h
          exact (Nat.succ_injective h).symm
        subst hmm
        obtain rfl : append = appendPoint := funext fun p =>
          SymmetricProductSpace.ext (by rw [happ p, points_appendPoint])
        obtain ⟨b', x₃, hx, ⟨hb₀, hb1⟩, hχ₃1, hfar⟩ := hO _ hqO
        rw [points_appendPoint] at hx
        have hcf : c₀.point 0 ∉ points x₃ := fun hc' => by
          have := norm_coord_of_mem_farSide (hfar _ hc') (c₀.point_mem 0)
          rw [c₀.coord_point 0, norm_zero] at this
          linarith
        have hb' : c₀.point 0 = b' := (Multiset.mem_cons.1
          (hx ▸ Multiset.mem_cons_self _ _)).resolve_right hcf
        rw [← hb', Multiset.cons_inj_right] at hx
        obtain rfl : q.1 = x₃ := SymmetricProductSpace.ext hx
        exact hz.stabPath_zone hκ1 s hχ₃1 hfar ⟨hr1, hr2⟩ hsum v hab }
  obtain ⟨Θ, hΘ, hfix⟩ := hmap c hc.target hdis β J' hc hβ hθ
  refine ⟨c, hc.target, hdis, β, A', J', Θ,
    ?_, hfix, rfl⟩
  refine
    { toIsNeckMap := hΘ
      pos := ht
      lt_half := ht2
      shrunk := hc
      point_eq := hpt
      cutoff := hβ
      isPath := hpath
      isInvariantI := hg'
      metric_eq := hold
      area_le := HasAreaBound.mono harea (le_add_of_nonneg_right zero_le_one)
      eq_I_band := fun s hs y ⟨a, ha, hab⟩ v => ?_
      eq_I_guard := fun s hs y ⟨a, haU, hay⟩ v =>
        hz.stabPath_eq_I_of_point S.mem_nearDiagonal hbase hs
          (disjoint_left.1 S.disjoint_guard (subset_closure haU))
          (fun x hx hax => (hfarMk x hx a hax).2 (Or.inr (subset_closure haU))) hay
          (fun x hx => S.good.1.2.1 s hs x (S.guard_nearDiagonal x ⟨a, hx, haU⟩)) v
      eq_split := fun s hs y hy v => ?_
      collapse := fun s hs y a hy h2 f hfa hfb v => ?_
      sum_holomorphic := fun s hs y h2 hyO hsum v => ?_
      neck_energy := fun s hs p v w hp hband hw => ?_
      sum_dbar := fun s hs p v w hp hw => ?_ }
  · rcases hab with hab | hab
    · exact hz.stabPath_eq_I_band S.mem_nearDiagonal hJI hbase hs hl15 (by linarith [hz.radius])
        (Or.inl p10) ⟨a, ha, hab⟩ v
    · exact hz.stabPath_eq_I_band S.mem_nearDiagonal hJI hbase hs (hl15.trans p15) (by norm_num)
        (Or.inr h54.le) ⟨a, ha, hab⟩ v
  · exact hz.stabPath_eq_split S.mem_nearDiagonal hbase hχ0 (hl15.trans (p15.trans p43))
      (h54.trans_le p43) p3 hs hy v
  · exact hz.mfderiv_map_stabPath S.mem_nearDiagonal hJI hbase hs hy h2 hfa hfb v
  · exact hz.mfderiv_torusSum_stabPath S.mem_nearDiagonal hJI hbase hκ1
      (fun x hx => let ⟨b, x₃, h, _, h', h''⟩ := hO x hx; ⟨b, x₃, h, h', h''⟩) hs h2 hyO hsum v
  · exact hz.stabPath_energy_le S.mem_nearDiagonal hJI hbase hg' hμ
      (fun q hq => ⟨(hsize q hq).1, (hsize q hq).2, hsmall q hq⟩) hs hp hband hw
  · have harea0 := factorArea_nonneg_of_path hpath hs hp hw
    have hC' : C * t ^ 10 ≤ (C + B + 1) * t ^ 10 := by gcongr; linarith
    have hl' : (B + 1) * (t ^ 20 / (t ^ 5) ^ 2) ≤ (C + B + 1) * t ^ 10 := by
      rw [show t ^ 20 / (t ^ 5) ^ 2 = t ^ 10 by field_simp]
      gcongr
      linarith
    refine (hz.stabPath_dbar_le S.mem_nearDiagonal hJI hbase hg' hμ
      (fun q hq => ⟨(hsize q hq).1, (hsize q hq).2, hsmall q hq⟩) hneck hpunct
      (fun q hq => (htwist q hq).trans hC') hl' hs hp hw harea0).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ harea0
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hsmall₁₉.le ht.le, mul_nonneg K.coe_nonneg ht.le]

end FurtherTheory.FloerNaturality

end
