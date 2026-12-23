/-
Every graph on coupons has a frame.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.FrameExistence
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Carry.RibbonTubes

/-!
# Frames of graphs exist

The thin neighbourhood of a frame consists of the middles of the columns round the coupons and of
the middles of the tubes round the ribbons, without the walls of the tubes.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.nonempty_graphFrame`.
-/

open CategoryTheory DGGPR DGGPR.Spanning MonoidalCategory RibbonGraphB Set SkeinStructure.GraphBasis
open scoped ContDiff

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B} {r : Fin D.graph.ribbons}

/-- The standard square is in the middle of the cube. -/
theorem square_mem_middleBox {δ : ℝ} (hδ : δ < 1 / 3) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    RibbonDiagramB.square q ∈ middleBox δ :=
  ⟨⟨⟨by norm_num [RibbonDiagramB.square], by norm_num [RibbonDiagramB.square]⟩,
    show (0 : ℝ) < 1 / 4 + q.1 / 2 by linarith [hq.1.1],
    show 1 / 4 + q.1 / 2 < (1 : ℝ) by linarith [hq.1.2]⟩,
    show δ < 1 / 3 + q.2 / 3 by linarith [hq.2.1], show 1 / 3 + q.2 / 3 < 1 - δ by
      linarith [hq.2.2]⟩

/-- **A graph has a frame** in an open set that holds it with short vertical tubes at the free
ends, if every ribbon has a base on a coupon. -/
theorem nonempty_graphFrame (hbase : ∀ r, ∃ e c top, (r, e) ∈ D.graph.legs c top)
    {N : Set (ℝ × ℝ × ℝ)} (hN : IsOpen N) (hD : D.support ∩ openCube ⊆ N)
    (hend : ∀ top, ∀ a ∈ (if top then B else A).pts, ∃ Q ε, IsOpen Q ∧ a.1 ∈ Q ∧ 0 < ε ∧
      ∀ q ∈ Q, ∀ t ∈ Ioo (0 : ℝ) 1, |t - level top| < ε → ((q.1, q.2, t) : ℝ × ℝ × ℝ) ∈ N)
    (K : CouponColumns D (N ∩ openCube)) : Nonempty (GraphFrame D (N ∩ openCube)) := by
  classical
  have hann : ∀ r, D.graph.annular r = false := fun r => by
    obtain ⟨e, c, top, h⟩ := hbase r
    by_contra h'
    exact D.graph.annular_not_leg r e c top (by simpa using h') h
  have hmid : middleBox K.δ ⊆ column := fun p hp =>
    ⟨⟨Ioo_subset_Icc_self hp.1.1, Ioo_subset_Icc_self hp.1.2⟩,
      by linarith [hp.2.1, K.δ_pos], by linarith [hp.2.2, K.δ_pos]⟩
  -- the middles of the columns
  set G : Set (ℝ × ℝ × ℝ) := ⋃ c, K.region c '' middleBox K.δ with hG
  have hGo : IsOpen G := isOpen_iUnion fun c => isOpen_image_of_det3_pos (K.region_chart c).1
    (K.region_chart c).2.2.1 (K.region_chart c).2.2.2.2.2 (isOpen_middleBox _)
    (hmid.trans (K.region_chart c).2.1)
  have hGp : ∀ c, ∀ q ∈ unitSquare, D.plaque c q ∈ G := fun c q hq => by
    rw [← K.plaque_eq c q hq]
    exact mem_iUnion.2 ⟨c, _, square_mem_middleBox K.δ_lt hq, rfl⟩
  choose f hf using fun r => exists_isTubeTime hGo hGp (hbase r)
  obtain ⟨O, hO, hON, hDO⟩ := exists_support_subset hN hD hend
  obtain ⟨w, U, tube, hw, hchart, hax, hrest, hinj⟩ := exists_tubes hO hDO hGo hf hann
  have htc : ∀ r, Continuous (tube r) := fun r => by
    rw [(hw r).2]
    exact (contDiff_strandTube contDiff_orientedStrand contDiff_orientedFraming).continuous.comp
      (contDiff_columnScale (hf r).smooth).continuous
  have hCo : ∀ r, IsOpen (tube r '' tubeCore D r) := fun r =>
    isOpen_image_of_det3_pos (hchart r).1 (hchart r).2.2.1 (hchart r).2.2.2.2.2
      (isOpen_tubeCore r) ((tubeCore_subset r).trans (hchart r).2.1)
  -- the walls of the tubes
  set Wall : Set (ℝ × ℝ × ℝ) :=
    ⋃ r, tube r '' (tubeHull D r \ {p | (p.1, p.2.1) ∈ openSquare}) with hWall
  have hWc : IsClosed Wall := (isCompact_iUnion fun r => ((isCompact_cylinder _ _).diff
    ((isOpen_Ioo.prod isOpen_Ioo).preimage (continuous_fst.prodMk continuous_snd.fst))).image
      (htc r)).isClosed
  set V : Set (ℝ × ℝ × ℝ) := (G ∪ ⋃ r, tube r '' tubeCore D r) \ Wall with hV
  have hnw : ∀ r, ∀ p ∈ tubeHull D r, (p.1, p.2.1) ∈ openSquare → tube r p ∉ Wall :=
    fun r p hp hpo h => by
      obtain ⟨r', q, ⟨hq, hqo⟩, e⟩ := mem_iUnion.1 h
      obtain ⟨-, rfl⟩ := hinj r' r q hq p hp e
      exact hqo hpo
  have hVt : ∀ r, ∀ p ∈ tubeBox D r, tube r p ∈ V ↔ (p.1, p.2.1) ∈ openSquare := fun r p hp => by
    refine ⟨fun h => ?_, fun h => ⟨?_, hnw r p (tubeBox_subset hp) h⟩⟩
    · by_contra hn
      exact h.2 (mem_iUnion.2 ⟨r, p, ⟨tubeBox_subset hp, hn⟩, rfl⟩)
    · by_cases hz : p.2.2 ∈ tubeMiddle D r
      · exact Or.inr (mem_iUnion.2 ⟨r, p, ⟨h, hz⟩, rfl⟩)
      · exact Or.inl (hrest r p hp hz)
  have hsub : O ∩ openCube ⊆ N ∩ openCube := fun p hp => ⟨hON hp, hp.2⟩
  refine ⟨{
    toCouponColumns := K
    V := V
    tube := tube
    tubeDom := U
    isOpen_V := (hGo.union (isOpen_iUnion hCo)).sdiff hWc
    V_subset := ?_
    support_subset := ?_
    V_end := ?_
    tube_chart := fun r => ⟨(hchart r).1, (hchart r).2.1, (hchart r).2.2.1, (hchart r).2.2.2.1,
      (hchart r).2.2.2.2.1.mono_right hsub, (hchart r).2.2.2.2.2⟩
    tube_mem := hVt
    tube_disjoint := fun r r' hne => Set.disjoint_left.2 ?_
    tube_shape := ?_
    face_limit := ?_
    capture := ?_
    cover := ?_ }⟩
  · rintro x ⟨hx | hx, -⟩
    · obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hx
      exact (K.region_chart c).2.2.2.2.1 ((K.region_chart c).2.1 (hmid hp))
    · obtain ⟨r, p, hp, rfl⟩ := mem_iUnion.1 hx
      exact hsub ((hchart r).2.2.2.2.1 ((hchart r).2.1 (tubeCore_subset r hp)))
  · rintro x ⟨hx, hcube⟩
    refine ⟨?_, fun h => ?_⟩
    · rcases mem_support_iff_orientedStrand.1 hx with ⟨r, s, hs, rfl⟩ | ⟨c, q, hq, rfl⟩
      · refine ((hf r).cover s hs fun e he es => ?_).imp id ?_
        · obtain ⟨top, a, -, -, -, e', -⟩ := exists_verticalEnd he
          rw [es, e'] at hcube
          have := hcube.2
          revert this
          cases top <;> simp [level]
        · rintro ⟨z, hz, rfl⟩
          refine mem_iUnion.2 ⟨r, (1 / 2, 1 / 2, z), ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num,
            by norm_num⟩, hz⟩, ?_⟩
          rw [(hw r).2, framedColumn, Function.comp_apply, columnScale_middle, strandTube_axis]
      · exact Or.inl (hGp c q hq)
    · obtain ⟨r, q, ⟨hq, hqo⟩, rfl⟩ := mem_iUnion.1 h
      obtain ⟨h1, h2⟩ := hax r q hq hx
      refine hqo ?_
      rw [mem_ofPred_eq, h1, h2]
      exact ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  · intro top a ha
    obtain ⟨⟨r, e⟩, hb, hstr⟩ := D.boundary_covered top a ha
    obtain ⟨top', a', ha', c₀, hc₀, hend', hnear⟩ := (hf r).exists_freeHeights (hbase r) hb
    have e' := hend'.symm.trans ((orientedStrand_level r e).trans hstr)
    simp only [Prod.mk.injEq] at e'
    obtain rfl : top' = top := by
      have := e'.2.2
      revert this
      cases top' <;> cases top <;> simp [level]
    obtain rfl : a' = a :=
      (if top' then B else A).position_injective a' ha' a ha (Prod.ext e'.1 e'.2.1)
    obtain ⟨Q, hQo, haQ, hQ⟩ := exists_level_nhd (hw r).1 hc₀ a'.1
      ((if top' then B else A).framing_ne_zero a' ha')
    obtain ⟨z₁, hz₁, hv⟩ := hnear 1 one_pos
    have hh : Continuous fun z => (orientedStrand D r (f r z)).2.2 :=
      (contDiff_orientedStrand.continuous.comp (hf r).smooth.continuous).snd.snd
    have h1 : (orientedStrand D r (f r z₁)).2.2 ∈ Ioo (0 : ℝ) 1 :=
      (orientedStrand_mem_openCube_of_mem_Ioo ((hf r).mem_Ioo z₁ (Or.inr hz₁))).2
    have hL : ∀ t ∈ Ioo (0 : ℝ) 1, t ≠ level top' := fun t ht => by
      cases top'
      · exact ht.1.ne'
      · exact ht.2.ne
    refine ⟨Q, |(orientedStrand D r (f r z₁)).2.2 - level top'|, hQo, haQ,
      abs_pos.2 (sub_ne_zero.2 (hL _ h1)), fun q hq t ht hte => ?_⟩
    obtain ⟨z, hz, hzt, hzz⟩ : ∃ z ∈ tubeMiddle D r, (orientedStrand D r (f r z)).2.2 = t ∧
        (if e = D.graph.dir r then z₁ ≤ z else z ≤ z₁) := by
      have he : (orientedStrand D r (f r (if e = D.graph.dir r then 3 else -2))).2.2 =
          level top' := by
        rw [(hf r).free e hb, hend']
      obtain ⟨z, hz, hzt⟩ := intermediate_value_uIcc hh.continuousOn (show t ∈ uIcc
          (orientedStrand D r (f r z₁)).2.2
          (orientedStrand D r (f r (if e = D.graph.dir r then 3 else -2))).2.2 by
        rw [he, mem_uIcc]
        cases top'
        · rw [show level false = 0 from if_neg Bool.false_ne_true, sub_zero, sub_zero,
            abs_of_pos ht.1, abs_of_pos h1.1] at hte
          exact Or.inr ⟨ht.1.le, hte.le⟩
        · rw [show level true = 1 from if_pos rfl, abs_of_neg (by linarith [ht.2]),
            abs_of_neg (by linarith [h1.2])] at hte
          exact Or.inl ⟨by linarith, ht.2.le⟩)
      have hne : z ≠ if e = D.graph.dir r then 3 else -2 := fun h => hL t ht (by
        rw [← hzt, ← he, h])
      rw [tubeMiddle_of_isFree (hbase r) hb] at hz₁ ⊢
      split_ifs at hz hne hz₁ ⊢
      · rw [uIcc_of_le hz₁.2.le] at hz
        exact ⟨z, ⟨hz₁.1.trans_le hz.1, hz.2.lt_of_ne hne⟩, hzt, hz.1⟩
      · rw [uIcc_of_ge hz₁.1.le] at hz
        exact ⟨z, ⟨hz.1.lt_of_ne' hne, hz.2.trans_lt hz₁.2⟩, hzt, hz.2⟩
    obtain ⟨k1, k2, k3, k4, k5, k6, -⟩ := hv z (Or.inr hz) hzz
    obtain ⟨p, hp, hpz, e⟩ := hQ q hq _ _ (f r) z k1 k2 k3 k4 k5 k6
    rw [← hzt, ← e, ← (hw r).2]
    exact (hVt r p ⟨⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩, Or.inr (hpz ▸ hz)⟩).2 hp
  · rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', e⟩
    exact hne (hinj r' r p' (tubeBox_subset hp') p (tubeBox_subset hp) e).1.symm
  · intro r
    have h := ribbonPoints_framedColumn (r := r) (L := Icc (-1 : ℝ) 2 ∪ tubeMiddle D r) (hw r).1
      (hf r).smooth (hf r).deriv_pos (hf r).mem_Ioo fun p hp hpz hs =>
        hax r p (tubeBox_subset ⟨hp, hpz⟩) (by rwa [(hw r).2])
    rwa [← (hw r).2] at h
  · intro r e he η hη
    obtain ⟨top, a, -, c₀, -, hend', hnear⟩ := (hf r).exists_freeHeights (hbase r) he
    obtain ⟨z₀, hz₀, hv⟩ := hnear η hη
    refine ⟨z₀, hz₀, fun p hp hpz => ?_⟩
    obtain ⟨-, -, k3, k4, k5, -, k7⟩ := hv p.2.2 hp.2 hpz
    rw [← orientedStrand_level, hend', (hw r).2, framedColumn, Function.comp_apply, columnScale,
      strandTube_height k4 k5 (by rw [k3])]
    exact k7
  · intro c p hp h
    rcases h.1 with h | h
    · obtain ⟨c', q, hq, e⟩ := mem_iUnion.1 h
      obtain rfl : c' = c := by
        by_contra hne
        exact Set.disjoint_left.1 (K.region_disjoint hne) ⟨q, hmid hq, rfl⟩ ⟨p, hp, e.symm⟩
      exact Or.inl ((K.region_chart c').2.2.2.1 ((K.region_chart c').2.1 (hmid hq))
        ((K.region_chart c').2.1 hp) e ▸ hq)
    · exact Or.inr (mem_iUnion.1 h)
  · rintro x ⟨hx | hx, -⟩
    · obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hx
      exact Or.inl ⟨c, p, ⟨(hmid hp).1, by linarith [hp.2.1, K.δ_pos],
        by linarith [hp.2.2, K.δ_pos]⟩, rfl⟩
    · exact Or.inr (mem_iUnion.1 hx)

end FurtherTheorems.GeneralisedOrbifolds

end
