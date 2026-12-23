/-
The map from the disjoint union to the model of a long neck near the split configurations.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.NeckSum
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.ThetaInner
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.ThetaTorus

/-!
# The map to the split model of a long neck

For small parameters the map at the outer tuples and the map at the inner tuples agree where both
are defined and have no further common values, so together they are one partial homeomorphism
`Θ`.  It is smooth both ways, carries the split path to the path of the model, the tori to the
tori and the generators to the generators, and its image holds the split configurations.

## Main results

* `FloerAnalysis.Stab.StabSetup.eventually_exists_isNeckMap`: the map exists for every small
  parameter.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis _root_.FloerAnalysis.Stab
open FurtherProofs.RationalSurgery
open PairBlend

/-- A tuple with a point of the torus added determines both. -/
theorem sumTuple_inj {X : Type*} [TopologicalSpace X] [Nonempty X] {d : ℕ}
    {x x' : SymmetricProductSpace X d} {e e' : AngleTorus} (h : sumTuple x e = sumTuple x' e') :
    x = x' ∧ e = e' := by
  have := injOn_gluePoint (disjoint_sumOld X)
    (x₁ := (x, Sum.inr e)) ⟨fun a _ => mem_sumOld_source a, ⟨e, rfl⟩⟩
    (x₂ := (x', Sum.inr e')) ⟨fun a _ => mem_sumOld_source a, ⟨e', rfl⟩⟩ h
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 this
  exact ⟨h₁, Sum.inr_injective h₂⟩

variable {D : PointedDiagram} {A : AnalyticData D} {J : MinusContinuation.DiagramPath D}
  (S : StabSetup D A J)

/-- **The map to the split model exists**: for all small `t` it has every property of the map of
a long neck, for a cut-off at the radius `t ^ 5` and a path that is as that map needs. -/
theorem StabSetup.eventually_exists_isNeckMap {B : ℝ} (hB : 0 ≤ B)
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
      ∃ Θ, IsNeckMap S O t c hc hdis β J' Θ := by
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
  obtain ⟨Θ₁, hs₁, ht₁, hv₁, hsm₁, hsm₁', hJ₁⟩ :=
    hs.exists_outerMap (d := D.d) (show 4 * t ^ 20 ≤ t ^ 5 by linarith [hs.pos]) hr4
  obtain ⟨Θ₂, hs₂, ht₂, hv₂, hsm₂, hsm₂', hpts₂, hJ₂⟩ :=
    hs.exists_innerMap hm hscale hsmall hl hO hsplit
  have hfar : ∀ x ∈ outerTuples (d := D.d) S.coord (t ^ 5), ∀ a ∈ points x,
      a ∈ (S.coord.coord 0).source → 4 * t ^ 20 ≤ ‖S.coord.coord 0 a‖ := fun x hx a ha ha' => by
    linarith [(notMem_disc_iff hs.target₀ hr4).1 (hx a ha) ha', hs.pos, pow_pos ht0 5]
  have hold : ∀ x ∈ outerTuples (d := D.d) S.coord (t ^ 5), ∀ a ∈ points x,
      a ∈ (oldMap c).source := fun x hx a ha =>
    hs.mem_oldMap_source fun h => by linarith [hfar x hx a ha h.1, h.2, hs.pos]
  have hne : ∀ e ∈ crossNbhd 1, e ∈ (newMap c).source := fun e he =>
    (mem_newMap_source_crossNbhd hs.target he).1
  -- the two pieces together
  have heq : ∀ y ∈ Θ₁.source, y ∈ Θ₂.source → Θ₁ y = Θ₂ y := by
    intro y hy hy'
    rw [hs₁] at hy
    rw [hs₂] at hy'
    obtain ⟨⟨x, e⟩, ⟨hx, he⟩, rfl⟩ := hy
    obtain ⟨⟨x', e'⟩, ⟨hx', he'⟩, h⟩ := hy'
    obtain ⟨rfl, rfl⟩ := sumTuple_inj h
    exact (hv₁ _ hx _ he).trans (hv₂ _ hx' hx _ he).symm
  have himg : ∀ y ∈ Θ₁.target, y ∈ Θ₂.target → Θ₁.symm y ∈ Θ₂.source := by
    intro y hy hy'
    rw [ht₁] at hy
    rw [ht₂] at hy'
    obtain ⟨⟨x, e⟩, ⟨hx, he⟩, rfl⟩ := hy
    obtain ⟨h2, ⟨x', hx', hxy⟩, -⟩ := hy'
    rw [hs.countP_innerSide_gluePoint hl4 (hold x hx) (hne e he)] at h2
    rw [hs.map_oldRetract_gluePoint hl4 (hold x hx) (hne e he)] at hxy
    have hcol : SymmetricProductSpace.map (collapseDisc S.coord 1) x = x' := by
      have := congrArg points hxy
      rw [points_appendPoint, points_appendPoint, Multiset.cons_inj_right] at this
      exact (SymmetricProductSpace.ext this).symm
    show Θ₁.symm (gluePoint (oldMap c) (x, newMap c e)) ∈ Θ₂.source
    rw [show gluePoint (oldMap c) (x, newMap c e) = Θ₁ (sumTuple x e) from (hv₁ x hx e he).symm,
      Θ₁.left_inv (hs₁ ▸ mem_image_of_mem _ (mk_mem_prod hx he)), hs₂]
    exact mem_image_of_mem _ (mk_mem_prod
      (show x ∈ innerTuples S.coord O from ⟨Nat.succ_injective h2, hcol ▸ hx'⟩) he)
  have : Nonempty (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1)) :=
    ⟨SymmetricProductSpace.mk fun _ => Sum.inr torusCenter⟩
  obtain ⟨Θ, hsrc, htgt, hE₁, hE₂, hsm, hsm'⟩ :=
    Manifold.exists_openPartialHomeomorph_union Θ₁ Θ₂ hsm₁ hsm₁' hsm₂ hsm₂' heq himg
  have hval : ∀ x ∈ outerTuples S.coord (t ^ 5), ∀ e ∈ crossNbhd 1,
      Θ (sumTuple x e) = gluePoint (oldMap c) (x, newMap c e) := fun x hx e he =>
    (hE₁ (hs₁ ▸ mem_image_of_mem _ (mk_mem_prod hx he))).trans (hv₁ x hx e he)
  have hJI : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, Scaling.scaleToI 1 (Scaling.modelMap (J s x)) = J s x :=
    fun s hs x => scaleToI_one_of_isPath S.good.1 hs x
  -- a tuple of the domain is an outer one or has two points inside
  have hcases : ∀ y ∈ Θ.source, (∃ x ∈ outerTuples S.coord (t ^ 5), ∃ e ∈ crossNbhd 1,
        y = sumTuple x e) ∨
      ∃ x ∈ innerTuples S.coord O, ∃ e ∈ crossNbhd 1, y = sumTuple x e ∧
        Θ y ∈ innerTargets c S.coord (t ^ 20) β O := by
    intro y hy
    rw [hsrc] at hy
    rcases hy with hy | hy
    · rw [hs₁] at hy
      obtain ⟨⟨x, e⟩, ⟨hx, he⟩, rfl⟩ := hy
      exact Or.inl ⟨x, hx, e, he, rfl⟩
    · have hy' := hE₂ hy ▸ ht₂ ▸ Θ₂.map_source hy
      rw [hs₂] at hy
      obtain ⟨⟨x, e⟩, ⟨hx, he⟩, rfl⟩ := hy
      exact Or.inr ⟨x, hx, e, he, rfl, hy'⟩
  have htori : ∀ y ∈ Θ.source,
      (Θ y ∈ torus (range ∘ (modelDiagram D c hc hdis).lower) ↔
        y ∈ torus (sumCurves D D.lower torusLower)) ∧
      (Θ y ∈ torus (range ∘ (modelDiagram D c hc hdis).upper) ↔
        y ∈ torus (sumCurves D D.upper torusUpper)) := by
    intro y hy
    rcases hcases y hy with ⟨x, hx, e, he, rfl⟩ | ⟨x, hx, e, he, rfl, hy'⟩
    · rw [hval x hx e he]
      exact ⟨gluePoint_mem_torus_model_lower_iff hs (hfar x hx) he,
        gluePoint_mem_torus_model_upper_iff hs (hfar x hx) he⟩
    · obtain ⟨b, x₃, hb, hxb, -⟩ := exists_others hsplit hx
      obtain ⟨hl', hu'⟩ := notMem_torus_model_of_countP_eq_two (hdis := hdis) (hc := hc) hs hl4
        hy'.1
      obtain ⟨hl₀, hu₀⟩ := S.sumTuple_notMem_torus
        ⟨b, hxb ▸ Multiset.mem_cons_self _ _, hb.1⟩ e
      exact ⟨iff_of_false hl' hl₀, iff_of_false hu' hu₀⟩
  refine ⟨Θ, hsm, hsm', ?_, fun y hy => (htori y hy).1, fun y hy => (htori y hy).2, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro s hs' y hy v
    rw [hsrc] at hy
    rcases hy with hy | hy
    · rw [(hE₁.eventuallyEq_of_mem (Θ₁.open_source.mem_nhds hy)).mfderiv_eq, hE₁ hy]
      exact hJ₁ β O J J' hJ' hJI s hs' y hy v
    · rw [(hE₂.eventuallyEq_of_mem (Θ₂.open_source.mem_nhds hy)).mfderiv_eq, hE₂ hy]
      exact hJ₂ J J' hJ' hJI s hs' y hy v
  · intro x
    rw [coe_modelGenerator_oldMap]
    exact hval _ (fun a ha => (notMem_disc_iff hs.target₀ hr4).2
      fun h => absurd h (S.generator_notMem_source x a ha)) _ (mk_one_mem_crossNbhd one_pos)
  · intro y hy q hq hcl
    have hin : oldMap c q ∉ innerSide c S.coord 1 := fun h => hcl (subset_closure h)
    rw [hsrc] at hy
    rcases hy with hy | hy
    · rw [hs₁] at hy
      obtain ⟨⟨x, e⟩, ⟨hx, he⟩, rfl⟩ := hy
      show oldMap c q ∈ points (Θ (sumTuple x e)) ↔
        Sum.inl q ∈ points (gluePoint (sumOld D.Surface) (x, Sum.inr e))
      rw [hval x hx e he, points_gluePoint, points_gluePoint]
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
    rcases hcases y hy with ⟨x, -, e, he, h⟩ | ⟨x, -, e, he, h, -⟩ <;> exact ⟨x, e, he, h⟩
  · intro x hx e he
    rw [hsrc]
    rcases hx with hx | hx
    · exact Or.inl (hs₁ ▸ mem_image_of_mem _
        (show (x, e) ∈ outerTuples S.coord (t ^ 5) ×ˢ crossNbhd 1 from ⟨hx, he⟩))
    · exact Or.inr (hs₂ ▸ mem_image_of_mem _
        (show (x, e) ∈ innerTuples S.coord O ×ˢ crossNbhd 1 from ⟨hx, he⟩))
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
    have h4lr : 4 * t ^ 20 ≤ t ^ 5 := by linarith [hs.pos]
    rw [torusSum_eq_self hpts fun w hw => ?_] at hsum
    · have hzT : z ∈ (newMap c).target := by
        by_contra hzT
        exact notMem_punctureDisc_of_mem_crossNbhd one_le_two hsum (image_mono
          (closedBall_subset_closedBall (show (1 / 4 : ℝ) ≤ 3 by norm_num))
          (hs.pinchMap_mem_closedBall hβ h4lr hzT))
      rw [← (newMap c).right_inv hzT, pinchMap_newMap c _ ((newMap c).map_target hzT)] at hsum
      rw [htgt, ht₁]
      refine Or.inl ⟨(x, (newMap c).symm z), ⟨hx, hsum⟩, ?_⟩
      refine SymmetricProductSpace.ext ?_
      rw [points_gluePoint, hpts, (newMap c).right_inv hzT]
    · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hw
      exact hs.pinchMap_eq_center hβ h4lr (hold x hx a ha) fun ha' =>
        ((notMem_disc_iff hs.target₀ hr4).1 (hx a ha) ha').le
  · intro y h2 hmap hsum
    rw [htgt, ht₂]
    exact Or.inr ⟨h2, hmap, hsum⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab

end
