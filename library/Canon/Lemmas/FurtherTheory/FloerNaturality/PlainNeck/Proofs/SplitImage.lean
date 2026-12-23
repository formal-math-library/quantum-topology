/-
The image of the map from the disjoint union to the model of a long neck.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.ConfinedTuples
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.Transfer
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.Proofs.UnitSum
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.NeckCollapse

/-!
# The split tuples of a plain neck in the model

The map from the disjoint union of the surface and the torus to the model of a long neck commutes
with the collapse of the torus and the neck.  Its image holds the tuples that the discs of the split
path take as values, though for these the sum in the torus is read by a cut-off of radius one: for a
long neck this changes the sum by little.

## Main results

* `FurtherTheory.FloerNaturality.IsSplitMap.map_modelCollapse`: the collapse.
* `FurtherTheory.FloerNaturality.IsSplitMap.confinedTuples_subset`: the image.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FloerNaturality

open FloerAnalysis FloerAnalysis.Stab FloerAnalysis.PairBlend

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {c c₀ : BoundaryCoordinates X 1} {l r B B₁ : ℝ} {β β₁ : ℂ → ℝ}

omit [Nonempty X] in
/-- **The sum read by another cut-off**: for a long neck it stays near the cross. -/
theorem torusSum_mem_crossNbhd_of_cutoffs (hc : IsShrunkCoordinate c c₀ l)
    (hβ : IsNeckCutoff β B r) (hβ₁ : IsNeckCutoff β₁ B₁ 1) (hlr : 4 * l ≤ r) {d : ℕ}
    (hd : d * l ≤ r / 4) {y : SymmetricProductSpace (ModelSurface c) d} {η : ℝ}
    (hy : torusSum (pinchMap c (neckFunction c₀ β₁ l)) y ∈ crossNbhd η) :
    torusSum (pinchMap c (neckFunction c₀ β l)) y ∈ crossNbhd (η + 1 / 16) := by
  have hr := hβ.pos
  have hl1 : 4 * l ≤ 1 := hlr.trans hβ.le_one
  have hex : ∀ z : ModelSurface c, ∃ a u : ℂ,
      centredProj a = pinchMap c (neckFunction c₀ β₁ l) z ∧
      centredProj (a + u) = pinchMap c (neckFunction c₀ β l) z ∧ ‖u‖ ≤ l / (4 * r) := by
    intro z
    have hpos : 0 ≤ l / (4 * r) := div_nonneg hc.pos.le (by linarith)
    by_cases hz : z ∈ (newMap c).target
    · refine ⟨centredLift ((newMap c).symm z), 0, ?_, ?_, by simpa using hpos⟩ <;>
        simp [centredProj_centredLift, pinchMap, hz]
    obtain ⟨a, ha, rfl⟩ : ∃ a ∈ (oldMap c).source, oldMap c a = z :=
      ⟨_, (oldMap c).map_target ((mem_oldMap_target_or c z).resolve_right hz),
        (oldMap c).right_inv ((mem_oldMap_target_or c z).resolve_right hz)⟩
    by_cases ha₀ : a ∈ (c₀.coord 0).source
    · refine ⟨_, (β (c₀.coord 0 a) - β₁ (c₀.coord 0 a) : ℂ) * (((l / 4 : ℝ) : ℂ) / c₀.coord 0 a),
        (hc.pinchMap_eq_centredProj hβ₁ hl1 ha ha₀).symm, ?_, ?_⟩
      · rw [hc.pinchMap_eq_centredProj hβ hlr ha ha₀]
        ring_nf
      · rcases le_or_gt ‖c₀.coord 0 a‖ r with h | h
        · rw [hβ.eq_one _ h, hβ₁.eq_one _ (h.trans hβ.le_one)]
          simpa using hpos
        · rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith [hc.pos]),
            ← Complex.ofReal_sub, Complex.norm_real]
          have h1 : ‖β (c₀.coord 0 a) - β₁ (c₀.coord 0 a)‖ ≤ 1 := by
            rw [Real.norm_eq_abs, abs_le]
            constructor <;> linarith [(hβ.mem_Icc (c₀.coord 0 a)).1, (hβ.mem_Icc (c₀.coord 0 a)).2,
              (hβ₁.mem_Icc (c₀.coord 0 a)).1, (hβ₁.mem_Icc (c₀.coord 0 a)).2]
          refine (mul_le_of_le_one_left (by have := hc.pos; positivity) h1).trans ?_
          rw [div_div]
          exact div_le_div_of_nonneg_left hc.pos.le (by linarith) (by linarith)
    · have h1 := hc.pinchMap_eq_center hβ₁ hl1 ha fun h => absurd h ha₀
      have h2 := hc.pinchMap_eq_center hβ hlr ha fun h => absurd h ha₀
      exact ⟨centredLift torusCenter, 0, by rw [centredProj_centredLift, h1],
        by rw [add_zero, centredProj_centredLift, h2], by simpa using hpos⟩
  choose a u ha hau hu using hex
  rw [torusSum_eq_centredProj_sum (h := a) fun z _ => ha z] at hy
  rw [torusSum_eq_centredProj_sum (h := fun z => a z + u z) fun z _ => hau z,
    Multiset.sum_map_add]
  refine centredProj_add_mem_crossNbhd hy ?_
  have hsum : ‖((points y).map u).sum‖ ≤ ((points y).map fun _ => l / (4 * r)).sum := by
    induction points y using Multiset.induction_on with
    | empty => simp
    | cons z s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      exact (norm_add_le _ _).trans (add_le_add (hu z) ih)
  refine hsum.trans ?_
  rw [Multiset.map_const', Multiset.sum_replicate, card_points, nsmul_eq_mul, ← mul_div_assoc,
    div_le_iff₀ (by linarith)]
  linarith

omit [Nonempty X] in
/-- A point of the torus is collapsed to the centre. -/
theorem modelCollapse_newMap (hc : IsShrunkCoordinate c c₀ l) (hl : 4 * l ≤ 1) {e : AngleTorus}
    (he : e ∈ (newMap c).source) : modelCollapse c c₀ (newMap c e) = c₀.point 0 := by
  by_contra hne
  obtain ⟨x, hx, hout, hxe⟩ := exists_of_modelCollapse_ne hne
  obtain ⟨hs, hlt⟩ := hc.norm_lt_of_mem_newMap_target hx (hxe ▸ (newMap c).map_source he)
  linarith [hout hs]

variable {m : ℕ} {O : Set (SymmetricProductSpace X (m + 1))}
  {N : ℂ × AngleTorus → (ℂ × ℂ →L[ℝ] ℂ × ℂ)}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (X ⊕ AngleTorus) (m + 1 + 1))
    (SymmetricProductSpace (ModelSurface c) (m + 1 + 1))}
  (hsplit : ∀ x ∈ O, ∃ (b : X) (x₃ : SymmetricProductSpace X m),
    points x = b ::ₘ points x₃ ∧ (b ∈ (c₀.coord 0).source ∧ ‖c₀.coord 0 b‖ < 1) ∧
      ∀ a ∈ points x₃, a ∈ farSide c₀)
include hsplit

/-- An inner tuple with a point near the cross has parameters. -/
theorem exists_innerTuple_eq (ht : (c₀.coord 0).target = ball 0 4) (hO : IsOpen O)
    {x : SymmetricProductSpace X (m + 1)} (hx : x ∈ innerTuples c₀ O) {e : AngleTorus}
    (he : e ∈ crossNbhd 1) : ∃ q ∈ othersTuples c₀ O ×ˢ (ball (0 : ℂ) 1 ×ˢ crossNbhd 1),
      innerTuple c₀ q = sumTuple x e ∧ q.2.2 = e := by
  obtain ⟨G, hGs, hGv, hGt, -⟩ := exists_sumInnerChart hsplit ht hO
  have hy : sumTuple x e ∈ G.target := hGt ▸ ⟨(x, e), ⟨hx, he⟩, rfl⟩
  have hq := (hGv _).symm.trans (G.right_inv hy)
  exact ⟨_, hGs ▸ G.map_target hy, hq, (sumTuple_inj hq).2⟩

variable (hΘ : IsSplitMap c c₀ l r β N O Θ) (hc : IsShrunkCoordinate c c₀ l) (hO : IsOpen O)
  (hlr : 4 * l ≤ r) (hr : 3 * r ≤ 1)
include hΘ hc hO hlr hr

/-- **The map to the split tuples commutes with the collapse.** -/
theorem IsSplitMap.map_modelCollapse
    {y : SymmetricProductSpace (X ⊕ AngleTorus) (m + 1 + 1)} (hy : y ∈ Θ.source) :
    SymmetricProductSpace.map (modelCollapse c c₀) (Θ y) =
      SymmetricProductSpace.map (Sum.elim (squashDisc c₀) fun _ => c₀.point 0) y := by
  have hl : 4 * l ≤ 1 := by linarith [hc.pos]
  rw [hΘ.source_eq] at hy
  obtain ⟨⟨x, e⟩, ⟨hx, he⟩, rfl⟩ := hy
  beta_reduce
  refine SymmetricProductSpace.ext ?_
  rcases hx with hx | hx
  · have hold := fun a (ha : a ∈ points x) =>
      mem_oldMap_source_of_mem_outerTuples hc hlr (by linarith) hx ha
    show points (SymmetricProductSpace.map _ (Θ (sumTuple x e))) = points
      (SymmetricProductSpace.map _ (gluePoint (sumOld X) (x, Sum.inr e)))
    rw [hΘ.eq_glue x hx e he, points_map, points_map, points_gluePoint, points_gluePoint]
    simp only [Multiset.map_cons, Multiset.map_map]
    refine congrArg₂ _ (modelCollapse_newMap hc hl (mem_newMap_source_crossNbhd hc.target he).1)
      (Multiset.map_congr rfl fun a ha => modelCollapse_oldMap (hold a ha))
  · obtain ⟨q, hq, hqx, -⟩ := exists_innerTuple_eq hsplit hc.target₀ hO hx he
    have hfar := mem_farSide_of_mem_othersTuples hsplit hq.1
    have hζ := mem_ball_zero_iff.1 hq.2.1
    have hζt : q.2.1 ∈ (c₀.coord 0).target := hc.target₀ ▸ mem_ball_zero_iff.2 (by linarith)
    obtain ⟨P, hP, hpts⟩ := hΘ.points_eq q hq
    have hcard : Multiset.card P = 2 := by
      have h := congrArg Multiset.card hpts
      rw [card_points, Multiset.card_add, Multiset.card_map, card_points] at h
      omega
    have hPm : P.map (modelCollapse c c₀) = Multiset.replicate 2 (c₀.point 0) := by
      rw [← hcard, ← Multiset.map_const']
      refine Multiset.map_congr rfl fun z hz => ?_
      by_contra hne
      obtain ⟨a, ha, hout, rfl⟩ := exists_of_modelCollapse_ne hne
      obtain ⟨h₀, h1⟩ := (hc.oldMap_mem_innerSide_iff hl ha).1 (hP _ hz)
      linarith [hout h₀]
    have hfm : ((points q.1).map (oldMap c)).map (modelCollapse c c₀) =
        (points q.1).map (squashDisc c₀) := by
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun a ha =>
        modelCollapse_oldMap (hc.mem_oldMap_source fun h => ?_)
      linarith [norm_coord_of_mem_farSide (hfar a ha) h.1, h.2]
    rw [← hqx, points_map, points_map, hpts, Multiset.map_add, hPm, hfm]
    show _ = (points (gluePoint (sumOld X) (appendPoint (q.1, (c₀.coord 0).symm q.2.1),
      Sum.inr q.2.2))).map _
    rw [points_gluePoint, points_appendPoint]
    simp only [Multiset.map_cons, Multiset.map_map]
    have hsq : squashDisc c₀ ((c₀.coord 0).symm q.2.1) = c₀.point 0 :=
      squashDisc_of_le ((c₀.coord 0).map_target hζt)
        (by rw [(c₀.coord 0).right_inv hζt]; exact hζ.le)
    rw [add_comm, Multiset.replicate_succ, Multiset.replicate_one, Multiset.cons_add,
      Multiset.singleton_add]
    exact congrArg (Multiset.cons _) (congrArg₂ Multiset.cons hsq.symm rfl)

/-- **The image of the split tuples** holds the confined tuples of a long neck. -/
theorem IsSplitMap.confinedTuples_subset (hβ : IsNeckCutoff β B r) (hβ₁ : IsNeckCutoff β₁ B₁ 1)
    (hd : (m + 2) * l ≤ r / 4) :
    confinedTuples c c₀ (9 * r / 8) l (7 / 8) β₁ O ⊆ Θ '' goodTuples c₀ r O := by
  have hl : 4 * l ≤ 1 := by linarith [hc.pos]
  have hr0 := hβ.pos
  rintro y (⟨⟨x, e⟩, ⟨hx, he⟩, rfl⟩ | ⟨h2, hmap, hsum⟩)
  · have he1 : e ∈ crossNbhd 1 := crossNbhd_mono (by norm_num) he
    refine ⟨sumTuple x e, ⟨(x, e), Or.inl ⟨hx, he1⟩, rfl⟩, hΘ.eq_glue x (fun a ha h => hx a ha
      (image_mono (closedBall_subset_closedBall (by linarith)) h)) e he1⟩
  · have hsum' : torusSum (pinchMap c (neckFunction c₀ β l)) y ∈ crossNbhd (15 / 16) := by
      have := torusSum_mem_crossNbhd_of_cutoffs hc hβ hβ₁ hlr (by push_cast; linarith) hsum
      norm_num at this
      exact this
    have hyT : y ∈ Θ.target := hΘ.target_eq ▸ Or.inr ⟨h2, hmap, crossNbhd_mono (by norm_num) hsum'⟩
    obtain ⟨w, hw, rfl⟩ : ∃ w ∈ Θ.source, Θ w = y := ⟨_, Θ.map_target hyT, Θ.right_inv hyT⟩
    rw [hΘ.source_eq] at hw
    obtain ⟨⟨x, e⟩, ⟨hx, he⟩, rfl⟩ := hw
    have hin : x ∈ innerTuples c₀ O := by
      refine hx.elim (fun hx => ?_) id
      have hold := fun a (ha : a ∈ points x) =>
        mem_oldMap_source_of_mem_outerTuples hc hlr (by linarith) hx ha
      have hne := (mem_newMap_source_crossNbhd hc.target he).1
      beta_reduce at h2 hmap
      rw [hΘ.eq_glue x hx e he] at h2 hmap
      rw [hc.countP_innerSide_gluePoint hl hold hne] at h2
      rw [hc.map_oldRetract_gluePoint hl hold hne] at hmap
      obtain ⟨x', hx', hxy⟩ := hmap
      have hcol : SymmetricProductSpace.map (collapseDisc c₀ 1) x = x' := by
        have := congrArg points hxy
        rw [points_appendPoint, points_appendPoint, Multiset.cons_inj_right] at this
        exact (SymmetricProductSpace.ext this).symm
      exact ⟨Nat.succ_injective h2, hcol ▸ hx'⟩
    obtain ⟨q, hq, hqx, hqe⟩ := exists_innerTuple_eq hsplit hc.target₀ hO hin he
    refine ⟨_, ⟨(x, e), Or.inr ⟨hin, ?_⟩, rfl⟩, rfl⟩
    have := hΘ.torusSum_eq q hq
    rw [hqx, hqe] at this
    exact this ▸ hsum'

end FurtherTheory.FloerNaturality

end
