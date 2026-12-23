/-
Periodic domains beside the thin circle of a stabilised triple.
-/
import Canon.Lemmas.FloerAnalysis.OneHandle.Diagram
import Canon.Lemmas.FurtherProofs.FloerNaturality.Labels.Turns
import Canon.Lemmas.FurtherProofs.NeckTriangles.Classes.Proofs.ThinDiagram
import Canon.Lemmas.FurtherProofs.NeckTriangles.ModelPeriodic

/-!
# Periodic domains beside the thin circle

A multi-diagram is stabilised by the three circles of a thin triple in the region of the basepoint.
Between the lower circle and the thin one there is a marked point of the torus, and a periodic
domain of the first two families exceeds its value at the basepoint there by the number of times
that its boundary runs along the lower circle.

## Main results

* `FurtherProofs.FloerNaturality.oldMap_mem_component`: regions that meet at the neck;
* `FurtherProofs.FloerNaturality.mem_range_of_newMap_mem_circleSet`: the circles on the torus;
* `FurtherProofs.FloerNaturality.sub_eq_last_of_thinCircles`: the values of a periodic domain.
-/

open Set Metric Filter Topology HeegaardFloer FloerAnalysis FloerAnalysis.Stab Manifold3
open FloerTheory.AbsoluteGrading (isPreconnected_coord_source sidePoint_newMap)
open scoped Real

noncomputable section

namespace FurtherProofs

open NeckTriangles

namespace FloerNaturality

/-- **Regions that meet at the neck.**  A point of the surface in the region of the disc and a point
of the torus in the region of the puncture lie in one region of the sum. -/
theorem oldMap_mem_component {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    [CompactSpace X] {c : BoundaryCoordinates X 1} (hc : (c.coord 0).target = ball 0 4) {A : Set X}
    {T : Set AngleTorus} (hA : IsClosed A) (hAs : Disjoint (c.coord 0).source A) (hT : IsClosed T)
    (hTs : Disjoint (torusCoordinates.coord 0).source T) {w : X} (hw : w ∉ (c.coord 0).source)
    (hwA : w ∈ connectedComponentIn Aᶜ (c.point 0)) {y : AngleTorus} (hy : y ∈ (newMap c).source)
    (hyT : y ∈ connectedComponentIn Tᶜ (torusCoordinates.point 0)) :
    oldMap c w ∈ connectedComponentIn (oldMap c '' A ∪ newMap c '' T)ᶜ (newMap c y) := by
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  have : LocallyConnectedSpace AngleTorus := ChartedSpace.locallyConnectedSpace ℂ AngleTorus
  set C₀ := connectedComponentIn Aᶜ (c.point 0)
  set C₁ := connectedComponentIn Tᶜ (torusCoordinates.point 0)
  have hA' : A ⊆ C₀ᶜ := subset_compl_comm.1 (connectedComponentIn_subset _ _)
  have hT' : T ⊆ C₁ᶜ := subset_compl_comm.1 (connectedComponentIn_subset _ _)
  have hs₀ : (c.coord 0).source ⊆ C₀ := (isPreconnected_coord_source hc).subset_connectedComponentIn
    (c.point_mem 0) fun x hx h => disjoint_left.1 hAs hx h
  have hs₁ : (torusCoordinates.coord 0).source ⊆ C₁ :=
    (isPreconnected_coord_source torusCoordinates_target).subset_connectedComponentIn
      (torusCoordinates.point_mem 0) fun x hx h => disjoint_left.1 hTs hx h
  have hp : newMap c y ∉ oldMap c '' C₀ᶜ ∪ newMap c '' C₁ᶜ := by
    rintro (⟨x, hx, he⟩ | ⟨t, ht, he⟩)
    · have hxs : x ∈ (oldMap c).source := by
        rw [oldMap_source]
        exact notMem_small_disc c fun h => hx (hs₀ h)
      exact hx (hs₀ (coord_of_oldMap_eq_newMap c hxs hy he).1)
    · refine ht ((newMap c).injOn ?_ hy he ▸ hyT)
      rw [newMap_source c hc]
      exact notMem_small_disc torusCoordinates fun h => ht (hs₁ h)
  obtain ⟨-, hmem, -⟩ := existsUnique_mem_component (w := fun _ : Unit => w) c hc
    hA.isOpen_compl.connectedComponentIn.isClosed_compl (disjoint_compl_right_iff_subset.2 hs₀)
    (fun _ => hw) hT.isOpen_compl.connectedComponentIn.isClosed_compl
    (disjoint_compl_right_iff_subset.2 hs₁)
    (by rw [compl_compl]; exact isPreconnected_connectedComponentIn) (fun p hp => ⟨(), by
      simp only [compl_compl]
      exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (not_not.1 hp)
        subset_rfl hwA, fun _ _ => rfl⟩) hp
  exact connectedComponentIn_mono _
    (compl_subset_compl.2 (union_subset_union (image_mono hA') (image_mono hT'))) hmem

variable {D : MultiDiagram 3} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {h R : ℝ} {z : Fin 3 → ℂ}

/-- A point of the torus off the disc on a circle of the sum is on the circle of the torus. -/
theorem mem_range_of_newMap_mem_circleSet {δ : Fin 3 → Circle → AngleTorus} {hδ : IsTorusSystem δ}
    {i : Fin 3} {y : AngleTorus} (hy : y ∉ (torusCoordinates.coord 0).source)
    (h : newMap c y ∈ circleSet ((modelMultiDiagram D c hc hdis hδ).curve i)) :
    y ∈ range (δ i) := by
  have hs : ∀ {t}, t ∉ (torusCoordinates.coord 0).source → t ∈ (newMap c).source := fun ht => by
    rw [newMap_source c hc]
    exact notMem_small_disc torusCoordinates ht
  rcases (circleSet_modelMultiDiagram hc hdis hδ i).subset h with ⟨x, hx, he⟩ | ⟨t, ht, he⟩
  · have hxs := disjoint_right.1 (disjoint_circleSet hdis hδ i).1 hx
    have hxo : x ∈ (oldMap c).source := by
      rw [oldMap_source]
      exact notMem_small_disc c hxs
    exact absurd (coord_of_oldMap_eq_newMap c hxo (hs hy) he).1 hxs
  · obtain ⟨_, s, rfl⟩ := mem_iUnion.1 ht
    exact ⟨s, (newMap c).injOn (hs (hδ.notMem i s)) (hs hy) he⟩

/-- **The values of a periodic domain** of the first two families at the marked point over the first
quarter and at a basepoint in the region of the neck differ by its turns along the lower circle. -/
theorem sub_eq_last_of_thinCircles {h0 : 0 < h} {h1 : h ≤ 1 / 8} {hz : IsThinMarking h z R}
    {m : Fin D.k} (hw : D.w m ∈ connectedComponentIn (circleUnion D)ᶜ (c.point 0)) :
    let M := modelMultiDiagram D c hc hdis (thinCircles h0 h1 hz).isTorusSystem
    ∀ {g : M.Surface → ℤ} {n : Fin M.d → ℤ},
      IsPeriodicDomain univ (circleSet (M.curve 0)) (circleSet (M.curve 1)) ∅ g →
        HasTurns (M.curve 0) (M.curve 1) g n →
          g (newMap c (AngleTorus.proj (z 1))) - g (oldMap c (D.w m)) = n (Fin.last D.d) := by
  intro M g n hg hn
  have hπ := Real.pi_gt_three
  set δ := (thinCircles h0 h1 hz).isTorusSystem
  have hself : ‖z 1 - z 1‖ ≤ 2 * R := by
    rw [sub_self, norm_zero]
    linarith [hz.pos]
  set x := (z 1).re
  have hx : x ∈ Ioo 0 (π / 2) := hz.re_one _ hself
  have hcos : Real.cos x ≠ 0 := (hz.facts hself).1
  set H := h * thinHeight x
  have hH : 0 < H := mul_pos h0 ((thinHeight_facts _).1
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], hx.2⟩))
  have hlow : ∀ t, torusLower t ∉ (torusCoordinates.coord 0).source := fun t =>
    OneHandle.notMem_torusCoord_source_of_mem_core (OneHandle.torusLower_mem_core t)
  -- the jump across the lower circle
  have hjump : HasJump g (newMap c ∘ torusLower) x (n (Fin.last D.d)) := by
    have := hn (Fin.last D.d) x
    rw [(curve_modelMultiDiagram hc hdis δ 0).2] at this
    refine this fun j hj => ?_
    obtain ⟨t, ht⟩ := mem_range_of_newMap_mem_circleSet (hlow _) (mem_iUnion.2 ⟨j, hj⟩)
    obtain ⟨rfl, hc'⟩ := cos_arg_eq_zero_of_mem h0.ne' (abs_le.2 ⟨by linarith, by linarith⟩)
      (s := Circle.exp x) ht.symm
    rw [Complex.cos_arg (Circle.coe_ne_zero _), Circle.norm_coe, div_one, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_re] at hc'
    exact hcos hc'
  obtain ⟨ε, hε, hε0, hε1⟩ := (hjump.and (Ioo_mem_nhdsGT (lt_min hH one_pos))).exists
  have hside : ∀ ε : ℝ, sidePoint (newMap c ∘ torusLower) x ε =
      newMap c (AngleTorus.proj ((x : ℂ) + (ε : ℂ) * Complex.I)) := fun ε =>
    (sidePoint_newMap (D := D.pair 0 1 (by decide)) hc hlow x ε).trans
      (congrArg _ (sidePoint_torusLower x ε))
  refine Eq.trans ?_ ((congrArg₂ (fun a b => g a - g b) (hside ε) (hside (-ε))).symm.trans hε)
  have hsource : ∀ {t : ℝ}, |t| < 1 → AngleTorus.proj ((x : ℂ) + (t : ℂ) * Complex.I) ∉
      (torusCoordinates.coord 0).source := fun ht h' =>
    disjoint_left.1 (disjoint_torusCoord_source_crossNbhd one_le_two) h'
      (proj_mem_crossNbhd_iff.2 (.inr ⟨0, by simpa using ht⟩))
  have hε2 := lt_min_iff.1 hε1
  have hre : ∀ t : ℝ, ((x : ℂ) + (t : ℂ) * Complex.I).re = x := by simp
  have him : ∀ t : ℝ, ((x : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
  refine congrArg₂ (· - ·) ?_ ?_
  · -- the thin region
    have hH1 : H ≤ 1 / 8 := (le_abs_self H).trans (abs_mul_thinHeight_le h0 h1 x)
    set U := (fun t : ℝ => newMap c (AngleTorus.proj ((x : ℂ) + (t : ℂ) * Complex.I))) '' Ioo 0 H
    have ht1 : ∀ t ∈ Ioo 0 H, |t| < 1 := fun t ht => by
      rw [abs_of_pos ht.1]
      linarith [ht.2]
    have hU : ∀ i, Disjoint U (circleSet (M.curve i)) := by
      intro i
      refine disjoint_left.2 ?_
      rintro _ ⟨t, ht, rfl⟩ h'
      refine proj_notMem_thinTriple h0 (h1.trans (by norm_num)) (w := (x : ℂ) + (t : ℂ) * Complex.I)
        (s := t / H) ⟨div_pos ht.1 hH, (div_lt_one hH).2 ht.2⟩ ?_ ?_ ?_ i
        (mem_range_of_newMap_mem_circleSet (hsource (ht1 t ht)) h')
      · rw [him, hre, div_mul_cancel₀ _ hH.ne']
      · rwa [hre]
      · rw [hre]
        exact (hz.facts hself).2
    refine eq_of_isPeriodicDomain hg (isPreconnected_Ioo.image _ ?_) (hU 0) (hU 1)
      ⟨ε, ⟨hε0, hε2.1⟩, rfl⟩ ?_
    · refine (newMap c).continuousOn.comp (AngleTorus.continuous_proj.comp
        (by fun_prop)).continuousOn fun t ht => ?_
      rw [newMap_source c hc]
      exact notMem_small_disc torusCoordinates (hsource (ht1 t ht))
    · obtain ⟨s, hs, hzs⟩ := hz.im_eq 1 _ hself
      refine ⟨(z 1).im, ⟨?_, ?_⟩, ?_⟩
      · rw [hzs]
        exact mul_pos hs.1 hH
      · rw [hzs]
        exact mul_lt_of_lt_one_left hH hs.2
      · exact congrArg (fun w => newMap c (AngleTorus.proj w)) (Complex.re_add_im (z 1))
  · -- the region of the puncture
    have hA : IsClosed (circleUnion D) := isClosed_iUnion_of_finite fun i =>
      isClosed_iUnion_of_finite fun k =>
        (isCompact_range (D.curve_isSmoothEmbedding i k).isEmbedding.continuous).isClosed
    have hy := hsource (t := -ε) (by rw [abs_neg, abs_of_pos hε0]; exact hε2.2)
    have hpt : torusCoordinates.point 0 = AngleTorus.proj ((π : ℂ) + (π : ℂ) * Complex.I) :=
      (AngleTorus.proj_ofReal_add π π).symm
    have hT : torusCoordinates.point 0 ∈ connectedComponentIn (⋃ i, range (thinTriple h i))ᶜ
        (AngleTorus.proj ((x : ℂ) + ((-ε : ℝ) : ℂ) * Complex.I)) := by
      rw [hpt]
      refine proj_pi_mem_component h0 h1 hx.1.ne' (abs_lt.2 ⟨?_, ?_⟩) (neg_ne_zero.2 hε0.ne')
        ⟨?_, ?_⟩ ?_ ?_
      · linarith [hx.1]
      · linarith [hx.2]
      · linarith [hε2.2]
      · linarith
      · exact ((neg_lt_zero.2 hε0).trans hH).ne
      · rintro ⟨s, hs, h'⟩
        exact ((neg_lt_zero.2 hε0).trans (mul_pos hs.1 hH)).ne h'
    have hmem := oldMap_mem_component hc hA (hdis.mono_right subset_union_left)
      (isClosed_iUnion_of_finite δ.isClosed_range)
      (disjoint_iUnion_right.2 fun i => disjoint_right.2 (forall_mem_range.2 (δ.notMem i)))
      ((curve_notMem_coord_source hdis).2 m) hw (by
        rw [newMap_source c hc]
        exact notMem_small_disc torusCoordinates hy) (connectedComponentIn_eq hT ▸
          mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, hT⟩))
    rw [← circleUnion_modelMultiDiagram hc hdis δ] at hmem
    have hd : ∀ i, Disjoint (connectedComponentIn (circleUnion M)ᶜ
        (newMap c (AngleTorus.proj ((x : ℂ) + ((-ε : ℝ) : ℂ) * Complex.I))))
        (circleSet (M.curve i)) := fun i => disjoint_left.2 fun p hp hpi =>
      connectedComponentIn_subset _ _ hp (mem_iUnion.2 ⟨i, hpi⟩)
    exact eq_of_isPeriodicDomain hg isPreconnected_connectedComponentIn (hd 0) (hd 1)
      (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, hmem⟩)) hmem

end FloerNaturality

end FurtherProofs

end
