import Canon.Lemmas.LatticeConjectures.Skein.Proofs.CellSpace.BodyChart

/-!
# The map onto the bodies is one to one and onto

Up to the sum `1 / 2` of the last two coordinates the map of the cellulated space onto the bodies
of a drawing is one to one, and it fills the closed body of the level `11 / 16`.

## Main results

* `LatticeConjectures.Skein.ThickGraph.injOn_bodyMap`: it is one to one.
* `LatticeConjectures.Skein.ThickGraph.exists_bodyMap_eq`: it is onto.
-/

open CombinatorialMapB Function Set

noncomputable section

namespace LatticeConjectures.Skein.ThickGraph

universe u

variable {D : Type u} {V E F : Type*} [Finite D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} {G : ThickGraph Γ} {L : PlaquetteCurves Γ P} {H : L.LinkSpace → ℝ × ℝ × ℝ}

/-- The halves at two vertices or one vertex meet only in equal points. -/
theorem toCellulatedSpace_eq_of_vertexHalfPoint (hH : G.IsVertexSurface L H)
    (hlinks : ∀ f g : L.Flag, Γ.vert f.1.1.1 = Γ.vert g.1.1.1 →
      SimplexGluing.changeSetoid L.change {i | i ≠ 0} f g)
    {f g : L.Flag} {t u : stdSimplex ℝ (Fin 4)}
    (ht : levelSum t ≤ 1 / 2) (hu : levelSum u ≤ 1 / 2) (htv : t.1 1 ≤ t.1 0)
    (huv : u.1 1 ≤ u.1 0) (hlev : max (levelSum t) innerLevel = max (levelSum u) innerLevel)
    (h : G.vertexHalfPoint L H f t = G.vertexHalfPoint L H g u) :
    L.toCellulatedSpace f t = L.toCellulatedSpace g u := by
  have hl : bodyLevel (levelSum t) = bodyLevel (levelSum u) := by
    simp only [bodyLevel]
    rw [← sub_self innerLevel, max_sub_sub_right, max_sub_sub_right, max_comm, hlev, max_comm]
  have hh : bodyLevel (levelSum t) ∈ bodyLevels := bodyLevel_mem ht
  have hxt := isVertexHalf_loweredPoint ht htv
  have hxu := isVertexHalf_loweredPoint hu huv
  obtain ⟨hmt, -, hgt⟩ := conePoint_mem hH f hxt
  obtain ⟨hmu, -, hgu⟩ := conePoint_mem hH g hxu
  simp only [vertexHalfPoint, ← hl] at h
  have hdt := bodySet_subset_vertexDom hh
    ((image_bodyPoint hh).1.subset (mem_image_of_mem _ hmt))
  have hdu := bodySet_subset_vertexDom hh
    ((image_bodyPoint hh).1.subset (mem_image_of_mem _ hmu))
  have hv : Γ.vert g.1.1.1 = Γ.vert f.1.1.1 := by
    by_contra hne
    exact Set.disjoint_left.1 (G.vertexMap_disjoint hne) (h ▸ mem_image_of_mem _ hdu)
      (mem_image_of_mem _ hdt)
  rw [hv] at h
  have hc := injOn_bodyPoint hh hmt hmu ((G.vertexMap_positive _).injOn hdt hdu h)
  have hr : vertexRadius (loweredPoint t) = vertexRadius (loweredPoint u) := by
    rw [← hgt, hc, hgu]
  have h1 : levelSum t < 1 := by linarith
  have h1' : levelSum u < 1 := by linarith
  have hlink : 0 < vertexRadius (loweredPoint t) →
      linkVector (loweredPoint t) = linkVector (loweredPoint u) ∧
        SimplexGluing.changeSetoid L.change
          {i | (loweredPoint t).1 i = 0} f g := by
    intro hpos
    simp only [conePoint, ← hr, add_right_inj] at hc
    have hH' := sub_left_injective (smul_right_injective _ hpos.ne' hc)
    obtain ⟨he, hcl⟩ := (SimplexGluing.mk_eq_iff _ _ _ _ _).1
      (hH.injOn _ _ (by rw [L.linkVertex_mk, L.linkVertex_mk, hv]) hH')
    refine ⟨by rw [← hxt.linkPoint_val, he, hxu.linkPoint_val], ?_⟩
    have hcl' : SimplexGluing.changeSetoid L.change
        (Fin.succ '' {k | (linkPoint (loweredPoint t)).1 k = 0}) f g := by
      rw [← SimplexGluing.changeSetoid_comp]
      exact hcl
    refine SimplexGluing.changeSetoid_mono L.change ?_ hcl'
    rintro _ ⟨k, hk, rfl⟩
    change (linkPoint (loweredPoint t)).1 k = 0 at hk
    rw [hxt.linkPoint_val] at hk
    exact (hxt.eq_zero_of_linkVector hpos k).1 hk
  have hx : loweredPoint t = loweredPoint u :=
    hxt.eq_of_cone_eq hxu hr fun hpos => (hlink hpos).1
  have hsum : levelSum t = levelSum u := by
    have hmin : min (levelSum t) innerLevel = min (levelSum u) innerLevel := by
      rw [← levelSum_loweredPoint h1, hx, levelSum_loweredPoint h1']
    linarith [min_add_max (levelSum t) innerLevel, min_add_max (levelSum u) innerLevel]
  obtain rfl := eq_of_loweredPoint_eq h1 hsum hx
  refine (L.toCellulatedSpace_eq_iff f g t t).2 ⟨rfl, ?_⟩
  rcases hxt.radius_mem.1.1.lt_or_eq with hpos | h0
  · refine SimplexGluing.changeSetoid_mono L.change ?_ (hlink hpos).2
    exact fun i hi => (loweredPoint_eq_zero_iff h1 i).1 hi
  · refine SimplexGluing.changeSetoid_mono L.change ?_ (hlinks f g hv.symm)
    intro i hi
    refine (loweredPoint_eq_zero_iff h1 i).1 ?_
    obtain ⟨-, hA, h2, -⟩ := hxt.radius_mem
    rw [← h0, mul_zero] at hA
    rw [← h0] at h2
    have h₁ := (loweredPoint t).2.1 1
    have h₂ := (loweredPoint t).2.1 2
    have h₃ := (loweredPoint t).2.1 3
    rw [levelSum] at hA h2
    fin_cases i
    · exact absurd rfl hi
    · change (loweredPoint t).1 1 = 0; linarith
    · change (loweredPoint t).1 2 = 0; linarith
    · change (loweredPoint t).1 3 = 0; linarith

/-- Points of one edge cell at one dart with one place and one level are glued. -/
theorem toCellulatedSpace_eq_of_edgeCellPoint {f g : L.Flag} {t u : stdSimplex ℝ (Fin 4)}
    (h1 : levelSum t < 1) (h1' : levelSum u < 1)
    (hlev : max (levelSum t) innerLevel = max (levelSum u) innerLevel) (hd : g.1.1.1 = f.1.1.1)
    (he : L.edgeCellPoint G.tail (G.mouthOffset L) f (t.1 0 / (t.1 0 + t.1 1))
        (planeCoords (loweredPoint t)) =
      L.edgeCellPoint G.tail (G.mouthOffset L) g (u.1 0 / (u.1 0 + u.1 1))
        (planeCoords (loweredPoint u))) :
    L.toCellulatedSpace f t = L.toCellulatedSpace g u := by
  have hδ : ∀ d top, 0 < L.mid (Γ.edge d) top →
      IsRimOffset (G.mouthOffset L) (L.mid (Γ.edge d) top) := fun d top =>
    G.isRimOffset_mouthOffset L d top
  obtain ⟨hp₁, hp₂⟩ := planeCoords_nonneg (loweredPoint t)
  obtain ⟨hq₁, hq₂⟩ := planeCoords_nonneg (loweredPoint u)
  have hlm : t.1 0 / (t.1 0 + t.1 1) = u.1 0 / (u.1 0 + u.1 1) ∧
      L.mouthPoint (G.mouthOffset L) f (planeCoords (loweredPoint t)) =
        L.mouthPoint (G.mouthOffset L) g (planeCoords (loweredPoint u)) := by
    simp only [PlaquetteCurves.edgeCellPoint, hd] at he
    split_ifs at he <;> simp only [Prod.mk.injEq] at he <;>
      exact ⟨by linarith [he.1], Prod.ext (by linarith [he.2.1]) he.2.2⟩
  obtain ⟨hp, hflags⟩ := (PlaquetteCurves.mouthPoint_eq_iff hδ hd hp₁ hp₂ hq₁ hq₂).1 hlm.2
  have hi : innerLevel ≠ 0 := by norm_num [innerLevel]
  have hp' : (loweredPoint t).1 2 = (loweredPoint u).1 2 ∧
      (loweredPoint t).1 3 = (loweredPoint u).1 3 := by
    simpa only [planeCoords, Prod.mk.injEq, div_left_inj' hi] using hp
  have hs : levelSum (loweredPoint t) = levelSum (loweredPoint u) := by
    rw [levelSum, levelSum, hp'.1, hp'.2]
  have hct := coordinates_add (loweredPoint t)
  have hcu := coordinates_add (loweredPoint u)
  have hlt : levelSum (loweredPoint u) ≤ innerLevel :=
    (levelSum_loweredPoint h1').trans_le (min_le_right _ _)
  have h0 : (loweredPoint t).1 0 = (loweredPoint u).1 0 := by
    have := hlm.1
    rw [← loweredPoint_ratio h1, ← loweredPoint_ratio h1',
      show (loweredPoint t).1 0 + (loweredPoint t).1 1 =
        (loweredPoint u).1 0 + (loweredPoint u).1 1 by linarith,
      div_left_inj' (by have : innerLevel < 1 := by norm_num [innerLevel]
                        linarith)] at this
    exact this
  have hx : loweredPoint t = loweredPoint u := Subtype.ext (funext fun i => by
    fin_cases i
    exacts [h0, (show (loweredPoint t).1 1 = (loweredPoint u).1 1 by linarith), hp'.1, hp'.2])
  have hsum : levelSum t = levelSum u := by
    have hmin : min (levelSum t) innerLevel = min (levelSum u) innerLevel := by
      rw [← levelSum_loweredPoint h1, hx, levelSum_loweredPoint h1']
    linarith [min_add_max (levelSum t) innerLevel, min_add_max (levelSum u) innerLevel]
  obtain rfl := eq_of_loweredPoint_eq h1 hsum hx
  have hzero : ∀ i, (loweredPoint t).1 i = 0 → t.1 i = 0 := fun i hi' =>
    (loweredPoint_eq_zero_iff h1 i).1 hi'
  refine (L.toCellulatedSpace_eq_iff f g t t).2 ⟨rfl, ?_⟩
  rcases hflags with rfl | ⟨h0', rfl⟩ | ⟨h0', rfl⟩ | h0'
  · exact Setoid.refl' _ _
  · exact SimplexGluing.changeSetoid_change L.change (i := 3)
      (hzero 3 (by simpa [planeCoords, hi] using h0')) f
  · exact SimplexGluing.changeSetoid_change L.change (i := 2)
      (hzero 2 (by simpa [planeCoords, hi] using h0')) f
  · have := Fintype.ofFinite D
    refine SimplexGluing.changeSetoid_mono _ ?_ (L.changeSetoid_of_dart_eq f g hd.symm)
    rintro i (rfl | rfl)
    exacts [hzero 2 (by simpa [planeCoords, hi] using congrArg Prod.fst h0'),
      hzero 3 (by simpa [planeCoords, hi] using congrArg Prod.snd h0')]

/-- The halves at edges meet only in equal points. -/
theorem toCellulatedSpace_eq_of_edgeHalfPoint {f g : L.Flag} {t u : stdSimplex ℝ (Fin 4)}
    (ht : levelSum t ≤ 1 / 2) (hu : levelSum u ≤ 1 / 2) (hte : t.1 0 ≤ t.1 1)
    (hue : u.1 0 ≤ u.1 1) (hlev : max (levelSum t) innerLevel = max (levelSum u) innerLevel)
    (h : G.edgeHalfPoint L f t = G.edgeHalfPoint L g u) :
    L.toCellulatedSpace f t = L.toCellulatedSpace g u := by
  have hl : bodyLevel (levelSum t) = bodyLevel (levelSum u) := by
    simp only [bodyLevel]
    rw [← sub_self innerLevel, max_sub_sub_right, max_sub_sub_right, max_comm, hlev, max_comm]
  have hh : bodyLevel (levelSum t) ∈ bodyLevels := bodyLevel_mem ht
  have hmt := (edgeCellPoint_mem (G := G) f ht hte).1
  have hmu := (edgeCellPoint_mem (G := G) g hu hue).1
  simp only [edgeHalfPoint, ← hl] at h
  have hdt := bandSet_subset_bandDom hh ((image_bandPoint hh).1.subset (mem_image_of_mem _ hmt))
  have hdu := bandSet_subset_bandDom hh ((image_bandPoint hh).1.subset (mem_image_of_mem _ hmu))
  have he : Γ.edge g.1.1.1 = Γ.edge f.1.1.1 := by
    by_contra hne
    exact Set.disjoint_left.1 (G.bandMap_disjoint hne) (h ▸ mem_image_of_mem _ hdu)
      (mem_image_of_mem _ hdt)
  rw [he] at h
  have hc := injOn_bandPoint hh hmt hmu ((G.bandMap_positive _).injOn hdt hdu h)
  clear h
  have h1 : levelSum t < 1 := by linarith
  have h1' : levelSum u < 1 := by linarith
  by_cases hd : g.1.1.1 = f.1.1.1
  · exact toCellulatedSpace_eq_of_edgeCellPoint h1 h1' hlev hd hc
  have hflip : g.1.1.1 = Γ.flip f.1.1.1 :=
    ((Γ.edge_eq_iff f.1.1.1 g.1.1.1).1 he.symm).resolve_left hd
  have htsum : 0 < t.1 0 + t.1 1 := by linarith [coordinates_add t]
  have husum : 0 < u.1 0 + u.1 1 := by linarith [coordinates_add u]
  have hl₀ : 0 ≤ t.1 0 / (t.1 0 + t.1 1) := div_nonneg (t.2.1 0) htsum.le
  have hl₁ : 0 ≤ u.1 0 / (u.1 0 + u.1 1) := div_nonneg (u.2.1 0) husum.le
  have hu0 : u.1 0 / (u.1 0 + u.1 1) = 0 := by
    have e1 := congrArg Prod.fst hc
    simp only [PlaquetteCurves.edgeCellPoint, he] at e1
    rcases (Γ.edge_eq_iff f.1.1.1 (G.tail (Γ.edge f.1.1.1))).1 (G.edge_tail _).symm with e₁ | e₁ <;>
      simp only [e₁, hflip, if_true, Γ.flip_ne, (Γ.flip_ne f.1.1.1).symm, if_false] at e1 <;>
      linarith
  have hu00 : u.1 0 = 0 := by simpa [husum.ne'] using hu0
  rw [hu0, ← L.edgeCellPoint_otherEnd G.tail G.edge_tail, ← hu0] at hc
  exact (toCellulatedSpace_eq_of_edgeCellPoint h1 h1' hlev
    (by rw [PlaquetteCurves.dart_otherEnd, hflip, Γ.flip_flip]) hc).trans
    ((L.toCellulatedSpace_eq_iff _ _ _ _).2 ⟨rfl, Setoid.symm' _
      (SimplexGluing.changeSetoid_change L.change (i := 0) hu00 g)⟩)

/-- A half at a vertex meets a half at an edge only between the halves. -/
theorem coordinate_eq_of_vertexHalf_eq_edgeHalf (hH : G.IsVertexSurface L H) {f g : L.Flag}
    {t u : stdSimplex ℝ (Fin 4)} (ht : levelSum t ≤ 1 / 2) (hu : levelSum u ≤ 1 / 2)
    (htv : t.1 1 ≤ t.1 0) (hue : u.1 0 ≤ u.1 1)
    (hlev : max (levelSum t) innerLevel = max (levelSum u) innerLevel)
    (h : G.vertexHalfPoint L H f t = G.edgeHalfPoint L g u) : u.1 0 = u.1 1 := by
  have hl : bodyLevel (levelSum t) = bodyLevel (levelSum u) := by
    simp only [bodyLevel]
    rw [← sub_self innerLevel, max_sub_sub_right, max_sub_sub_right, max_comm, hlev, max_comm]
  have hh : bodyLevel (levelSum t) ∈ bodyLevels := bodyLevel_mem ht
  have hh' := bodyLevels_subset hh
  have hmt := (conePoint_mem hH f (isVertexHalf_loweredPoint ht htv)).1
  have hmu := (edgeCellPoint_mem (G := G) g hu hue).1
  simp only [vertexHalfPoint, edgeHalfPoint, ← hl] at h
  set c := L.edgeCellPoint G.tail (G.mouthOffset L) g (u.1 0 / (u.1 0 + u.1 1))
    (planeCoords (loweredPoint u)) with hc
  set q := bodyPoint (bodyLevel (levelSum t)) (conePoint L H f (loweredPoint t)) with hq
  set k := bodyLevel (levelSum t) with hk
  have hqs : q ∈ bodySet k := (image_bodyPoint hh).1.subset (mem_image_of_mem _ hmt)
  have hps : bandPoint k c ∈ bandSet k := (image_bandPoint hh).1.subset (mem_image_of_mem _ hmu)
  have hpd := bandSet_subset_bandDom hh hps
  obtain ⟨-, hz, hp₀, hp₁⟩ := hps
  have hzc : (bandPoint k c).2.2 = bodyHeight k c.2.2 := rfl
  have hT : bodyTop k (bandPoint k c).2.2 = bodyRise k c.2.2 := by
    rw [hzc, bodyTop_bodyHeight hh' hmu.2.2]
  obtain ⟨hr₁, hr₂⟩ := bodyRise_mem hh' hmu.2.2
  have hsum : 0 < u.1 0 + u.1 1 := by linarith [coordinates_add u]
  have hlam : u.1 0 / (u.1 0 + u.1 1) = 1 / 2 → u.1 0 = u.1 1 := fun e => by
    rw [div_eq_iff hsum.ne'] at e
    linarith
  have hl₁ : u.1 0 / (u.1 0 + u.1 1) ≤ 1 / 2 := by rw [div_le_iff₀ hsum]; linarith
  have hl₀ : 0 ≤ u.1 0 / (u.1 0 + u.1 1) := div_nonneg (u.2.1 0) hsum.le
  have hτ : c.1 = 0 ∨ c.1 = 1 := by
    rcases G.overlap _ _ hpd _ q (bodySet_subset_vertexDom hh hqs) h.symm with
      ⟨hlt, hv⟩ | ⟨hlt, hv⟩
    · refine Or.inl ?_
      rw [G.bandMap_start _ _ hpd hlt, hv] at h
      have he := (G.vertexMap_positive _).injOn (bodySet_subset_vertexDom hh hqs) ?_ h
      · have hy := hqs.2.2.2
        rw [he] at hy
        simp only [hT] at hy hp₀
        simp only [bandPoint] at hy hp₀
        nlinarith [hmu.1.1, hmu.1.2]
      · have hpos : legPosition Γ G.base (G.tail (Γ.edge g.1.1.1)) ∈ Icc (-1 : ℝ) 1 := by
          unfold legPosition; split_ifs <;> norm_num
        exact ⟨⟨by linarith [hpd.2.1.2, hpos.1], by linarith [hpd.2.1.1, hpos.2]⟩,
          ⟨by linarith [hpd.1.1], by linarith⟩, hpd.2.2⟩
    · refine Or.inr ?_
      rw [G.bandMap_end _ _ hpd hlt, hv] at h
      have he := (G.vertexMap_positive _).injOn (bodySet_subset_vertexDom hh hqs) ?_ h
      · have hy := hqs.2.2.2
        rw [he] at hy
        simp only [hT] at hy hp₁
        simp only [bandPoint] at hy hp₁
        nlinarith [hmu.1.1, hmu.1.2]
      · have hpos : legPosition Γ G.base (Γ.flip (G.tail (Γ.edge g.1.1.1))) ∈
            Icc (-1 : ℝ) 1 := by
          unfold legPosition; split_ifs <;> norm_num
        exact ⟨⟨by linarith [hpd.2.1.1, hpos.1], by linarith [hpd.2.1.2, hpos.2]⟩,
          ⟨by linarith [hpd.1.2], by linarith⟩, hpd.2.2⟩
  refine hlam ?_
  simp only [hc, PlaquetteCurves.edgeCellPoint] at hτ
  split_ifs at hτ <;> rcases hτ with e | e <;> dsimp only at e <;> linarith

/-- **The map is one to one up to the sum `1 / 2`.** -/
theorem injOn_bodyMap (hH : G.IsVertexSurface L H) (hpass : ∀ d, L.HasPassage d) :
    InjOn (G.bodyMap L H) {y | L.cellLevel y ≤ 1 / 2} := by
  have := Fintype.ofFinite D
  have hmid := L.mid_ne_zero_of_hasPassage hpass
  have hlinks : ∀ f g : L.Flag, Γ.vert f.1.1.1 = Γ.vert g.1.1.1 →
      SimplexGluing.changeSetoid L.change {i | i ≠ 0} f g := L.hasConnectedLinks hpass
  intro y hy y' hy' h
  have hlev : max (L.cellLevel y) innerLevel = max (L.cellLevel y') innerLevel := by
    have hi : innerLevel ≤ 1 / 2 := by norm_num [innerLevel]
    have key : ∀ {a b : L.cellulatedSpace}, L.cellLevel a ≤ 1 / 2 → L.cellLevel b ≤ 1 / 2 →
        G.bodyMap L H a = G.bodyMap L H b →
        max (L.cellLevel b) innerLevel ≤ max (L.cellLevel a) innerLevel := by
      intro a b ha hb hab
      have hr : max (L.cellLevel a) innerLevel ∈ Icc innerLevel (1 / 2) :=
        ⟨le_max_right _ _, max_le ha hi⟩
      refine max_le ((bodyMap_mem_closedBodyAt_iff hH hmid hb hr).1 ?_) (le_max_right _ _)
      exact hab ▸ (bodyMap_mem_closedBodyAt_iff hH hmid ha hr).2 (le_max_left _ _)
    exact le_antisymm (key hy' hy h.symm) (key hy hy' h)
  obtain ⟨f, t, rfl⟩ : ∃ f t, L.toCellulatedSpace f t = y := SimplexGluing.exists_mk_eq _ y
  obtain ⟨g, u, rfl⟩ : ∃ f t, L.toCellulatedSpace f t = y' := SimplexGluing.exists_mk_eq _ y'
  change max (levelSum t) _ = max (levelSum u) _ at hlev
  change levelSum t ≤ 1 / 2 at hy
  change levelSum u ≤ 1 / 2 at hy'
  rcases le_total (t.1 1) (t.1 0) with htv | hte <;>
    rcases le_total (u.1 1) (u.1 0) with huv | hue
  · rw [bodyMap_vertex f hy htv, bodyMap_vertex g hy' huv] at h
    exact toCellulatedSpace_eq_of_vertexHalfPoint hH hlinks hy hy' htv huv hlev h
  · rw [bodyMap_vertex f hy htv, bodyMap_edge hH g hy' hue] at h
    have e := coordinate_eq_of_vertexHalf_eq_edgeHalf hH hy hy' htv hue hlev h
    rw [← vertexHalfPoint_eq_edgeHalfPoint hH g hy' e] at h
    exact toCellulatedSpace_eq_of_vertexHalfPoint hH hlinks hy hy' htv e.ge hlev h
  · rw [bodyMap_edge hH f hy hte, bodyMap_vertex g hy' huv] at h
    have e := coordinate_eq_of_vertexHalf_eq_edgeHalf hH hy' hy huv hte hlev.symm h.symm
    rw [← vertexHalfPoint_eq_edgeHalfPoint hH f hy e] at h
    exact toCellulatedSpace_eq_of_vertexHalfPoint hH hlinks hy hy' e.ge huv hlev h
  · rw [bodyMap_edge hH f hy hte, bodyMap_edge hH g hy' hue] at h
    exact toCellulatedSpace_eq_of_edgeHalfPoint hy hy' hte hue hlev h

/-- A point of the inner level is moved to from the sum of any level. -/
theorem exists_raise {x : stdSimplex ℝ (Fin 4)} (hx : levelSum x ≤ innerLevel) {k : ℝ}
    (hk : k ∈ bodyLevels) (hor : k = 5 / 8 ∨ levelSum x = innerLevel) :
    ∃ t, levelSum t ≤ 1 / 2 ∧ loweredPoint t = x ∧ bodyLevel (levelSum t) = k := by
  rcases hor with rfl | he
  · exact ⟨x, hx.trans (by norm_num [innerLevel]), loweredPoint_of_le hx, bodyLevel_of_le hx⟩
  · obtain ⟨r, hr, rfl⟩ := exists_bodyLevel_eq hk
    obtain ⟨t, ht, htx⟩ := exists_loweredPoint_eq he hr.1 (hr.2.trans_lt (by norm_num))
    exact ⟨t, ht.trans_le hr.2, htx, by rw [ht]⟩

/-- The box of a vertex is filled at every level. -/
theorem exists_vertexHalfPoint_eq (hH : G.IsVertexSurface L H)
    (hmid : ∀ e, ∃ top, L.mid e top ≠ 0) {k : ℝ} (hk : k ∈ bodyLevels) {v : V}
    {c : ℝ × ℝ × ℝ} (hc : c ∈ bodyBox)
    (hor : k = 5 / 8 ∨ c ∉ bodyBoxOpen ∧ ¬ G.IsMouth v c) :
    ∃ y, L.cellLevel y ≤ 1 / 2 ∧ G.bodyMap L H y = G.vertexMap v (bodyPoint k c) := by
  have hσ1 : boxGauge c ≤ 1 := (boxGauge_iff c).1.2 hc
  have hσ0 : 0 ≤ boxGauge c :=
    le_trans (abs_nonneg _) ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨b, hb, hbc⟩ : ∃ b ∈ bodyBox \ bodyBoxOpen,
      c = boxCentre + boxGauge c • (b - boxCentre) := by
    rcases hσ0.lt_or_eq with hpos | h0
    · refine ⟨boxCentre + (boxGauge c)⁻¹ • (c - boxCentre), ?_, ?_⟩
      · have hg : boxGauge (boxCentre + (boxGauge c)⁻¹ • (c - boxCentre)) = 1 := by
          rw [boxGauge_cone (inv_nonneg.2 hσ0), inv_mul_cancel₀ hpos.ne']
        exact ⟨(boxGauge_iff _).1.1 hg.le, fun h => ((boxGauge_iff _).2.2 h).ne hg⟩
      · rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, add_sub_cancel]
    · refine ⟨(15 / 8, 1 / 2, 0), ⟨⟨⟨by norm_num, le_rfl⟩, ⟨by norm_num, by norm_num⟩,
        by norm_num, by norm_num⟩, fun h => lt_irrefl _ h.1.2⟩, ?_⟩
      have hg := h0.symm
      simp only [boxGauge] at hg
      obtain ⟨h₁, h₂⟩ := max_le_iff.1 hg.le
      obtain ⟨h₂, h₃⟩ := max_le_iff.1 h₂
      have e₁ : c.1 = 0 := abs_nonpos_iff.1 (by linarith)
      have e₂ : c.2.1 = 1 / 2 := by linarith [abs_nonpos_iff.1 h₂]
      have e₃ : c.2.2 = 0 := abs_nonpos_iff.1 h₃
      rw [← h0, zero_smul, add_zero]
      exact Prod.ext e₁ (Prod.ext e₂ e₃)
  obtain ⟨y, hyv, hyb⟩ := (hH.image v).symm.subset hb
  obtain ⟨f, u, rfl⟩ := SimplexGluing.exists_mk_eq _ y
  change Γ.vert f.1.1.1 = v at hyv
  obtain ⟨x, hx, hxr, hxu, hxl⟩ := exists_coneCoords u (σ := boxGauge c) ⟨hσ0, hσ1⟩
  have hlevel : k = 5 / 8 ∨ levelSum x = innerLevel := by
    refine hor.imp_right fun ⟨hopen, hmouth⟩ => ?_
    have hg : boxGauge c = 1 := hσ1.antisymm (not_lt.1 fun h => hopen ((boxGauge_iff c).2.1 h))
    refine hxl ⟨not_lt.1 fun h => hmouth ?_, hg⟩
    rw [hbc, hg, one_smul, add_sub_cancel, ← hyb, ← hyv]
    exact (isMouth_iff hH hmid f u).2 h
  obtain ⟨t, ht, htx, htk⟩ := exists_raise hx.levelSum_le hk hlevel
  have htv : t.1 1 ≤ t.1 0 := (loweredPoint_le_iff (by linarith)).1 (htx ▸ hx.edge_le)
  refine ⟨L.toCellulatedSpace f t, ht, ?_⟩
  rw [bodyMap_vertex f ht htv, vertexHalfPoint, htk, htx, hyv]
  congr 2
  rcases hσ0.lt_or_eq with hpos | h0
  · have hu : linkPoint x = u := Subtype.ext (hx.linkPoint_val.trans (hxu hpos))
    rw [conePoint, hxr, hu, hyb, ← hbc]
  · rw [conePoint, hxr, ← h0, zero_smul, add_zero, hbc, ← h0, zero_smul, add_zero]

/-- The box of an edge is filled at every level. -/
theorem exists_edgeHalfPoint_eq (hH : G.IsVertexSurface L H)
    (hmid : ∀ e, ∃ top, L.mid e top ≠ 0) {k : ℝ} (hk : k ∈ bodyLevels) {e : E}
    {c : ℝ × ℝ × ℝ} (hc : c ∈ bandBox)
    (hor : k = 5 / 8 ∨ (|c.2.1| = 7 / 8 ∨ |c.2.2| = 1)) :
    ∃ y, L.cellLevel y ≤ 1 / 2 ∧ G.bodyMap L H y = G.bandMap e (bandPoint k c) := by
  obtain ⟨τ, w, ζ⟩ := c
  obtain ⟨hτ, hw, hζ⟩ := hc
  dsimp only at hτ hw hζ hor
  have main : ∀ (d : D) (X lam : ℝ), Γ.edge d = e → |X| = |w| / 4 → lam ∈ Icc (0 : ℝ) (1 / 2) →
      (∀ f : L.Flag, f.1.1.1 = d → ∀ p, L.mouthPoint (G.mouthOffset L) f p = (X, ζ) →
        L.edgeCellPoint G.tail (G.mouthOffset L) f lam p = (τ, w, ζ)) →
      ∃ y, L.cellLevel y ≤ 1 / 2 ∧ G.bodyMap L H y = G.bandMap e (bandPoint k (τ, w, ζ)) := by
    intro d X lam hd hX hlam hval
    have hw' := abs_le.2 hw
    obtain ⟨f, p, hf, hp1, hp2, hp, hm⟩ := L.exists_mouthPoint_eq (G.mouthOffset L)
      ((hmid (Γ.edge d)).imp fun _ => Nat.pos_of_ne_zero) (X := X) (Z := ζ)
      (by rw [hX]; linarith) (abs_le.2 hζ)
    have hg := PlaquetteCurves.gauge_mouthPoint
      (fun d top => G.isRimOffset_mouthOffset L d top) f hp1 hp2
    rw [hm] at hg
    set σ : ℝ := innerLevel * (p.1 + p.2) with hσdef
    have hi : (0 : ℝ) < innerLevel := by norm_num [innerLevel]
    have hi1 : innerLevel < 1 := by norm_num [innerLevel]
    have hσ₀ : 0 ≤ σ := mul_nonneg hi.le (add_nonneg hp1 hp2)
    have hσ₁ : σ ≤ innerLevel := mul_le_of_le_one_right hi.le hp
    let x : stdSimplex ℝ (Fin 4) :=
      ⟨![lam * (1 - σ), (1 - lam) * (1 - σ), innerLevel * p.1, innerLevel * p.2], fun i => by
        fin_cases i
        exacts [mul_nonneg hlam.1 (by linarith), mul_nonneg (by linarith [hlam.2]) (by linarith),
          mul_nonneg hi.le hp1, mul_nonneg hi.le hp2],
        by simp [Fin.sum_univ_four, σ]; ring⟩
    have hxs : levelSum x = σ := by simp [levelSum, x, σ]; ring
    have hlevel : k = 5 / 8 ∨ levelSum x = innerLevel := by
      refine hor.imp_right fun hface => ?_
      have hone : p.1 + p.2 = 1 := by
        refine le_antisymm hp ?_
        rw [← hg]
        dsimp only
        rcases hface with h | h
        · exact le_max_of_le_left (by rw [hX]; linarith)
        · exact le_max_of_le_right h.ge
      rw [hxs, hσdef, hone, mul_one]
    obtain ⟨t, ht, htx, htk⟩ := exists_raise (hxs ▸ hσ₁) hk hlevel
    have h1 : levelSum t < 1 := by linarith
    have hratio : t.1 0 / (t.1 0 + t.1 1) = lam := by
      rw [← loweredPoint_ratio h1, htx]
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← add_mul, add_sub_cancel, one_mul, mul_div_assoc, div_self (by linarith), mul_one]
    have hte : t.1 0 ≤ t.1 1 := by
      have hsum : 0 < t.1 0 + t.1 1 := by linarith [coordinates_add t]
      have := hratio.trans_le hlam.2
      rw [div_le_iff₀ hsum] at this
      linarith
    refine ⟨L.toCellulatedSpace f t, ht, ?_⟩
    have hplane : planeCoords x = p := by simp [planeCoords, x, hi.ne']
    rw [bodyMap_edge hH f ht hte, edgeHalfPoint, htk, htx, hratio, hplane, hf, hd,
      hval f hf p hm]
  rcases le_total τ (1 / 2) with hle | hle
  · refine main (G.tail e) (-w / 4) (1 / 2 - τ) (G.edge_tail e)
      (by rw [abs_div, abs_neg]; norm_num) ⟨by linarith, by linarith [hτ.1]⟩ fun f hf p hm => ?_
    simp only [PlaquetteCurves.edgeCellPoint, hf, G.edge_tail, if_true, hm]
    ext <;> first | rfl | (dsimp only; ring)
  · refine main (Γ.flip (G.tail e)) (w / 4) (τ - 1 / 2) (by rw [Γ.edge_flip_apply, G.edge_tail])
      (by rw [abs_div]; norm_num) ⟨by linarith, by linarith [hτ.2]⟩ fun f hf p hm => ?_
    simp only [PlaquetteCurves.edgeCellPoint, hf, Γ.edge_flip_apply, G.edge_tail,
      (Γ.flip_ne (G.tail e)).symm, if_false, hm]
    ext <;> first | rfl | (dsimp only; ring)

/-- **The map fills the closed body of the level `11 / 16`.** -/
theorem exists_bodyMap_eq [Finite V] [Finite E] (hH : G.IsVertexSurface L H)
    (hmid : ∀ e, ∃ top, L.mid e top ≠ 0) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ G.closedBodyAt (11 / 16)) :
    ∃ y, L.cellLevel y ≤ 1 / 2 ∧ G.bodyMap L H y = q := by
  obtain ⟨k, hk, hmem, hor⟩ := exists_level (h := 11 / 16) ⟨by norm_num, le_rfl⟩ hq
  have hkL : k ∈ bodyLevels := hk
  rcases (mem_closedBodyAt_iff hkL).1 hmem with ⟨v, c, hc, rfl⟩ | ⟨e, c, hc, rfl⟩
  · refine exists_vertexHalfPoint_eq hH hmid hkL hc (hor.imp_right fun hout => ⟨fun h => ?_,
      fun h => hout (vertexMap_bodyPoint_mem hkL h)⟩)
    exact hout (vertexMap_bodyPoint_mem_of_open hkL v h)
  · refine exists_edgeHalfPoint_eq hH hmid hkL hc (hor.imp_right fun hout => ?_)
    obtain ⟨hτ, hw, hζ⟩ := hc
    by_contra hne
    rw [not_or] at hne
    exact hout (bandMap_bandPoint_mem hkL e hτ ((abs_le.2 hw).lt_of_ne hne.1)
      ((abs_le.2 hζ).lt_of_ne hne.2))

end LatticeConjectures.Skein.ThickGraph
