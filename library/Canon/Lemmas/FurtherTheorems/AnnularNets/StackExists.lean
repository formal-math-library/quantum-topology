import Canon.Lemmas.FurtherTheorems.AnnularNets.HeightMap
import Canon.Lemmas.FurtherTheorems.AnnularNets.Join
import Canon.Lemmas.FurtherTheorems.AnnularNets.Straight

/-!
# Stacks of nets on the annulus exist

The lower legs of one net end where the upper legs of the next one start when the first is squeezed
upwards and the second downwards. There they are joined.

## Main results

* `FurtherTheorems.AnnularNets.Net.exists_top`, `Net.exists_bottom`: the ends of a net.
* `FurtherTheorems.AnnularNets.exists_isStack`: one net on top of another.
-/

namespace FurtherTheorems.AnnularNets

open CategoryTheory MonoidalCategory Set Topology Filter
open BordismPresentation.StringNet BordismPresentation.StringNets
open scoped Manifold

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [Preadditive C]

variable {V W : CirclePoints C}

/-- The points of a net outside the open annulus. -/
theorem Net.exists_of_mem_support (G : Net V W) {x : Cylinder} (hx : x ∈ G.support) :
    height x ∈ Ioo 0 1 ∨ (∃ p ∈ V.points, ∃ y ∈ Icc (3 / 4 : ℝ) 2, x = proj ⟨p.1, y⟩) ∨
      ∃ p ∈ W.points, ∃ y ∈ Icc (-1 : ℝ) (1 / 4), x = proj ⟨p.1, y⟩ := by
  obtain ⟨ε, hε, ha⟩ := G.agree
  by_cases hK : height x ∈ Icc ε (1 - ε)
  · exact .inl ⟨hε.trans_le hK.1, hK.2.trans_lt (by linarith)⟩
  obtain ⟨q, hq, τ, hτ, rfl⟩ := exists_of_mem_support_segments (mem_support_of_occursOutside
    G.toColouredGraph (isClosed_Icc.preimage continuous_snd) ha.1 hx hK)
  have h0 := hτ.1
  have h1 := hτ.2
  refine .inr ((List.mem_append.1 hq).imp (fun h => ?_) fun h => ?_) <;>
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
  · exact ⟨p, hp, 2 + τ * (3 / 4 - 2), ⟨by linarith, by linarith⟩, congrArg proj (Complex.ext
      (by simp [AffineMap.lineMap_apply]) (by simp [AffineMap.lineMap_apply]; ring))⟩
  · exact ⟨p, hp, 1 / 4 + τ * (-1 - 1 / 4), ⟨by linarith, by linarith⟩, congrArg proj (Complex.ext
      (by simp [AffineMap.lineMap_apply]) (by simp [AffineMap.lineMap_apply]; ring))⟩

/-- An end of a segment in a graph in which the segments occur. -/
theorem exists_end_of_segments (G : ColouredGraph C orientation univ) {L : List (ℂ × ℂ × C)}
    {K : Set Cylinder} (ho : (segments L).OccursOutside G.toGraphData K) {p : ℂ × ℂ × C}
    (hp : p ∈ L) (b : Bool) (hK : proj (cond b p.1 p.2.1) ∉ K) :
    ∃ e, G.colour e = p.2.2 ∧ G.halfEdges (endVertex G.toGraphData e b) = [(e, b)] ∧
      G.vertex (endVertex G.toGraphData e b) = proj (cond b p.1 p.2.1) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  set j : Fin L.length := ⟨i, hi⟩
  have hv : (segments L).vertex (segmentEnd L j b) = proj (cond b L[i].1 L[i].2.1) := by
    rw [vertex_segmentEnd]
    cases b
    · exact congrArg proj (AffineMap.lineMap_apply_one _ _)
    · exact congrArg proj (AffineMap.lineMap_apply_zero _ _)
  obtain ⟨v, hv', he, -, -⟩ := ho.2 (segmentEnd L j b) (hv ▸ hK)
  rw [GraphData.ends, halfEdges_segmentEnd, List.map_singleton] at he
  obtain ⟨⟨e, b'⟩, h1, h2⟩ := List.map_eq_singleton_iff.1 he.symm
  obtain ⟨hc, rfl⟩ := Prod.mk.inj h2
  have hve : endVertex G.toGraphData e b' = v := by
    have := (G.mem_halfEdges v (e, b')).1 (h1 ▸ List.mem_singleton_self _)
    cases b' <;> exact this
  exact ⟨e, hc, by rw [hve, h1], by rw [hve, hv', hv]⟩

/-- The ends of a net on top. -/
theorem Net.exists_top (G : Net V W) {p : ℝ × C} (hp : p ∈ V.points) :
    ∃ e, G.colour e = p.2 ∧ G.halfEdges (endVertex G.toGraphData e true) = [(e, true)] ∧
      G.vertex (endVertex G.toGraphData e true) = proj ⟨p.1, 2⟩ := by
  obtain ⟨ε, hε, ha⟩ := G.agree
  exact exists_end_of_segments G.toColouredGraph ha.2
    (List.mem_append_left _ (List.mem_map_of_mem hp)) true fun h =>
      absurd (show (2 : ℝ) ≤ 1 - ε from h.2) (by linarith)

/-- The ends of a net below. -/
theorem Net.exists_bottom (G : Net V W) {p : ℝ × C} (hp : p ∈ W.points) :
    ∃ e, G.colour e = p.2 ∧ G.halfEdges (endVertex G.toGraphData e false) = [(e, false)] ∧
      G.vertex (endVertex G.toGraphData e false) = proj ⟨p.1, -1⟩ := by
  obtain ⟨ε, hε, ha⟩ := G.agree
  exact exists_end_of_segments G.toColouredGraph ha.2
    (List.mem_append_right _ (List.mem_map_of_mem hp)) false fun h =>
      absurd (show ε ≤ -1 from h.1) (by linarith)

variable {V₁ V₂ V₃ V' W' : CirclePoints C}

/-- The legs on top depend only on the points there. -/
theorem legs_top : (legs V W).AgreeOutside (legs V W') {x | height x ≤ 1 / 4} := by
  have key : ∀ {W W' : CirclePoints C},
      (legs V W).OccursOutside (legs V W') {x | height x ≤ 1 / 4} := fun {W W'} => by
    refine segments_occursOutside_of_affine fun q hq a b ha hab hb hn =>
      (List.mem_append.1 hq).elim (fun h => ?_) fun h => (hn a ⟨le_rfl, hab⟩ ?_).elim
    · exact ⟨q, List.mem_append_left _ h, rfl, 0, 1, one_pos, by simp, by simpa, by simpa, by simp,
        by simp⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
      refine (lineMap_im _ _ _).trans_le ?_
      norm_num
      exact ha
  exact ⟨key, key⟩

/-- The legs below depend only on the points there. -/
theorem legs_bottom : (legs V W).AgreeOutside (legs V' W) {x | 3 / 4 ≤ height x} := by
  have key : ∀ {V V' : CirclePoints C},
      (legs V W).OccursOutside (legs V' W) {x | 3 / 4 ≤ height x} := fun {V V'} => by
    refine segments_occursOutside_of_affine fun q hq a b ha hab hb hn =>
      (List.mem_append.1 hq).symm.elim (fun h => ?_) fun h => (hn a ⟨le_rfl, hab⟩ ?_).elim
    · exact ⟨q, List.mem_append_right _ h, rfl, 0, 1, one_pos, by simp, by simpa, by simpa,
        by simp, by simp⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
      refine (lineMap_im _ _ _).ge.trans' ?_
      norm_num
      linarith
  exact ⟨key, key⟩

omit [Preadditive C] in
/-- What occurs outside two closed sets whose complements are disjoint occurs outside the
intersection. -/
theorem occursOutside_of_disjoint {S : Type*} [TopologicalSpace S] {G G' : GraphData C S}
    (hG : ∀ e, ContinuousOn (G.edge e) (Icc 0 1)) {K K' : Set S} (hK : IsClosed K)
    (hK' : IsClosed K') (hd : Disjoint Kᶜ K'ᶜ) (h : G.OccursOutside G' K)
    (h' : G.OccursOutside G' K') : G.OccursOutside G' (K ∩ K') := by
  refine ⟨fun e a ha b hb hab hn => ?_, fun v hv => ?_⟩
  · have hI : IsPreconnected (G.edge e '' Icc a b) :=
      isPreconnected_Icc.image _ ((hG e).mono (Icc_subset_Icc ha.1 hb.2))
    rcases hI.subset_or_subset hK.isOpen_compl hK'.isOpen_compl hd (by
      rintro _ ⟨t, ht, rfl⟩
      exact not_and_or.1 (hn t ht)) with h0 | h0
    · exact h.1 e a ha b hb hab fun t ht => h0 (mem_image_of_mem _ ht)
    · exact h'.1 e a ha b hb hab fun t ht => h0 (mem_image_of_mem _ ht)
  · exact (not_and_or.1 hv).elim (h.2 v) (h'.2 v)

theorem exists_heightMap_up : ∃ f : ℝ ≃o ℝ, (∀ x, f x = max x ((x + 1) / 2)) ∧
    ⇑(heightMap f) = up ∧ IsSurfaceAut orientation (heightMap f) := by
  obtain ⟨f, hf, hf'⟩ := exists_orderIso_max (α := 1 / 2) (by norm_num) (1 / 2)
  have h : ∀ x, f x = max x ((x + 1) / 2) := fun x => by
    rw [hf]
    ring_nf
  exact ⟨f, h, funext fun x => Prod.ext rfl (h x.2), hf'⟩

theorem exists_heightMap_down : ∃ f : ℝ ≃o ℝ, (∀ x, f x = min x (x / 2)) ∧
    ⇑(heightMap f) = down ∧ IsSurfaceAut orientation (heightMap f) := by
  obtain ⟨f, hf, hf'⟩ := exists_orderIso_min (α := 1 / 2) (by norm_num) 0
  have h : ∀ x, f x = min x (x / 2) := fun x => by
    rw [hf]
    ring_nf
  exact ⟨f, h, funext fun x => Prod.ext rfl (h x.2), hf'⟩

/-- A net squeezed upwards has the same legs on top. -/
theorem Net.up_agreeOutside (G : Net V W) : ∃ η > (0 : ℝ), η < 1 / 2 ∧
    (mapData up G.toGraphData).AgreeOutside (legs V W) {x | height x ≤ 1 - η} := by
  obtain ⟨ε, hε, ha⟩ := G.agree
  obtain ⟨ε', hε', htop, -⟩ := G.exists_isStraight
  obtain ⟨f, hf, e, hf'⟩ := exists_heightMap_up
  obtain ⟨η, hη, hη'⟩ := exists_between (show 0 < min (min ε (ε' / 2)) (1 / 2) by positivity)
  simp only [lt_min_iff] at hη'
  obtain ⟨⟨h1, h2⟩, h3⟩ := hη'
  refine ⟨η, hη, h3, AgreeOutside.trans (G' := G.toGraphData) ?_ (agreeOutside_mono (fun x hx =>
    hx.2.trans (by linarith)) ha)⟩
  have hf1 : f (1 - ε') = 1 - ε' / 2 := by
    rw [hf, max_eq_right (by linarith)]
    ring
  have hf2 : f 2 = 2 := by
    rw [hf]
    norm_num
  have h₁ := (isStraight_mapData f htop (s := 1 - η) (t := 3 / 2) (by linarith) (by linarith)
    (by linarith)).agreeOutside (G := mapGraph hf' (mapsTo_univ _ _) G.toColouredGraph)
      (G' := G.toColouredGraph) (by linarith) (htop _ _ (by linarith) (by linarith) (by norm_num))
  have hK : IsClosed {x : Cylinder | height x ≤ 1} := isClosed_Iic.preimage continuous_snd
  have hK' : IsClosed {x : Cylinder | height x ∈ Ioo (1 - η) (3 / 2)}ᶜ :=
    (isOpen_Ioo.preimage continuous_snd).isClosed_compl
  have h₂ : (mapData (heightMap f) G.toGraphData).AgreeOutside G.toGraphData {x | height x ≤ 1} :=
    agreeOutside_mapData (ψ := id) G.toColouredGraph (heightMap f).continuous continuous_id hK
      (fun x hx => Prod.ext rfl ?_) fun x hx => Prod.ext rfl ?_
  · rw [← e]
    have hsub : {x : Cylinder | height x ∉ Icc (1 - η) (3 / 2)} ⊆
        {x | height x ∈ Ioo (1 - η) (3 / 2)}ᶜ := fun x hx hx' => hx (Ioo_subset_Icc_self hx')
    refine agreeOutside_mono ?_ (agreeOutside_inter (mapGraph hf' (mapsTo_univ _ _)
      G.toColouredGraph) G.toColouredGraph hK hK' h₂ (agreeOutside_mono hsub h₁))
    rintro x ⟨hx, hx'⟩
    by_contra h
    exact hx' ⟨not_le.1 h, lt_of_le_of_lt hx (by norm_num)⟩
  · have hx : 1 < f (height x) := not_le.1 hx
    change f (height x) = height x
    rw [hf, lt_max_iff] at hx
    rw [hf, max_eq_left (by rcases hx with h | h <;> linarith)]
  · have hx : 1 < height x := not_le.1 hx
    exact (hf _).trans (max_eq_left (show (height x + 1) / 2 ≤ height x by linarith))

/-- A net squeezed downwards has the same legs below. -/
theorem Net.down_agreeOutside (G : Net V W) : ∃ η > (0 : ℝ), η < 1 / 2 ∧
    (mapData down G.toGraphData).AgreeOutside (legs V W) {x | η ≤ height x} := by
  obtain ⟨ε, hε, ha⟩ := G.agree
  obtain ⟨ε', hε', -, hbot⟩ := G.exists_isStraight
  obtain ⟨f, hf, e, hf'⟩ := exists_heightMap_down
  obtain ⟨η, hη, hη'⟩ := exists_between (show 0 < min (min ε (ε' / 2)) (1 / 2) by positivity)
  simp only [lt_min_iff] at hη'
  obtain ⟨⟨h1, h2⟩, h3⟩ := hη'
  refine ⟨η, hη, h3, AgreeOutside.trans (G' := G.toGraphData) ?_ (agreeOutside_mono (fun x hx =>
    (by linarith : η ≤ ε).trans hx.1) ha)⟩
  have hf1 : f ε' = ε' / 2 := by
    rw [hf, min_eq_right (by linarith)]
  have hf2 : f (-1) = -1 := by
    rw [hf]
    norm_num
  have h₁ := (isStraight_mapData f hbot (s := -1 / 2) (t := η) (by linarith) (by linarith)
    (by linarith)).agreeOutside (G := mapGraph hf' (mapsTo_univ _ _) G.toColouredGraph)
      (G' := G.toColouredGraph) (by linarith) (hbot _ _ (by norm_num) (by linarith) (by linarith))
  have hK : IsClosed {x : Cylinder | 0 ≤ height x} := isClosed_Ici.preimage continuous_snd
  have hK' : IsClosed {x : Cylinder | height x ∈ Ioo (-1 / 2) η}ᶜ :=
    (isOpen_Ioo.preimage continuous_snd).isClosed_compl
  have h₂ : (mapData (heightMap f) G.toGraphData).AgreeOutside G.toGraphData {x | 0 ≤ height x} :=
    agreeOutside_mapData (ψ := id) G.toColouredGraph (heightMap f).continuous continuous_id hK
      (fun x hx => Prod.ext rfl ?_) fun x hx => Prod.ext rfl ?_
  · rw [← e]
    have hsub : {x : Cylinder | height x ∉ Icc (-1 / 2) η} ⊆
        {x | height x ∈ Ioo (-1 / 2) η}ᶜ := fun x hx hx' => hx (Ioo_subset_Icc_self hx')
    refine agreeOutside_mono ?_ (agreeOutside_inter (mapGraph hf' (mapsTo_univ _ _)
      G.toColouredGraph) G.toColouredGraph hK hK' h₂ (agreeOutside_mono hsub h₁))
    rintro x ⟨hx, hx'⟩
    by_contra h
    exact hx' ⟨lt_of_lt_of_le (by norm_num) hx, not_le.1 h⟩
  · have hx : f (height x) < 0 := not_le.1 hx
    change f (height x) = height x
    rw [hf, min_lt_iff] at hx
    rw [hf, min_eq_left (by rcases hx with h | h <;> linarith)]
  · have hx : height x < 0 := not_le.1 hx
    exact (hf _).trans (min_eq_left (show height x ≤ height x / 2 by linarith))

omit [Preadditive C] in
/-- Two graphs that meet in ends of vertical strands are joined there. -/
theorem exists_joint (S₁ S₂ : ColouredGraph C orientation (univ : Set Cylinder)) {m : ℝ}
    (h₁ : ∀ p ∈ V.points, ∃ e, S₁.colour e = p.2 ∧
      S₁.halfEdges (endVertex S₁.toGraphData e false) = [(e, false)] ∧
        S₁.vertex (endVertex S₁.toGraphData e false) = proj ⟨p.1, m⟩)
    (h₂ : ∀ p ∈ V.points, ∃ e, S₂.colour e = p.2 ∧
      S₂.halfEdges (endVertex S₂.toGraphData e true) = [(e, true)] ∧
        S₂.vertex (endVertex S₂.toGraphData e true) = proj ⟨p.1, m⟩)
    (hs : ∀ x ∈ S₁.support, x ∈ S₂.support → ∃ p ∈ V.points, x = proj ⟨p.1, m⟩) :
    ∃ J : ColouredGraph C orientation (univ : Set Cylinder),
      J.AgreeOutside S₁.toGraphData S₂.support ∧ J.AgreeOutside S₂.toGraphData S₁.support ∧
        ∀ v, ∀ p ∈ V.points, J.vertex v ≠ proj ⟨p.1, m⟩ := by
  choose e₁ hc₁ hh₁ hv₁ using fun i : Fin V.points.length => h₁ _ (V.points.getElem_mem i.2)
  choose e₂ hc₂ hh₂ hv₂ using fun i : Fin V.points.length => h₂ _ (V.points.getElem_mem i.2)
  have hinj : ∀ i j : Fin V.points.length,
      proj ⟨V.points[i].1, m⟩ = proj ⟨V.points[j].1, m⟩ → i = j := by
    have key : ∀ i j : Fin V.points.length, i < j →
        proj ⟨V.points[i].1, m⟩ ≠ proj ⟨V.points[j].1, m⟩ := fun i j h =>
      proj_ne_of_lt (List.pairwise_iff_getElem.1 V.pairwise i j i.2 j.2 h) (by
        have hi : 0 < V.points[i].1 := (V.mem _ (V.points.getElem_mem i.2)).1
        have hj : V.points[j].1 < 1 := (V.mem _ (V.points.getElem_mem j.2)).2
        simp only
        linarith)
    intro i j h
    by_contra hij
    exact (lt_or_gt_of_ne hij).elim (fun h' => key i j h' h) fun h' => key j i h' h.symm
  have H : IsJoint (G := Bool.rec S₂ S₁) (I := Fin V.points.length) (e := Bool.rec e₂ e₁) :=
    { injective := by
        rintro (_ | _) i j h
        · exact hinj i j ((hv₂ i).symm.trans ((congrArg _ (congrArg _ h)).trans (hv₂ j)))
        · exact hinj i j ((hv₁ i).symm.trans ((congrArg _ (congrArg _ h)).trans (hv₁ j)))
      colour := fun i => (hc₁ i).trans (hc₂ i).symm
      halfEdges := by
        rintro (_ | _) i
        exacts [hh₂ i, hh₁ i]
      vertex := fun i => (hv₁ i).trans (hv₂ i).symm
      support := fun x hx hx' => by
        obtain ⟨p, hp, rfl⟩ := hs x hx hx'
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
        exact ⟨⟨i, hi⟩, (hv₁ ⟨i, hi⟩).symm⟩ }
  refine ⟨H.graph, H.agreeOutside (b := true) (b' := false) (by simp),
    H.agreeOutside (b := false) (b' := true) (by simp), fun v p hp => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  exact fun h => H.vertex_ne v ⟨i, hi⟩ (h.trans (hv₁ ⟨i, hi⟩).symm)

/-- **Stacks exist**: every two nets that fit have a net that is one on top of the other. -/
theorem exists_isStack (G₁ : Net V₁ V₂) (G₂ : Net V₂ V₃) : ∃ G : Net V₁ V₃, IsStack G₁ G₂ G := by
  obtain ⟨ε₁, hε₁, -, hbot⟩ := G₁.exists_isStraight
  obtain ⟨ε₂, hε₂, htop, -⟩ := G₂.exists_isStraight
  obtain ⟨u, hu, eu, hu'⟩ := exists_heightMap_up
  obtain ⟨d, hd, ed, hd'⟩ := exists_heightMap_down
  obtain ⟨η₁, hη₁, hη₁', a₁⟩ := G₁.up_agreeOutside
  obtain ⟨η₂, hη₂, hη₂', a₂⟩ := G₂.down_agreeOutside
  obtain ⟨ε, hε, hε'⟩ := exists_between (show 0 < min (min ε₁ ε₂) 1 by positivity)
  simp only [lt_min_iff] at hε'
  obtain ⟨⟨h1, h2⟩, h3⟩ := hε'
  obtain ⟨f, hf, hfu, hf'⟩ := exists_liftUp (half_pos hε)
  obtain ⟨g, hg, hgd, hg'⟩ := exists_lowerDown (half_pos hε)
  set R₁ := mapGraph hu' (mapsTo_univ _ univ) G₁.toColouredGraph
  set R₂ := mapGraph hd' (mapsTo_univ _ univ) G₂.toColouredGraph
  set S₁ := mapGraph hf' (mapsTo_univ _ univ) G₁.toColouredGraph
  set S₂ := mapGraph hg' (mapsTo_univ _ univ) G₂.toColouredGraph
  -- where the images are
  have hS₁ : ∀ x ∈ S₁.support, 1 / 2 ≤ height x ∧ (height x = 1 / 2 → ∃ p ∈ V₂.points,
      x = proj ⟨p.1, 1 / 2⟩) := by
    rw [support_mapData]
    rintro _ ⟨x, hx, rfl⟩
    change 1 / 2 ≤ f (height x) ∧ (f (height x) = 1 / 2 → _)
    rw [← hf, f.le_iff_le, f.injective.eq_iff]
    have hx' := G₁.exists_of_mem_support hx
    refine ⟨?_, fun h => ?_⟩
    · rcases hx' with h | ⟨p, -, y, hy, rfl⟩ | ⟨p, -, y, hy, rfl⟩
      exacts [by linarith [h.1], le_trans (by norm_num) hy.1, hy.1]
    · rcases hx' with h' | ⟨p, -, y, hy, rfl⟩ | ⟨p, hp, y, hy, rfl⟩
      · linarith [h'.1]
      · obtain rfl : y = -1 := h
        norm_num at hy
      · obtain rfl : y = -1 := h
        exact ⟨p, hp, rfl⟩
  have hS₂ : ∀ x ∈ S₂.support, height x ≤ 1 / 2 ∧ (height x = 1 / 2 → ∃ p ∈ V₂.points,
      x = proj ⟨p.1, 1 / 2⟩) := by
    rw [support_mapData]
    rintro _ ⟨x, hx, rfl⟩
    change g (height x) ≤ 1 / 2 ∧ (g (height x) = 1 / 2 → _)
    rw [← hg, g.le_iff_le, g.injective.eq_iff]
    have hx' := G₂.exists_of_mem_support hx
    refine ⟨?_, fun h => ?_⟩
    · rcases hx' with h | ⟨p, -, y, hy, rfl⟩ | ⟨p, -, y, hy, rfl⟩
      exacts [by linarith [h.2], hy.2, le_trans hy.2 (by norm_num)]
    · rcases hx' with h' | ⟨p, hp, y, hy, rfl⟩ | ⟨p, -, y, hy, rfl⟩
      · linarith [h'.2]
      · obtain rfl : y = 2 := h
        exact ⟨p, hp, rfl⟩
      · obtain rfl : y = 2 := h
        norm_num at hy
  obtain ⟨J, hJ₁, hJ₂, hJv⟩ := exists_joint (V := V₂) S₁ S₂ (m := 1 / 2)
    (fun p hp => by
      obtain ⟨e, hc, hh, hv⟩ := G₁.exists_bottom hp
      exact ⟨e, hc, hh, (congrArg (heightMap f) hv).trans (Prod.ext rfl hf)⟩)
    (fun p hp => by
      obtain ⟨e, hc, hh, hv⟩ := G₂.exists_top hp
      exact ⟨e, hc, hh, (congrArg (heightMap g) hv).trans (Prod.ext rfl hg)⟩)
    fun x hx hx' => (hS₁ x hx).2 ((hS₂ x hx').1.antisymm (hS₁ x hx).1)
  have hJs : ∀ x ∈ J.support, height x = 1 / 2 → ∃ p ∈ V₂.points, x = proj ⟨p.1, 1 / 2⟩ := by
    intro x hx h
    by_cases hx₂ : x ∈ S₂.support
    · exact (hS₂ x hx₂).2 h
    · exact (hS₁ x (mem_support_of_occursOutside J (isClosed_support S₂) hJ₁.1 hx hx₂)).2 h
  replace hJ₁ := agreeOutside_mono (K' := {x | height x ≤ 1 / 2}) (fun x hx => (hS₂ x hx).1) hJ₁
  replace hJ₂ := agreeOutside_mono (K' := {x | 1 / 2 ≤ height x}) (fun x hx => (hS₁ x hx).1) hJ₂
  -- the strands where the images meet
  have ham : (1 - ε) / 2 < 1 / 2 := by linarith
  have hmb : 1 / 2 < (1 + ε) / 2 := by linarith
  have joint : ∀ R : ColouredGraph C orientation (univ : Set Cylinder), (∀ s t, (1 - ε) / 2 < s →
      s < t → t < (1 + ε) / 2 → IsStraight R.toGraphData V₂.points s t) →
        J.AgreeOutside R.toGraphData {x | height x ∉ Ioo ((1 - ε) / 2) ((1 + ε) / 2)} := by
    refine fun R hR => agreeOutside_of_joint ham hmb hJ₁ hJ₂ (fun s t hs hst ht =>
      isStraight_mapData f hbot (hf.trans_lt hs) hst (ht.trans ?_)) (fun s t hs hst ht =>
        isStraight_mapData g htop (hs.trans_le' ?_) hst (ht.trans_eq hg.symm)) hR
      (fun v hv => ?_) fun x hx => ?_
    · rw [hfu _ (by linarith), lt_max_iff]
      exact .inr (by linarith)
    · rw [hgd _ (by linarith), min_le_iff]
      exact .inr (by linarith)
    · obtain ⟨p, hp, h⟩ := hJs _ (.inl ⟨v, rfl⟩) hv
      exact hJv v p hp h
    · obtain ⟨p, hp, h⟩ := hJs _ hx rfl
      obtain ⟨⟨n, hn⟩, -⟩ := proj_eq_iff.1 h
      exact ⟨p, hp, n, by simp only at hn; linarith⟩
  have b₁ := joint R₁ fun s t hs hst ht => isStraight_mapData u hbot
    (hs.trans_le' (by rw [hu]; norm_num; linarith)) hst
    (ht.trans (by rw [hu, lt_max_iff]; exact .inr (by linarith)))
  have b₂ := joint R₂ fun s t hs hst ht => isStraight_mapData d htop
    (hs.trans_le' (by rw [hd, min_le_iff]; exact .inr (by linarith))) hst
    (ht.trans (by rw [hd]; norm_num; linarith))
  -- the graph is one net on top of the other
  have hK : ∀ a b, IsClosed {x : Cylinder | height x ∉ Ioo a b} := fun a b =>
    (isOpen_Ioo.preimage continuous_snd).isClosed_compl
  have hK₁ : ∀ a, IsClosed {x : Cylinder | height x ≤ a} := fun a =>
    isClosed_Iic.preimage continuous_snd
  have hK₂ : ∀ a, IsClosed {x : Cylinder | a ≤ height x} := fun a =>
    isClosed_Ici.preimage continuous_snd
  have c₁ : S₁.AgreeOutside R₁.toGraphData {x | height x ≤ f (ε / 2)} := by
    have hfu' : f (ε / 2) = u (ε / 2) := (hfu _ le_rfl).trans (hu _).symm
    have key : ∀ x : Cylinder, ε / 2 < height x → heightMap f x = heightMap u x := fun x hx =>
      Prod.ext rfl ((hfu _ hx.le).trans (hu _).symm)
    exact agreeOutside_mapData G₁.toColouredGraph (heightMap f).continuous (heightMap u).continuous
      (hK₁ _) (fun x hx => key x (f.lt_iff_lt.1 (not_le.1 hx))) fun x hx =>
        key x (u.lt_iff_lt.1 (hfu'.symm.trans_lt (not_le.1 hx)))
  have c₂ : S₂.AgreeOutside R₂.toGraphData {x | g (1 - ε / 2) ≤ height x} := by
    have hgd' : g (1 - ε / 2) = d (1 - ε / 2) := (hgd _ le_rfl).trans (hd _).symm
    have key : ∀ x : Cylinder, height x < 1 - ε / 2 → heightMap g x = heightMap d x := fun x hx =>
      Prod.ext rfl ((hgd _ hx.le).trans (hd _).symm)
    exact agreeOutside_mapData G₂.toColouredGraph (heightMap g).continuous (heightMap d).continuous
      (hK₂ _) (fun x hx => key x (g.lt_iff_lt.1 (not_le.1 hx))) fun x hx =>
        key x (d.lt_iff_lt.1 ((not_le.1 hx).trans_eq hgd'))
  rw [hfu _ le_rfl, max_eq_right (by linarith)] at c₁
  rw [hgd _ le_rfl, min_eq_right (by linarith)] at c₂
  have d₁ : J.AgreeOutside (mapData up G₁.toGraphData) {x | height x ≤ 1 / 2 - ε / 2} := by
    rw [← eu]
    refine agreeOutside_mono ?_ (agreeOutside_inter J R₁ (hK _ _) (hK₁ _) b₁
      (AgreeOutside.trans (agreeOutside_mono (fun x hx => ?_) hJ₁) c₁))
    · rintro x ⟨hx, hx'⟩
      change height x ≤ _
      refine not_lt.1 fun h => hx ⟨?_, lt_of_le_of_lt hx' (by linarith)⟩
      linarith
    · exact (show height x ≤ 1 / 2 from hx).trans (by linarith)
  have d₂ : J.AgreeOutside (mapData down G₂.toGraphData) {x | 1 / 2 + ε / 2 ≤ height x} := by
    rw [← ed]
    refine agreeOutside_mono ?_ (agreeOutside_inter J R₂ (hK _ _) (hK₂ _) b₂
      (AgreeOutside.trans (agreeOutside_mono (fun x hx => ?_) hJ₂) c₂))
    · rintro x ⟨hx, hx'⟩
      change _ ≤ height x
      refine not_lt.1 fun h => hx ⟨lt_of_lt_of_le (by linarith) hx', ?_⟩
      linarith
    · exact (by linarith : (1 - ε / 2) / 2 ≤ 1 / 2).trans hx
  -- it is a net
  have e₁ : J.AgreeOutside (legs V₁ V₃) {x | height x ≤ 1 - η₁} := by
    refine AgreeOutside.trans (agreeOutside_mono (fun x hx => ?_) d₁)
      (AgreeOutside.trans a₁ (agreeOutside_mono (fun x hx => ?_) legs_top))
    · exact (show height x ≤ 1 / 2 - ε / 2 from hx).trans (by linarith)
    · exact (show height x ≤ 1 / 4 from hx).trans (by linarith)
  have e₂ : J.AgreeOutside (legs V₁ V₃) {x | η₂ ≤ height x} := by
    refine AgreeOutside.trans (agreeOutside_mono (fun x hx => ?_) d₂)
      (AgreeOutside.trans a₂ (agreeOutside_mono (fun x hx => ?_) legs_bottom))
    · exact (by linarith : η₂ ≤ 1 / 2 + ε / 2).trans hx
    · exact (by linarith : η₂ ≤ 3 / 4).trans hx
  have hd : Disjoint {x : Cylinder | height x ≤ 1 - η₁}ᶜ {x : Cylinder | η₂ ≤ height x}ᶜ :=
    disjoint_left.2 fun x hx hx' => hx ((not_le.1 (show ¬η₂ ≤ height x from hx')).le.trans
      (by linarith))
  exact ⟨⟨J, min η₁ η₂, lt_min hη₁ hη₂, agreeOutside_mono (K := {x | height x ≤ 1 - η₁} ∩
    {x | η₂ ≤ height x}) (fun x hx => ⟨(min_le_right _ _).trans hx.2, hx.1.trans
      (by linarith [min_le_left η₁ η₂])⟩)
    ⟨occursOutside_of_disjoint (continuousOn_graph_edge J) (hK₁ _) (hK₂ _) hd e₁.1 e₂.1,
      occursOutside_of_disjoint (fun e => (continuous_proj.comp
        AffineMap.lineMap_continuous).continuousOn) (hK₁ _) (hK₂ _) hd e₁.2 e₂.2⟩⟩,
    ε / 2, half_pos hε, d₁, d₂⟩

end FurtherTheorems.AnnularNets
