/-
Line fields with one singular point.
-/
import Canon.Lemmas.HandleCalculus.LineField.Proofs.Existence
import Canon.Lemmas.HandleCalculus.LineField.Proofs.FineTriangulation
import Canon.Lemmas.HandleCalculus.LineField.Proofs.GatheringTree
import Canon.Other.Proofs.Lemmas.Manifold.PL.SingularDisc

/-!
# Line fields with one singular point

A cut-open surface carries pushed pairs, pushes off the sheet along the boundary, with any given
interior point as their only singular point: the finitely many singular points of an extension
are joined to the given one by paths in the interior, and the triangles of a fine triangulation
meeting the paths are chained through their sides to the star of that point.

## Main results

* `HandleCalculus.LineField.exists_pairs_one_singular`: the pairs.
-/

noncomputable section

open Set Topology Filter Geometry Geometry.SimplicialComplex Function Canon Canon.Ends

namespace HandleCalculus.LineField

section Surface

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [DecidableEq V]
  [FiniteDimensional ℝ V] {K C : SimplicialComplex ℝ V}

/-- The triangles at a vertex of a surface are chained through their sides. -/
theorem reflTransGen_shareFacet_vertex (hK : K.IsCombinatorialManifoldWithBoundary 2) {v : V}
    {a b : Finset V} (ha : a ∈ K.faces) (hva : v ∈ a) (hac : a.card = 3) (hb : b ∈ K.faces)
    (hvb : v ∈ b) (hbc : b.card = 3) :
    Relation.ReflTransGen (fun s t => v ∈ t ∧ ShareFacet K 2 s t) a b := by
  have hvK : {v} ∈ K.faces :=
    K.down_closed ha (Finset.singleton_subset_iff.2 hva) (Finset.singleton_nonempty v)
  have hmem : ∀ t ∈ K.faces, v ∈ t → t.card = 3 → t.erase v ∈ (K.link {v}).faces := by
    intro t ht hvt htc
    refine ⟨K.down_closed ht (Finset.erase_subset v t)
      (Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hvt]; omega)),
      Finset.disjoint_singleton_left.2 (Finset.notMem_erase v t),
      by rwa [← Finset.insert_eq, Finset.insert_erase hvt]⟩
  have hfin := finite_link hK.1 {v}
  have hball := hK.2 v hvK
  have h := reflTransGen_shareFacet (m := 0)
    (isCombinatorialManifoldWithBoundary_sphere_or_ball hfin hball)
    (isPreconnected_space_sphere_or_ball hfin hball)
    (hmem a ha hva hac) (by rw [Finset.card_erase_of_mem hva]; omega)
    (hmem b hb hvb hbc) (by rw [Finset.card_erase_of_mem hvb]; omega)
  rw [← Finset.insert_erase hva, ← Finset.insert_erase hvb]
  revert h
  generalize b.erase v = q
  intro h
  induction h with
  | refl => exact .refl
  | @tail s t _ hst ih =>
    refine ih.tail ⟨Finset.mem_insert_self v t, ?_⟩
    obtain ⟨⟨-, hvs, hsK⟩, ⟨-, hvt, htK⟩, hsc, htc, hc⟩ := hst
    rw [Finset.disjoint_singleton_left] at hvs hvt
    refine ⟨by rwa [Finset.insert_eq], by rwa [Finset.insert_eq], ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hvs, hsc]
    · rw [Finset.card_insert_of_notMem hvt, htc]
    · rw [← Finset.insert_inter_distrib, Finset.card_insert_of_notMem
        (fun hv ↦ hvs (Finset.mem_inter.1 hv).1), hc]

omit [DecidableEq V] in
/-- A finite complex has a subdivision with small faces and a given point of its space as a
vertex. -/
theorem exists_fine_subdivision_vertex (hC : C.faces.Finite) {y : V} (hy : y ∈ C.space) {ε : ℝ}
    (hε : 0 < ε) : ∃ K : SimplicialComplex ℝ V, K.faces.Finite ∧ IsSubdivision K C ∧
      {y} ∈ K.faces ∧ ∀ s ∈ K.faces, ∀ x ∈ convexHull ℝ (s : Set V),
        ∀ z ∈ convexHull ℝ (s : Set V), dist x z ≤ ε := by
  obtain ⟨C', hC', hsub, -, hfull⟩ := exists_subdivision hC ∅ (finite_singleton ({y} : Finset V))
  obtain ⟨s, hs, hys⟩ := Canon.exists_face_mem_openFace C' (hsub.space_eq.symm ▸ hy)
  have hsy : convexHull ℝ (s : Set V) ⊆ {y} := by
    simpa using hfull {{y}} subset_rfl s hs (.inr ⟨y, hys, by simp⟩)
  obtain rfl : s = {y} := (Finset.Nonempty.subset_singleton_iff (C'.nonempty_of_mem_faces hs)).1
    fun u hu => Finset.mem_singleton.2 (hsy (subset_convexHull ℝ _ hu))
  obtain ⟨K, hK, hsub', hmesh⟩ := exists_isSubdivision_dist_le hC' hε
  refine ⟨K, hK, ⟨hsub'.space_eq.trans hsub.space_eq, fun t ht => ?_⟩,
    singleton_mem_of_isSubdivision hsub' hs, hmesh⟩
  obtain ⟨r, hr, htr⟩ := hsub'.exists_face t ht
  obtain ⟨q, hq, hrq⟩ := hsub.exists_face r hr
  exact ⟨q, hq, htr.trans (convexHull_min hrq (convex_convexHull ℝ _))⟩

end Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [FiniteDimensional ℝ E] {k : ℕ} {W : SimplicialComplex ℝ E} {X : Set E} {x₀ : E}
  {C : SimplicialComplex ℝ (Fin k → ℝ)} {f : (Fin k → ℝ) → E}

omit [DecidableEq E] [FiniteDimensional ℝ E] in
/-- Interior points of a cut-open surface of a region are joined by paths in the interior. -/
theorem joinedIn_interior (h : IsCutSurface X (regionAt X x₀) C f) {y z : Fin k → ℝ}
    (hy : y ∈ C.space \ (C.boundary 2).space) (hz : z ∈ C.space \ (C.boundary 2).space) :
    JoinedIn (C.space \ (C.boundary 2).space) y z := by
  classical
  set I := C.space \ (C.boundary 2).space
  have hB : IsClosed (C.boundary 2).space :=
    (h.manifold.1.subset fun r hr => hr.1).isClosed_biUnion fun t _ =>
      t.finite_toSet.isClosed_convexHull ℝ
  have hI : IsPreconnected I := by
    have himg : invFunOn f I '' regionAt X x₀ = I := by
      rw [← h.interior.image_eq]
      exact h.interior.injOn.leftInvOn_invFunOn.image_image
    rw [← himg]
    exact IsPreconnected.image isPreconnected_connectedComponentIn _
      (h.continuousOn_inverse regionAt_subset)
  refine hI.induction₂ (fun p q => JoinedIn I p q) (fun p hp => ?_) (fun p q r _ _ _ => .trans)
    (fun p q _ _ => .symm) hy hz
  obtain ⟨s, hs, hps⟩ := Canon.exists_face_mem_openFace C hp.1
  obtain ⟨U, hU, hpU, hstar⟩ := exists_star_nhds h.manifold.1 hs hps
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hU.inter hB.isOpen_compl) p ⟨hpU, hp.2⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p hr),
    self_mem_nhdsWithin] with q hq hqI
  obtain ⟨t, ht, hst, hqt⟩ := hstar q ⟨hqI.1, (hball hq).1⟩
  refine JoinedIn.of_segment_subset fun w hw => ⟨C.convexHull_subset_space ht ?_,
    (hball ((convex_ball p r).segment_subset (Metric.mem_ball_self hr) hq hw)).2⟩
  exact (convex_convexHull ℝ _).segment_subset (convexHull_mono (Finset.coe_subset.2 hst)
    (openFace_subset_convexHull s hps)) (openFace_subset_convexHull t hqt) hw

/-- **One singular point.**  A cut-open surface has pushed pairs, which along the boundary are
pushes off the sheet, with a given interior point as only singular point. -/
theorem exists_pairs_one_singular (ω : W.Orientation 4)
    (hW : W.IsCombinatorialManifoldWithBoundary 4) (hX : IsFlatSimpleSubpolyhedron X W.space)
    (h : IsCutSurface X (regionAt X x₀) C f) {y₀ : Fin k → ℝ}
    (hy₀ : y₀ ∈ C.space \ (C.boundary 2).space) :
    ∃ P, (∀ y ∈ (C.boundary 2).space,
        IsPushOffAt W.space X C.space (C.boundary 2).space f P y) ∧
      ∀ y ∈ C.space, y ∉ (C.boundary 2).space → y ≠ y₀ →
        HasPairs W.space X f C.space P y := by
  classical
  set B := (C.boundary 2).space
  have hB : IsClosed B := (h.manifold.1.subset fun r hr => hr.1).isClosed_biUnion fun t _ =>
    t.finite_toSet.isClosed_convexHull ℝ
  have hXW : X ⊆ W.space := fun e he => by
    obtain ⟨g, -, -, -, hg0, hgW, -, -⟩ := hX.2 e he
    exact hg0 ▸ hgW (mem_image_of_mem g (by simp))
  have hdisc : MapsTo f (C.space \ B) (discPoints X) := fun z hz =>
    regionAt_subset (h.interior.mapsTo hz)
  obtain ⟨P₀, U, hU, hBU, hP₀, hP₀U⟩ := exists_boundary_pairs ω hW hX h
  obtain ⟨P₁, S, hS, hPB, hP₁⟩ := exists_pairs_extension hX h.manifold.1
    (fun t ht => card_le_of_isCombinatorialManifoldWithBoundary h.manifold ht) hXW h.continuousOn
    hdisc hB IsCutSurface.boundary_subset hU hBU hP₀U
  -- paths to the singular points
  have hjoin : ∀ s : ↥(insert y₀ S), JoinedIn (C.space \ B) y₀ s := fun ⟨s, hs⟩ =>
    joinedIn_interior h hy₀ (by
      rcases Finset.mem_insert.1 hs with rfl | hs
      exacts [hy₀, hS hs])
  set Γ : Set (Fin k → ℝ) := ⋃ s, range (hjoin s).somePath
  have hΓc : IsCompact Γ := isCompact_iUnion fun s => isCompact_range (hjoin s).somePath.continuous
  have hΓp : IsPreconnected Γ := isPreconnected_iUnion
    ⟨y₀, mem_iInter.2 fun s => ⟨0, (hjoin s).somePath.source⟩⟩
    fun s => isPreconnected_range (hjoin s).somePath.continuous
  have hΓI : Γ ⊆ C.space \ B := iUnion_subset fun s => range_subset_iff.2 (hjoin s).somePath_mem
  have hSΓ : ∀ s ∈ insert y₀ S, s ∈ Γ := fun s hs =>
    mem_iUnion.2 ⟨⟨s, hs⟩, 1, (hjoin _).somePath.target⟩
  have hy₀Γ : y₀ ∈ Γ := hSΓ y₀ (Finset.mem_insert_self _ _)
  obtain ⟨ρ, hρ, hρB⟩ := hΓc.exists_cthickening_subset_open hB.isOpen_compl
    fun z hz => (hΓI hz).2
  have hpt : ∀ y : Γ, ∃ O : Set (Fin k → ℝ), IsOpen O ∧ ↑y ∈ O ∧
      ∃ g O', IsPatch W.space X g O' ∧ MapsTo f (C.space ∩ O) O' := by
    rintro ⟨y, hy⟩
    obtain ⟨g, O', hg, hyO⟩ := exists_isPatch hX (hdisc (hΓI hy))
    obtain ⟨O, hO, hOpre⟩ := continuousOn_iff'.1 h.continuousOn O' hg.isOpen
    exact ⟨O, hO, (hOpre.subset ⟨hyO, (hΓI hy).1⟩).1, g, O', hg,
      fun z hz => (hOpre.superset ⟨hz.2, hz.1⟩).1⟩
  choose O hO hmemO gO OO hgO hfO using hpt
  obtain ⟨δ, hδ, hδO⟩ := lebesgue_number_lemma_of_metric hΓc hO
    fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hmemO _⟩
  obtain ⟨K, hKfin, hsub, hy₀K, hmesh⟩ := exists_fine_subdivision_vertex h.manifold.1 hy₀.1
    (lt_min (half_pos hρ) (half_pos hδ))
  have hK : K.IsCombinatorialManifoldWithBoundary 2 :=
    isCombinatorialManifoldWithBoundary_of_bijOn (m := 1) h.manifold hKfin
      ⟨Canon.isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ _) _,
        hsub.space_eq ▸ bijOn_id _⟩
  have hspace : ∀ {t : Finset (Fin k → ℝ)}, t ∈ K.faces →
      convexHull ℝ (t : Set (Fin k → ℝ)) ⊆ C.space := fun ht =>
    hsub.space_eq ▸ K.convexHull_subset_space ht
  have hnear : ∀ t ∈ K.faces, ∀ p ∈ Γ, p ∈ convexHull ℝ (t : Set (Fin k → ℝ)) →
      ∃ i, ∀ z ∈ convexHull ℝ (t : Set (Fin k → ℝ)), z ∉ B ∧ f z ∈ OO i ∩ X := by
    intro t ht p hp hpt
    obtain ⟨i, hi⟩ := hδO p hp
    refine ⟨i, fun z hz => ?_⟩
    have hzB : z ∉ B := hρB (Metric.mem_cthickening_of_dist_le z p ρ Γ hp
      (((hmesh t ht z hz p hpt).trans (min_le_left _ _)).trans (by linarith)))
    exact ⟨hzB, hfO i ⟨hspace ht hz, hi (Metric.mem_ball.2 (((hmesh t ht z hz p hpt).trans
      (min_le_right _ _)).trans_lt (by linarith)))⟩, (hdisc ⟨hspace ht hz, hzB⟩).1⟩
  let F₀ : Set (Finset (Fin k → ℝ)) := {t ∈ K.faces |
    ∃ w ∈ K.faces, t ⊆ w ∧ w.card = 3 ∧ Disjoint (convexHull ℝ (w : Set (Fin k → ℝ))) Γ}
  have hmeet : ∀ t ∈ F₀, Disjoint (convexHull ℝ (t : Set (Fin k → ℝ))) Γ :=
    fun t ⟨_, w, _, htw, _, hw⟩ => hw.mono_left (convexHull_mono (Finset.coe_subset.2 htw))
  have hout : ∀ t ∈ K.faces, t ∉ F₀ → ∃ w ∈ K.faces, t ⊆ w ∧ w.card = 3 ∧
      ∃ p ∈ Γ, p ∈ convexHull ℝ (w : Set (Fin k → ℝ)) := fun t ht htF => by
    obtain ⟨w, hw, htw, hwc⟩ := exists_topFace (m := 1) hK ht
    obtain ⟨p, hpw, hp⟩ := not_disjoint_iff.1 fun hd => htF ⟨ht, w, hw, htw, hwc, hd⟩
    exact ⟨w, hw, htw, hwc, p, hp, hpw⟩
  have hnot : ∀ {t : Finset (Fin k → ℝ)} {p}, p ∈ Γ → p ∈ convexHull ℝ (t : Set (Fin k → ℝ)) →
      t ∉ F₀ := fun hp hpt htF => disjoint_left.1 (hmeet _ htF) hpt hp
  have hpatch : ∀ t ∈ K.faces, t ∉ F₀ → Disjoint (convexHull ℝ (t : Set (Fin k → ℝ))) B ∧
      ∃ g O, IsPatch W.space X g O ∧
        MapsTo f (convexHull ℝ (t : Set (Fin k → ℝ))) (O ∩ X) := fun t ht htF => by
    obtain ⟨w, hw, htw, -, p, hp, hpw⟩ := hout t ht htF
    obtain ⟨i, hi⟩ := hnear w hw p hp hpw
    have htw' := convexHull_mono (𝕜 := ℝ) (Finset.coe_subset.2 htw)
    exact ⟨disjoint_left.2 fun z hz => (hi z (htw' hz)).1, _, _, hgO i,
      fun z hz => (hi z (htw' hz)).2⟩
  have hstar : ∃ g O, IsPatch W.space X g O ∧
      ∀ t ∈ K.faces, y₀ ∈ t → MapsTo f (convexHull ℝ (t : Set (Fin k → ℝ))) (O ∩ X) := by
    obtain ⟨i, hi⟩ := hδO y₀ hy₀Γ
    refine ⟨_, _, hgO i, fun t ht hyt z hz => ⟨hfO i ⟨hspace ht hz, hi (Metric.mem_ball.2 ?_)⟩, ?_⟩⟩
    · exact ((hmesh t ht z hz y₀ (subset_convexHull ℝ _ hyt)).trans
        (min_le_right _ _)).trans_lt (by linarith)
    · obtain ⟨j, hj⟩ := hnear t ht y₀ hy₀Γ (subset_convexHull ℝ _ hyt)
      exact (hj z hz).2.2
  have htri := fun e (he : e ∈ K.faces) (hec : e.card = 2) => (ncard_triangles_eq hK he hec).2
  have hedge : ∀ e ∈ F₀, e.card = 2 → ∀ a ∈ K.faces, ∀ b ∈ K.faces, a.card = 3 → b.card = 3 →
      e ⊆ a → e ⊆ b → a ∉ F₀ → b ∉ F₀ → a = b := by
    intro e ⟨he, w, hw, hew, hwc, hd⟩ hec a ha b hb hac hbc hea heb haF hbF
    by_contra hab
    have hwF : w ∈ F₀ := ⟨hw, w, hw, subset_rfl, hwc, hd⟩
    have h3 : ({w, a, b} : Set (Finset (Fin k → ℝ))) ⊆
        {u | u ∈ K.faces ∧ e ⊆ u ∧ u.card = 3} := by
      rintro u (rfl | rfl | rfl)
      exacts [⟨hw, hew, hwc⟩, ⟨ha, hea, hac⟩, ⟨hb, heb, hbc⟩]
    have hle := (ncard_le_ncard h3 (hKfin.subset fun u hu => hu.1)).trans (htri e he hec)
    rw [ncard_insert_of_notMem (by simp [show w ≠ a from fun e => haF (e ▸ hwF),
      show w ≠ b from fun e => hbF (e ▸ hwF)]), ncard_pair hab] at hle
    omega
  have hchain : ∀ t ∈ K.faces, t.card = 3 → t ∉ F₀ → ∃ t₀, y₀ ∈ t₀ ∧
      Relation.ReflTransGen (fun a b => b ∉ F₀ ∧ ShareFacet K 2 a b) t₀ t := by
    intro t ht htc htF
    by_contra hn
    let Q : Finset (Fin k → ℝ) → Prop := fun u => ∃ t₀, y₀ ∈ t₀ ∧
      Relation.ReflTransGen (fun a b => b ∉ F₀ ∧ ShareFacet K 2 a b) t₀ u
    have hcl : ∀ q : Finset (Fin k → ℝ) → Prop, IsClosed (⋃ u ∈ {u | u ∈ K.faces ∧ u.card = 3 ∧
        q u}, convexHull ℝ (u : Set (Fin k → ℝ))) := fun q =>
      (hKfin.subset fun u hu => hu.1).isClosed_biUnion fun u _ =>
        u.finite_toSet.isClosed_convexHull ℝ
    obtain ⟨w, hw, hyw, hwc⟩ := exists_topFace (m := 1) hK hy₀K
    rw [Finset.singleton_subset_iff] at hyw
    obtain ⟨p, hptw, hp⟩ := not_disjoint_iff.1 fun hd => htF ⟨ht, t, ht, subset_rfl, htc, hd⟩
    obtain ⟨x, hx, hx₁, hx₂⟩ := isPreconnected_closed_iff.1 hΓp _ _ (hcl Q) (hcl fun u => ¬ Q u)
      (fun z hz => by
        obtain ⟨u, hu, hzu⟩ := mem_space_iff.1 (hsub.space_eq.symm ▸ (hΓI hz).1)
        obtain ⟨u', hu', huu, huc⟩ := exists_topFace (m := 1) hK hu
        have hz' := convexHull_mono (Finset.coe_subset.2 huu) hzu
        by_cases hQ : Q u'
        exacts [.inl (mem_iUnion₂.2 ⟨u', ⟨hu', huc, hQ⟩, hz'⟩),
          .inr (mem_iUnion₂.2 ⟨u', ⟨hu', huc, hQ⟩, hz'⟩)])
      ⟨y₀, hy₀Γ, mem_iUnion₂.2 ⟨w, ⟨hw, hwc, w, hyw, .refl⟩, subset_convexHull ℝ _ hyw⟩⟩
      ⟨p, hp, mem_iUnion₂.2 ⟨t, ⟨ht, htc, hn⟩, hptw⟩⟩
    obtain ⟨a, ⟨ha, hac, t₀, hy₀t, hta⟩, hxa⟩ := mem_iUnion₂.1 hx₁
    obtain ⟨b, ⟨hb, hbc, hbn⟩, hxb⟩ := mem_iUnion₂.1 hx₂
    have hxab : x ∈ convexHull ℝ ((a ∩ b : Finset _) : Set (Fin k → ℝ)) := by
      rw [Finset.coe_inter]; exact K.inter_subset_convexHull ha hb ⟨hxa, hxb⟩
    have hne : (a ∩ b).Nonempty := Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨x, hxab⟩)
    have hab : a ≠ b := fun e => hbn ⟨t₀, hy₀t, e ▸ hta⟩
    have hlt : (a ∩ b).card < 3 := hac ▸ Finset.card_lt_card (Finset.inter_subset_left.ssubset_of_ne
      fun e => hab (Finset.eq_of_subset_of_card_le (Finset.inter_eq_left.1 e) (by omega)))
    refine hbn ⟨t₀, hy₀t, hta.trans ?_⟩
    have hpos := hne.card_pos
    obtain h1 | h2 : (a ∩ b).card = 1 ∨ (a ∩ b).card = 2 := by omega
    · obtain ⟨v, hv⟩ := Finset.card_eq_one.1 h1
      obtain rfl : x = v := by simpa [hv] using hxab
      obtain ⟨hva, hvb⟩ := Finset.mem_inter.1 (hv.symm ▸ Finset.mem_singleton_self x)
      exact Relation.ReflTransGen.mono (fun s u hsu =>
        ⟨hnot hx (subset_convexHull ℝ _ hsu.1), hsu.2⟩) _ _
        (reflTransGen_shareFacet_vertex hK ha hva hac hb hvb hbc)
    · exact .single ⟨hnot hx hxb, ha, hb, hac, hbc, h2⟩
  obtain ⟨P, hP, hPh⟩ := exists_pairs_gathering (K := K) (B := B) (P₀ := P₁) hK htri hXW
    (hsub.space_eq.symm ▸ h.continuousOn) (F₀ := F₀) (fun t ht => ht.1)
    (fun t ⟨ht, w, hw, htw, hwc, hd⟩ u hu hne =>
      ⟨K.down_closed ht hu hne, w, hw, hu.trans htw, hwc, hd⟩) hpatch hy₀K
    (fun t ht hyt => hnot hy₀Γ (subset_convexHull ℝ _ hyt)) hstar hedge hchain fun y hy hyB => by
      obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 hy
      obtain ⟨N, hN, hNP⟩ := hP₁ y (hspace ht.1 hyt) hyB fun hyS =>
        hnot (hSΓ y (Finset.mem_insert_of_mem hyS)) hyt ht
      exact ⟨N, nhdsWithin_mono y (iUnion₂_subset fun t ht => hspace ht.1) hN, hNP⟩
  rw [hsub.space_eq] at hPh
  refine ⟨P, fun y hy => isPushOffAt_congr (hP₀ y hy) ?_, hPh⟩
  filter_upwards [hPB y hy, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds y (half_pos hρ)),
    self_mem_nhdsWithin] with z hz hzy hzC
  refine (hP ?_).trans hz
  obtain ⟨t, ht, hzt⟩ := mem_space_iff.1 (hsub.space_eq.symm ▸ hzC)
  obtain ⟨w, hw, htw, hwc⟩ := exists_topFace (m := 1) hK ht
  refine mem_iUnion₂.2 ⟨t, ⟨ht, w, hw, htw, hwc, disjoint_left.2 fun p hpw hp => ?_⟩, hzt⟩
  exact hρB (Metric.mem_cthickening_of_dist_le y p ρ Γ hp (by
    linarith [dist_triangle y z p, Metric.mem_ball.1 hzy, dist_comm y z,
      (hmesh w hw z (convexHull_mono (Finset.coe_subset.2 htw) hzt) p hpw).trans
        (min_le_left _ _)])) hy

end HandleCalculus.LineField

end
