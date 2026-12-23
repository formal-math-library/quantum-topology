import Canon.Lemmas.Links2.Proofs.FareySet.Intersection
import Canon.Lemmas.Links2.Proofs.FareySet.Unicorn

/-!
# Unicorn paths

Two arcs of a punctured surface in minimal position, each with a chosen end, have a unicorn path.
The proofs describe its arcs by pairs of cusps: the pairs of the two arcs themselves, and the pairs
of the first cusp of one arc and the first cusp of a translate of the other. These are the same
arcs.

* `Published2.Links.FareySet.IsTaut.mk_unicornArc_eq`: the pair of cusps of a unicorn arc.
* `Published2.Links.FareySet.IsTaut.exists_isUnicornPath`: the unicorn path exists.
* `Published2.Links.FareySet.IsTaut.onPath_iff`: the arcs of one unicorn path.
* `Published2.Links.FareySet.mem_unicornSet_iff`: the arcs of all unicorn paths between two arcs.
-/

namespace Published2.Links.FareySet

open Filter Topology Set _root_.FareySet Published2.ArcGraph Teichmuller

variable {S Sbar E : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] [TopologicalSpace E]
  {G C ι : Type*} [Group G] [CircularOrder C] [MulAction G C] [MulAction G E]
  [SimplyConnectedSpace E] {p : E → S} {cusp : C → Filter E} {j : S → Sbar} {g₀ k : ℕ}
  {α β : ℝ → E} {s t : C × C}

/-- **Unicorn arcs.** The unicorn arc of a common point joins the first cusp of the first arc to the
first cusp of the translate of the second arc on which the common point lies. -/
theorem IsTaut.mk_unicornArc_eq (hS : Surface.IsPuncturedSurface j g₀ k)
    (T : IdealTriangulation G p cusp ι) (h : IsTaut G p cusp α β s t) {g : G} {x y : ℝ}
    (hxy : α x = g • β y) (hu : IsUnicornPoint (fun r => p (α r)) (fun r => p (β r)) x y)
    (e : ArcClass j) (he : IsLift (corner s (g • t)) (arcEquiv hS T e)) :
    IsotopyClass.mk (unicornArc (fun r => p (α r)) (fun r => p (β r)) (x, y)) = e.1 := by
  have hp := T.isQuotientCoveringMap
  have hr : range (fun r => p (broken α (fun r => g • β r) x y r)) =
      unicornArc (fun r => p (α r)) (fun r => p (β r)) (x, y) := by
    rw [range_comp' p, range_broken hxy, image_union, ← image_comp, ← image_comp]
    simp only [Function.comp_def, hp.map_smul, unicornArc]
  rw [← hr]
  refine mk_range_eq hS T e he (h.left.broken (h.right.smul T g) hxy) ?_
  have key : ∀ {r r' : ℝ}, r ≤ x → x < r' →
      p (broken α (fun r => g • β r) x y r) ≠ p (broken α (fun r => g • β r) x y r') := by
    intro r r' hr hr' he
    simp only [broken, if_pos hr, if_neg hr'.not_ge, hp.map_smul] at he
    have h1 : p (α r) = p (α x) := hu.2.2.le ⟨⟨r, hr, rfl⟩, ⟨x + y - r', by
      simp only [mem_Iic]; linarith, he.symm⟩⟩
    have h2 := h.injective_right (he.symm.trans (h1.trans hu.2.1))
    linarith
  intro r r' he
  rcases le_or_gt r x with hr | hr <;> rcases le_or_gt r' x with hr' | hr'
  · simp only [broken, if_pos hr, if_pos hr'] at he
    exact h.injective_left he
  · exact absurd he (key hr hr')
  · exact absurd he.symm (key hr' hr)
  · simp only [broken, if_neg hr.not_ge, if_neg hr'.not_ge, hp.map_smul] at he
    have := h.injective_right he
    linarith

/-- The two arcs are in minimal position. -/
theorem IsTaut.areArcsInMinimalPosition (hS : Surface.IsPuncturedSurface j g₀ k)
    (T : IdealTriangulation G p cusp ι) (h : IsTaut G p cusp α β s t) (c d : ArcClass j)
    (hs : IsLift s (arcEquiv hS T c)) (ht : IsLift t (arcEquiv hS T d)) :
    AreArcsInMinimalPosition (fun r => p (α r)) fun r => p (β r) :=
  ⟨(IsClosedEmbedding.of_continuous_injective_isClosedMap (h.left.isProperMap hS T).continuous
      h.injective_left (h.left.isProperMap hS T).isClosedMap).isEmbedding,
    (IsClosedEmbedding.of_continuous_injective_isClosedMap (h.right.isProperMap hS T).continuous
      h.injective_right (h.right.isProperMap hS T).isClosedMap).isEmbedding,
    h.inMinimalPosition hS T c d hs ht⟩

/-- Two arcs in minimal position with chosen ends have a unicorn path. -/
theorem IsTaut.exists_isUnicornPath (hS : Surface.IsPuncturedSurface j g₀ k)
    (T : IdealTriangulation G p cusp ι) (h : IsTaut G p cusp α β s t) (c d : ArcClass j)
    (hs : IsLift s (arcEquiv hS T c)) (ht : IsLift t (arcEquiv hS T d)) :
    ∃ q, IsUnicornPath (fun r => p (α r)) (fun r => p (β r)) q := by
  classical
  have := T.isFareyAction
  have hfin := finite_cr hS T s ht.isSimplePair
  have hfin' : {x | ∃ y, IsUnicornPoint (fun r => p (α r)) (fun r => p (β r)) x y}.Finite := by
    rw [← encard_lt_top_iff, ← h.encard_eq T, encard_lt_top_iff] at hfin
    refine Finite.of_injOn (f := fun x => p (α x)) ?_ h.injective_left.injOn hfin
    rintro x ⟨y, -, hxy, -⟩
    exact ⟨⟨x, rfl⟩, ⟨y, hxy.symm⟩⟩
  have hex : ∀ x ∈ {x | ∃ y, IsUnicornPoint (fun r => p (α r)) (fun r => p (β r)) x y},
    ∃ y, IsUnicornPoint (fun r => p (α r)) (fun r => p (β r)) x y := fun x hx => hx
  choose! y hy using hex
  refine ⟨_, h.areArcsInMinimalPosition hS T c d hs ht,
    (hfin'.toFinset.sort (· ≥ ·)).map fun x => (x, y x), fun q => ?_, ?_, rfl⟩
  · simp only [List.mem_map, Finset.mem_sort, Finite.mem_toFinset]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hy x hx
    · exact fun hq => ⟨q.1, ⟨_, hq⟩, Prod.ext rfl
        (h.injective_right ((hy q.1 ⟨_, hq⟩).2.1.symm.trans hq.2.1))⟩
  · refine List.pairwise_map.2 ((Finset.sortedGT_sort _).pairwise.imp_of_mem fun hx hx' hlt => ?_)
    simp only [Finset.mem_sort, Finite.mem_toFinset] at hx hx'
    refine ⟨hlt, not_le.1 fun hle => hlt.ne (h.injective_left ?_)⟩
    exact (hy _ hx).2.2.le ⟨⟨_, hlt.le, rfl⟩, ⟨_, hle, (hy _ hx').2.1.symm⟩⟩

/-- **One unicorn path.** The arcs of the unicorn path between two arcs in minimal position with
chosen ends are the arcs whose pairs of cusps are on the path between the pairs of the two arcs. -/
theorem IsTaut.onPath_iff (hS : Surface.IsPuncturedSurface j g₀ k)
    (T : IdealTriangulation G p cusp ι) (P : Placement G C) (h : IsTaut G p cusp α β s t)
    (c d e : ArcClass j) (hs : IsLift s (arcEquiv hS T c)) (ht : IsLift t (arcEquiv hS T d))
    {x : C × C} (hx : IsLift x (arcEquiv hS T e)) {q : List (Set S)}
    (hq : IsUnicornPath (fun r => p (α r)) (fun r => p (β r)) q) :
    P.OnPath s t x ↔ e.1 ∈ q.map IsotopyClass.mk := by
  have hp := T.isQuotientCoveringMap
  have := T.isFareyAction
  have hinj := (arcEquiv hS T).injective
  obtain ⟨hm, l, hl, -, rfl⟩ := hq
  have hc := mk_range_eq hS T c hs h.left h.injective_left
  have hd := mk_range_eq hS T d ht h.right h.injective_right
  have hcd : e.1 ∈ (range (fun r => p (α r)) :: (l.map (unicornArc (fun r => p (α r))
      fun r => p (β r)) ++ [range fun r => p (β r)])).map IsotopyClass.mk ↔
      e = c ∨ e = d ∨ ∃ y ∈ l, IsotopyClass.mk (unicornArc (fun r => p (α r))
        (fun r => p (β r)) y) = e.1 := by
    simp only [List.map_cons, List.map_append, List.map_map, List.map_nil, List.mem_cons, hc, hd,
      List.mem_append, List.mem_map, Function.comp_apply, List.not_mem_nil, or_false,
      or_comm (a := ∃ _, _)]
    exact or_congr Subtype.ext_iff.symm (or_congr Subtype.ext_iff.symm Iff.rfl)
  rw [hcd]
  -- unicorn lifts and unicorn points
  have key : ∀ {g : G} {y : ℝ × ℝ}, α y.1 = g • β y.2 → y ∈ l → ∃ f : ArcClass j,
      IsLift (corner s (g • t)) (arcEquiv hS T f) ∧
        IsotopyClass.mk (unicornArc (fun r => p (α r)) (fun r => p (β r)) y) = f.1 := by
    intro g y hgy hy
    have hu := (hl y).1 hy
    have hU := (h.isUnicornPoint_iff T P (ne_of_simple hs.isSimplePair)
      (ne_of_simple ht.isSimplePair) hm hgy).1 hu
    obtain ⟨f, hf⟩ := Placement.exists_isLift_eq (fun a b hab => isInnerPair hS T hab)
      (hU.isSimplePair hs.isSimplePair ht.isSimplePair)
    refine ⟨(arcEquiv hS T).symm f, ?_, ?_⟩
    · rwa [Equiv.apply_symm_apply]
    · exact h.mk_unicornArc_eq hS T hgy hu _ (by rwa [Equiv.apply_symm_apply])
  constructor
  · rintro ⟨g, he | he | ⟨m, hm', he⟩⟩
    · exact Or.inl (hinj ((hx.smul g).eq (hs.congr he)))
    · exact Or.inr (Or.inl (hinj ((hx.smul g).eq (ht.congr he))))
    · obtain ⟨u, v, huv⟩ := h.left.exists_eq_of_cr T (h.right.smul T m) hm'.1
      have hu : (u, v) ∈ l := (hl _).2 ((h.isUnicornPoint_iff T P (ne_of_simple hs.isSimplePair)
        (ne_of_simple ht.isSimplePair) hm huv).2 hm')
      obtain ⟨f, hf, hf'⟩ := key huv hu
      obtain rfl : e = f := hinj ((hx.smul g).eq (hf.congr he))
      exact Or.inr (Or.inr ⟨_, hu, hf'⟩)
  · rintro (rfl | rfl | ⟨y, hy, he⟩)
    · obtain ⟨g, hg, -⟩ := hx.exists_smul hs
      exact ⟨g, Or.inl hg.symm⟩
    · obtain ⟨g, hg, -⟩ := hx.exists_smul ht
      exact ⟨g, Or.inr (Or.inl hg.symm)⟩
    · obtain ⟨m, hm'⟩ := hp.apply_eq_iff_mem_orbit.1 ((hl y).1 hy).2.1
      obtain ⟨f, hf, hf'⟩ := key hm'.symm hy
      obtain rfl : e = f := Subtype.ext (he.symm.trans hf')
      obtain ⟨g, hg, -⟩ := hx.exists_smul hf
      exact ⟨g, Or.inr (Or.inr ⟨m, (h.isUnicornPoint_iff T P (ne_of_simple hs.isSimplePair)
        (ne_of_simple ht.isSimplePair) hm hm'.symm).1 ((hl y).1 hy), hg.symm⟩)⟩

/-- **All unicorn paths.** The set that the proofs attach to two arcs is the set of the arcs on the
unicorn paths between them. -/
theorem mem_unicornSet_iff (hS : Surface.IsPuncturedSurface j g₀ k)
    (T : IdealTriangulation G p cusp ι) (P : Placement G C) (c d e : ArcClass j) :
    arcEquiv hS T e ∈ P.unicornSet (arcEquiv hS T c) (arcEquiv hS T d) ↔
      ∃ l ∈ unicornPaths c.1 d.1, e.1 ∈ l := by
  have := T.isFareyAction
  constructor
  · rintro ⟨s, t, x, hs, ht, hx, hp⟩
    obtain ⟨α, β, h⟩ := exists_isTaut hS T hs.isSimplePair ht.isSimplePair
    obtain ⟨q, hq⟩ := h.exists_isUnicornPath hS T c d hs ht
    exact ⟨_, ⟨_, _, mk_range_eq hS T c hs h.left h.injective_left,
      mk_range_eq hS T d ht h.right h.injective_right, q, hq, rfl⟩,
      (h.onPath_iff hS T P c d e hs ht hx hq).1 hp⟩
  · rintro ⟨_, ⟨a, b, hc, hd, q, hq, rfl⟩, he⟩
    obtain ⟨⟨ha, hb, hm⟩, -⟩ := id hq
    have key : ∀ {a : ℝ → S} {c : ArcClass j}, IsEmbedding a → IsotopyClass.mk (range a) = c.1 →
        ∃ (α : ℝ → E) (s : C × C), (fun r => p (α r)) = a ∧ IsLine cusp α s := by
      intro a c ha hc
      obtain ⟨a', ha', e⟩ := exists_isClosedEmbedding hS c hc
      obtain ⟨α, s, h, hα⟩ := exists_isLine T ⟨ha, e ▸ ha'.isClosed_range⟩
      exact ⟨α, s, funext h, hα⟩
    obtain ⟨α, s, rfl, hα⟩ := key ha hc
    obtain ⟨β, t, rfl, hβ⟩ := key hb hd
    have hs := isLift_orbit hS T c hα ha.injective hc
    have ht := isLift_orbit hS T d hβ hb.injective hd
    obtain ⟨x, hx⟩ := exists_isLift (arcEquiv hS T e)
    exact ⟨s, t, x, hs, ht, hx, ((isTaut_of_inMinimalPosition hS T c d hα hβ ha.injective
      hb.injective hc hd hm).onPath_iff hS T P c d e hs ht hx hq).2 he⟩

end Published2.Links.FareySet
