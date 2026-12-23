/-
A homeomorphism that follows the free arcs of a diagram keeps the colours of its resolutions.
-/
import Canon.Lemmas.FloerLinks.TraceMatching.Colourings
import Canon.Lemmas.FloerLinks.TraceMatching.FreeArcs
import Canon.Lemmas.FloerLinks.TraceMatching.Ladders

/-!
# Rigidity of resolutions

A homeomorphism of the plane that carries a resolution and the plain segments onto themselves and
fixes the corners fixes the two vertices of each ladder, as the points where the three ways
between corners branch.  If it keeps the colours at plain points, in particular if it moves each
plain point along its free arc, it keeps every colour.

## Main definitions

* `FloerLinks.TraceMatching.Keeps`: such a homeomorphism.
* `FloerLinks.TraceMatching.Respects`: one that moves the plain points along free arcs.

## Main results

* `FloerLinks.TraceMatching.Keeps.apply_of_isVertex`: the vertices are fixed.
* `FloerLinks.TraceMatching.Keeps.colour_eq`, `FloerLinks.TraceMatching.Respects.colour_eq`:
  the colours are kept.
-/

noncomputable section

open Set GlFoam FoamCat

namespace FloerLinks.TraceMatching

/-- A connected set that meets two closed sets with one common point, and lies in their union,
holds that point or lies in one of them. -/
theorem mem_of_isPreconnected {X : Type*} [TopologicalSpace X] {S A B : Set X} {z a b : X}
    (hS : IsPreconnected S) (hA : IsClosed A) (hB : IsClosed B) (hcover : S ⊆ A ∪ B)
    (hAB : A ∩ B ⊆ {z}) (ha : a ∈ S ∩ A) (hb : b ∈ S ∩ B) : z ∈ S := by
  obtain ⟨y, hy, hyA, hyB⟩ := isPreconnected_closed_iff.1 hS A B hA hB hcover ⟨a, ha⟩ ⟨b, hb⟩
  exact (hAB ⟨hyA, hyB⟩ : y = z) ▸ hy

/-- **The point where three branches meet** is fixed by a homeomorphism that keeps their union
and fixes a point of each. -/
theorem apply_eq_of_branches {X : Type*} [TopologicalSpace X] (g : X ≃ₜ X) (B : Fin 3 → Set X)
    (f : Fin 3 → X) {z : X} (hclosed : ∀ i, IsClosed (B i)) (hpre : ∀ i, IsPreconnected (B i))
    (hf : ∀ i, f i ∈ B i) (hz : ∀ i, z ∈ B i) (hmeet : ∀ i j, i ≠ j → B i ∩ B j ⊆ {z})
    (hgf : ∀ i, g (f i) = f i) (hinv : ∀ x ∈ ⋃ i, B i, g.symm x ∈ ⋃ i, B i) : g z = z := by
  have key : ∀ i j, i ≠ j → g z ∈ B i ∨ g z ∈ B j := by
    intro i j hij
    have hS : IsPreconnected (g.symm '' (B i ∪ B j)) :=
      ((hpre i).union z (hz i) (hz j) (hpre j)).image g.symm g.symm.continuous.continuousOn
    have hsym : ∀ k, g.symm (f k) = f k := fun k => by
      rw [g.symm_apply_eq, hgf]
    have hzS := mem_of_isPreconnected (z := z) hS (hclosed i)
      ((toFinite {k | k ≠ i}).isClosed_biUnion fun k _ => hclosed k)
      (fun x hx => by
        obtain ⟨y, hy, rfl⟩ := hx
        obtain ⟨k, hk⟩ := mem_iUnion.1 (hinv y (hy.elim (fun h => mem_iUnion.2 ⟨i, h⟩)
          fun h => mem_iUnion.2 ⟨j, h⟩))
        rcases eq_or_ne k i with rfl | hne
        exacts [.inl hk, .inr (mem_biUnion (show k ∈ {k | k ≠ i} from hne) hk)])
      (fun x hx => by
        obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 hx.2
        exact hmeet i k (Ne.symm hk) ⟨hx.1, hxk⟩)
      ⟨⟨f i, .inl (hf i), hsym i⟩, hf i⟩
      ⟨⟨f j, .inr (hf j), hsym j⟩, mem_biUnion (show j ∈ {k | k ≠ i} from hij.symm) (hf j)⟩
    obtain ⟨y, hy, hyz⟩ := hzS
    rw [← hyz, Homeomorph.apply_symm_apply]
    exact hy
  rcases key 0 1 (by decide) with h | h
  · rcases key 1 2 (by decide) with h' | h'
    exacts [hmeet 0 1 (by decide) ⟨h, h'⟩, hmeet 0 2 (by decide) ⟨h, h'⟩]
  · rcases key 0 2 (by decide) with h' | h'
    exacts [hmeet 0 1 (by decide) ⟨h', h⟩, hmeet 1 2 (by decide) ⟨h, h'⟩]

variable {D : DrawnDiagram} {r : D.State}

/-- A homeomorphism of the plane that keeps a resolution and the plain segments of the diagram and
fixes the corners. -/
structure Keeps (D : DrawnDiagram) (r : D.State) (g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) : Prop where
  /-- The resolution is kept. -/
  web : g '' webSupport (D.resolution r) = webSupport (D.resolution r)
  /-- The plain segments are kept. -/
  plain : g '' plainSupport D = plainSupport D
  /-- The corners are fixed. -/
  corner : ∀ c, ∀ z ∈ corners D c, g z = z

/-- A homeomorphism that keeps a resolution and moves the plain points along free arcs. -/
structure Respects (D : DrawnDiagram) (r : D.State) (g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) : Prop where
  /-- The resolution is kept. -/
  web : g '' webSupport (D.resolution r) = webSupport (D.resolution r)
  /-- The plain segments are kept. -/
  plain : g '' plainSupport D = plainSupport D
  /-- The corners are fixed. -/
  corner : ∀ c, ∀ z ∈ corners D c, g z = z
  /-- Plain points stay on their free arcs. -/
  free : ∀ x ∈ plainSupport D, JoinedIn (freeSupport D) x (g x)

variable {g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}

/-- Free arcs put aside. -/
theorem Respects.keeps (h : Respects D r g) : Keeps D r g := ⟨h.web, h.plain, h.corner⟩

/-- The inverse keeps what the map keeps. -/
theorem Keeps.symm (h : Keeps D r g) : Keeps D r g.symm where
  web := by rw [Homeomorph.image_symm]; exact (preimage_eq_iff_eq_image g.bijective).2 h.web.symm
  plain := by
    rw [Homeomorph.image_symm]; exact (preimage_eq_iff_eq_image g.bijective).2 h.plain.symm
  corner c z hz := g.symm_apply_eq.2 (h.corner c z hz).symm

/-- Points of a ladder go into ladders. -/
theorem Keeps.exists_ladder (h : Keeps D r g) {c : Fin D.numCrossings} {x : ℝ × ℝ}
    (hx : x ∈ ladder D r c) : ∃ c', g x ∈ ladder D r c' := by
  rcases mem_webSupport_resolution_iff.1
    (h.web.subset ⟨x, mem_webSupport_resolution_iff.2 (.inr ⟨c, hx⟩), rfl⟩) with hp | hp
  · obtain ⟨y, hy, e⟩ := h.plain.symm.subset hp
    obtain rfl := g.injective e
    exact ⟨c, (h.corner c y (mem_corners_of_mem_plainSupport hx hy)).symm ▸ hx⟩
  · exact hp

/-- A point of a ladder that is no corner goes into one ladder only. -/
theorem Keeps.eq_of_mem_ladder (h : Keeps D r g) {c d d' : Fin D.numCrossings} {x : ℝ × ℝ}
    (hx : x ∈ ladder D r c) (hxc : x ∉ corners D c) (hd : g x ∈ ladder D r d)
    (hd' : g x ∈ ladder D r d') : d = d' := by
  by_contra hne
  have hgx := (D.quad_quad d d' hne ⟨ladder_subset_hull hd, ladder_subset_hull hd'⟩).1
  rw [g.injective (h.corner d _ hgx)] at hgx
  rcases eq_or_ne c d with rfl | hcd
  exacts [hxc hgx, hxc (D.quad_quad c d hcd ⟨ladder_subset_hull hx, subset_convexHull ℝ _ hgx⟩).1]

/-- Different pieces of one ladder that are present share only common ends. -/
theorem rail_inter_subset {c : Fin D.numCrossings} {i j : Fin 8} (hij : i ≠ j)
    (hi : D.pieceThickness r (.inr (c, i)) ≠ 0) (hj : D.pieceThickness r (.inr (c, j)) ≠ 0) :
    rail D c i ∩ rail D c j ⊆
      D.node c '' ({ladderSource i, ladderTarget i} ∩ {ladderSource j, ladderTarget j}) := by
  intro z hz
  obtain ⟨h₁, h₂⟩ := D.piece_meet r (by simpa using hij) hi hj hz
  simp only [DrawnDiagram.pieceTail, DrawnDiagram.pieceHead, Sum.elim_inr, mem_insert_iff,
    mem_singleton_iff] at h₁ h₂
  rw [image_inter (D.node_injective c)]
  simp only [image_insert_eq, image_singleton]
  exact ⟨h₁, h₂⟩

/-- In a ladder with a thick middle all pieces but one are present. -/
theorem present_iff (hu : D.IsUncoloured) {c : Fin D.numCrossings} (hc : (r c : ℕ) = 1)
    {i : Fin 8} : D.pieceThickness r (.inr (c, i)) ≠ 0 ↔ i ≠ 3 := by
  rw [pieceThickness_inr hu, hc]
  fin_cases i <;> simp [ladderLabel]

/-- A piece is connected. -/
theorem isPreconnected_rail (c : Fin D.numCrossings) (i : Fin 8) : IsPreconnected (rail D c i) :=
  (convex_segment _ _).isPreconnected

/-- The ends of a piece lie on it. -/
theorem node_mem_rail (c : Fin D.numCrossings) {i k : Fin 8}
    (hk : k = ladderSource i ∨ k = ladderTarget i) : D.node c k ∈ rail D c i := by
  rcases hk with rfl | rfl
  exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]

/-- A ladder with a thick middle is connected. -/
theorem isPreconnected_ladder (hu : D.IsUncoloured) {c : Fin D.numCrossings}
    (hc : (r c : ℕ) = 1) : IsPreconnected (ladder D r c) := by
  have e : ladder D r c = rail D c 0 ∪ rail D c 4 ∪ rail D c 1 ∪ rail D c 2 ∪ rail D c 5 ∪
      rail D c 6 ∪ rail D c 7 := by
    refine Subset.antisymm (iUnion₂_subset fun i hi => ?_) ?_
    · have := (present_iff hu hc).1 hi
      intro z hz
      fin_cases i <;> simp_all
    · simp only [union_subset_iff]
      refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
        exact rail_subset_ladder ((present_iff hu hc).2 (by decide))
  have hp := fun i => isPreconnected_rail (D := D) c i
  have hn := fun {i k} => node_mem_rail (D := D) c (i := i) (k := k)
  rw [e]
  refine ((((((hp 0).union (D.node c 4) (hn (by decide)) (hn (by decide)) (hp 4)).union
    (D.node c 5) ?_ (hn (by decide)) (hp 1)).union (D.node c 4) ?_ (hn (by decide)) (hp 2)).union
    (D.node c 7) ?_ (hn (by decide)) (hp 5)).union (D.node c 6) ?_ (hn (by decide)) (hp 6)).union
    (D.node c 7) ?_ (hn (by decide)) (hp 7)
  all_goals simp only [mem_union]
  · exact .inr (hn (by decide))
  · exact .inl (.inl (hn (by decide)))
  · exact .inr (hn (by decide))
  · exact .inr (hn (by decide))
  · exact .inl (.inl (.inr (hn (by decide))))

/-- A piece goes into one ladder. -/
theorem Keeps.exists_ladder_rail (h : Keeps D r g) {c : Fin D.numCrossings} {i : Fin 8}
    (hi : D.pieceThickness r (.inr (c, i)) ≠ 0) : ∃ d, rail D c i ⊆ g ⁻¹' ladder D r d := by
  have hne : D.node c (ladderSource i) ≠ D.node c (ladderTarget i) :=
    D.pieceTail_ne_pieceHead (.inr (c, i))
  set S := openSegment ℝ (D.node c (ladderSource i)) (D.node c (ladderTarget i))
  have hS : ∀ x ∈ S, x ∈ ladder D r c ∧ x ∉ corners D c := by
    refine fun x hx => ⟨rail_subset_ladder hi (openSegment_subset_segment ℝ _ _ hx), fun hxc => ?_⟩
    obtain ⟨k, hk, rfl⟩ := D.exists_corner c hxc
    rcases ladder_corner (D.strands_cross c).1 (D.strands_cross c).2 hk
      (openSegment_subset_segment ℝ _ _ hx) with e | e
    · exact hne (left_mem_openSegment_iff.1 (D.node_injective c e ▸ hx))
    · exact hne (right_mem_openSegment_iff.1 (D.node_injective c e ▸ hx))
  have hm : midpoint ℝ _ _ ∈ S := midpoint_mem_openSegment _ _
  obtain ⟨d, hd⟩ := h.exists_ladder (hS _ hm).1
  have hcl : ∀ a, IsClosed (g ⁻¹' ladder D r a) := fun a => isClosed_ladder.preimage g.continuous
  refine ⟨d, segment_subset_closure_openSegment.trans ((hcl d).closure_subset_iff.2 ?_)⟩
  have hdisj : ∀ x ∈ S, g x ∈ ladder D r d → x ∉ ⋃ a ∈ {a | a ≠ d}, g ⁻¹' ladder D r a :=
    fun x hx hxd hx' => by
      obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 hx'
      exact ha (h.eq_of_mem_ladder (hS x hx).1 (hS x hx).2 hxa hxd)
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 (convex_openSegment _ _).isPreconnected
    _ _ (hcl d) ((toFinite _).isClosed_biUnion fun a _ => hcl a) (fun x hx => ?_)
    (eq_empty_of_forall_notMem fun x hx => hdisj x hx.1 hx.2.1 hx.2.2)).resolve_right
    fun hsub => hdisj _ hm hd (hsub hm)
  obtain ⟨a, ha⟩ := h.exists_ladder (hS x hx).1
  rcases eq_or_ne a d with rfl | had
  exacts [.inl ha, .inr (mem_biUnion (show a ∈ {a | a ≠ d} from had) ha)]

/-- **A ladder with a thick middle is kept.** -/
theorem Keeps.mem_ladder (h : Keeps D r g) (hu : D.IsUncoloured) {c : Fin D.numCrossings}
    (hc : (r c : ℕ) = 1) {x : ℝ × ℝ} (hx : x ∈ ladder D r c) : g x ∈ ladder D r c := by
  have hp : ∀ i : Fin 8, i ≠ 3 → D.pieceThickness r (.inr (c, i)) ≠ 0 := fun i =>
    (present_iff hu hc).2
  have : ∀ i : Fin 8, ∃ d, i ≠ 3 → rail D c i ⊆ g ⁻¹' ladder D r d := fun i => by
    by_cases hi : i = 3
    exacts [⟨c, fun h => (h hi).elim⟩, (h.exists_ladder_rail (hp i hi)).imp fun _ h _ => h]
  choose f hf using this
  -- pieces that meet inside go into one ladder
  have step : ∀ i j k : Fin 8, (i ≠ 3 ∧ j ≠ 3 ∧ 4 ≤ k) ∧ (k = ladderSource i ∨ k = ladderTarget i) ∧
      (k = ladderSource j ∨ k = ladderTarget j) → f i = f j := by
    rintro i j k ⟨⟨hi, hj, hk⟩, hki, hkj⟩
    refine h.eq_of_mem_ladder (rail_subset_ladder (hp i hi) (node_mem_rail c hki)) (fun hkc => ?_)
      (hf i hi (node_mem_rail c hki)) (hf j hj (node_mem_rail c hkj))
    obtain ⟨e, -, he⟩ := exists_end_of_mem_corners hkc
    exact he.elim (D.inner_ne_end c hk e).1 (D.inner_ne_end c hk e).2
  have h₄ : f 4 = f 0 := step 4 0 4 (by decide)
  have h₁ : f 1 = f 0 := (step 1 4 5 (by decide)).trans h₄
  have h₂ : f 2 = f 0 := step 2 0 4 (by decide)
  have h₅ : f 5 = f 0 := (step 5 2 7 (by decide)).trans h₂
  have h₆ : f 6 = f 0 := (step 6 5 6 (by decide)).trans h₅
  have h₇ : f 7 = f 0 := (step 7 2 7 (by decide)).trans h₂
  have hall : ∀ i : Fin 8, i ≠ 3 → f i = f 0 := fun i hi => by
    fin_cases i
    exacts [rfl, h₁, h₂, (hi rfl).elim, h₄, h₅, h₆, h₇]
  -- that ladder holds two corners
  have hcorner : ∀ i k : Fin 8, i ≠ 3 ∧ k < 4 ∧ (k = ladderSource i ∨ k = ladderTarget i) →
      D.node c k ∈ convexHull ℝ (corners D (f 0)) := fun i k ⟨hi, hk, hki⟩ => by
    have := hf i hi (node_mem_rail c hki)
    rw [mem_preimage, h.corner c _ (node_mem_corners c hk), hall i hi] at this
    exact ladder_subset_hull this
  have h₀ : f 0 = c := by
    by_contra hne
    have hsub : segment ℝ (D.node c 0) (D.node c 1) ⊆ corners D c := fun z hz =>
      (D.quad_quad c (f 0) (Ne.symm hne) ⟨(convex_convexHull ℝ _).segment_subset
        (D.node_mem_hull c 0) (D.node_mem_hull c 1) hz, (convex_convexHull ℝ _).segment_subset
        (hcorner 0 0 (by decide)) (hcorner 1 1 (by decide)) hz⟩).1
    refine Set.Infinite.mono hsub ?_ (by simp [corners])
    rw [segment_eq_image_lineMap]
    exact (Icc_infinite (zero_lt_one (α := ℝ))).image
      (AffineMap.lineMap_injective ℝ ((D.node_injective c).ne (by decide))).injOn
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
  have hi3 := (present_iff hu hc).1 hi
  exact (hall i hi3).trans h₀ ▸ hf i hi3 hxi

/-- **The ends of a thick middle are fixed.** -/
theorem Keeps.apply_node (h : Keeps D r g) (hu : D.IsUncoloured) {c : Fin D.numCrossings}
    (hc : (r c : ℕ) = 1) :
    g (D.node c 4) = D.node c 4 ∧ g (D.node c 7) = D.node c 7 := by
  classical
  -- three branches at a point, given by their piece numbers and a corner on each
  have key : ∀ (z : Fin 8) (S : Fin 3 → Finset (Fin 8)) (k : Fin 3 → Fin 8),
      (∀ i, i ≠ (3 : Fin 8) → ∃ a, i ∈ S a) → (∀ a, ∀ i ∈ S a, i ≠ (3 : Fin 8)) →
      (∀ a, k a < 4) → (∀ a, ∃ i ∈ S a, k a = ladderSource i ∨ k a = ladderTarget i) →
      (∀ a, ∃ i ∈ S a, z = ladderSource i ∨ z = ladderTarget i) →
      (∀ a b, a ≠ b → ∀ i ∈ S a, ∀ j ∈ S b, i ≠ j ∧ ∀ l, (l = ladderSource i ∨ l = ladderTarget i) →
        (l = ladderSource j ∨ l = ladderTarget j) → l = z) →
      (∀ a, IsPreconnected (⋃ i ∈ S a, rail D c i)) → g (D.node c z) = D.node c z := by
    intro z S k hcov h3 hk hkS hzS hmeet hpre
    have hfk : ∀ a, D.node c (k a) ∈ ⋃ i ∈ S a, rail D c i := fun a => by
      obtain ⟨i, hi, hki⟩ := hkS a
      exact mem_biUnion hi (node_mem_rail c hki)
    have hsub : ∀ a, (⋃ i ∈ S a, rail D c i) ⊆ ladder D r c := fun a =>
      iUnion₂_subset fun i hi => rail_subset_ladder ((present_iff hu hc).2 (h3 a i hi))
    refine apply_eq_of_branches g (fun a => ⋃ i ∈ S a, rail D c i) (fun a => D.node c (k a))
      (fun a => (S a).finite_toSet.isClosed_biUnion fun i _ => ?_) hpre hfk (fun a => ?_) ?_
      (fun a => h.corner c _ (node_mem_corners c (hk a))) fun x hx => ?_
    · rw [rail, segment_eq_image_lineMap]
      exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed
    · obtain ⟨i, hi, hzi⟩ := hzS a
      exact mem_biUnion hi (node_mem_rail c hzi)
    · intro a b hab y hy
      obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 hy.1
      obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hy.2
      obtain ⟨hne, hl⟩ := hmeet a b hab i hi j hj
      obtain ⟨l, ⟨hli, hlj⟩, rfl⟩ := rail_inter_subset hne ((present_iff hu hc).2 (h3 a i hi))
        ((present_iff hu hc).2 (h3 b j hj)) ⟨hyi, hyj⟩
      exact congrArg _ (hl l hli hlj)
    · obtain ⟨a, ha⟩ := mem_iUnion.1 hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (h.symm.mem_ladder hu hc (hsub a ha))
      obtain ⟨b, hb⟩ := hcov i ((present_iff hu hc).1 hi)
      exact mem_iUnion.2 ⟨b, mem_biUnion hb hxi⟩
  have hp := fun i => isPreconnected_rail (D := D) c i
  have hn := fun {i k} => node_mem_rail (D := D) c (i := i) (k := k)
  constructor
  · refine key 4 ![{0}, {1, 4}, {6, 5, 2, 7}] ![0, 1, 3] (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) fun a => ?_
    fin_cases a <;> simp
    · exact hp 0
    · exact (hp 1).union (D.node c 5) (hn (by decide)) (hn (by decide)) (hp 4)
    · exact (hp 6).union (D.node c 6) (hn (by decide)) (.inl (hn (by decide)))
        ((hp 5).union (D.node c 7) (hn (by decide)) (.inl (hn (by decide)))
          ((hp 2).union (D.node c 7) (hn (by decide)) (hn (by decide)) (hp 7)))
  · refine key 7 ![{7}, {5, 6}, {1, 4, 0, 2}] ![3, 2, 0] (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) fun a => ?_
    fin_cases a <;> simp
    · exact hp 7
    · exact (hp 5).union (D.node c 6) (hn (by decide)) (hn (by decide)) (hp 6)
    · exact (hp 1).union (D.node c 5) (hn (by decide)) (.inl (hn (by decide)))
        ((hp 4).union (D.node c 4) (hn (by decide)) (.inl (hn (by decide)))
          ((hp 0).union (D.node c 4) (hn (by decide)) (hn (by decide)) (hp 2)))

/-- **The vertices are fixed.** -/
theorem Keeps.apply_of_isVertex (h : Keeps D r g) (hu : D.IsUncoloured) {p : ℝ × ℝ}
    (hp : (D.resolution r).IsVertex p) : g p = p := by
  obtain ⟨c, hc, rfl | rfl⟩ := exists_node_of_isVertex hu hp
  exacts [(h.apply_node hu hc).1, (h.apply_node hu hc).2]

/-- The points of a resolution that are no vertices. -/
def openSupport (D : DrawnDiagram) (r : D.State) : Set (ℝ × ℝ) :=
  {p | p ∈ webSupport (D.resolution r) ∧ ¬ (D.resolution r).IsVertex p}

variable {N : ℕ} {γ : Fin (D.resolution r).numEdges → Finset (Fin N)}

/-- A colouring is constant between vertices. -/
theorem colour_eq_of_joinedIn (hγ : (D.resolution r).IsColouring γ) {x y : ℝ × ℝ}
    {e f : Fin (D.resolution r).numEdges}
    (hx : x ∈ segment ℝ ((D.resolution r).tail e) ((D.resolution r).head e))
    (hy : y ∈ segment ℝ ((D.resolution r).tail f) ((D.resolution r).head f))
    (hxy : JoinedIn (openSupport D r) x y) : γ e = γ f := by
  classical
  have hcl : ∀ s : Set (Fin (D.resolution r).numEdges),
      IsClosed (⋃ a ∈ s, segment ℝ ((D.resolution r).tail a) ((D.resolution r).head a)) :=
    fun s => (toFinite s).isClosed_biUnion fun a _ => by
      rw [segment_eq_image_lineMap]
      exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed
  obtain ⟨p, hp⟩ := hxy
  by_contra hne
  obtain ⟨z, ⟨s, rfl⟩, hzA, hzB⟩ := isPreconnected_closed_iff.1
    (isPreconnected_range p.continuous) _ _ (hcl {a | γ a = γ e}) (hcl {a | γ a ≠ γ e})
    (fun z hz => by
      obtain ⟨s, rfl⟩ := hz
      obtain ⟨a, ha⟩ := mem_iUnion.1 (hp s).1
      by_cases hc : γ a = γ e
      exacts [.inl (mem_biUnion (show a ∈ {a | _} from hc) ha),
        .inr (mem_biUnion (show a ∈ {a | _} from hc) ha)])
    ⟨x, ⟨0, p.source⟩, mem_biUnion (show e ∈ {a | γ a = γ e} from rfl) hx⟩
    ⟨y, ⟨1, p.target⟩, mem_biUnion (show f ∈ {a | γ a ≠ γ e} from Ne.symm hne) hy⟩
  obtain ⟨a, ha, hza⟩ := mem_iUnion₂.1 hzA
  obtain ⟨b, hb, hzb⟩ := mem_iUnion₂.1 hzB
  exact hb ((colour_eq_of_not_isVertex hγ (hp s).2 hza hzb).symm.trans ha)

/-- Along a piece one reaches an end that is no vertex without meeting a vertex. -/
theorem joinedIn_rail {c : Fin D.numCrossings} {i k : Fin 8}
    (hi : D.pieceThickness r (.inr (c, i)) ≠ 0) (hk : k = ladderSource i ∨ k = ladderTarget i)
    (hkv : ¬ (D.resolution r).IsVertex (D.node c k)) {p : ℝ × ℝ} (hp : p ∈ rail D c i)
    (hv : ¬ (D.resolution r).IsVertex p) : JoinedIn (openSupport D r) p (D.node c k) := by
  classical
  obtain ⟨e, he₁, he₂⟩ := exists_segment_rail hi
  obtain ⟨o, hko, hseg⟩ : ∃ o, (k = ladderSource i ∧ o = ladderTarget i ∨
      k = ladderTarget i ∧ o = ladderSource i) ∧
      rail D c i = segment ℝ (D.node c o) (D.node c k) := by
    rcases hk with rfl | rfl
    · exact ⟨_, .inl ⟨rfl, rfl⟩, segment_symm ℝ _ _⟩
    · exact ⟨_, .inr ⟨rfl, rfl⟩, rfl⟩
  rw [hseg, segment_eq_image_lineMap] at hp
  obtain ⟨a, ha, rfl⟩ := hp
  refine JoinedIn.ofLine (f := fun s => AffineMap.lineMap (D.node c o) (D.node c k)
      (a + s * (1 - a))) (by fun_prop) (by simp only [zero_mul, add_zero])
    (by simp only [one_mul, add_sub_cancel, AffineMap.lineMap_apply_one]) ?_
  rintro _ ⟨s, hs, rfl⟩
  show AffineMap.lineMap (D.node c o) (D.node c k) (a + s * (1 - a)) ∈ openSupport D r
  have hb : a + s * (1 - a) ∈ Icc a 1 := ⟨by nlinarith [hs.1, ha.2], by nlinarith [hs.2, ha.2]⟩
  have hmem : AffineMap.lineMap (D.node c o) (D.node c k) (a + s * (1 - a)) ∈
      segment ℝ ((D.resolution r).tail e) ((D.resolution r).head e) := by
    rw [he₁, he₂, ← rail, hseg, segment_eq_image_lineMap]
    exact ⟨_, ⟨ha.1.trans hb.1, hb.2⟩, rfl⟩
  refine ⟨mem_iUnion.2 ⟨e, hmem⟩, fun hvert => ?_⟩
  obtain ⟨e', he'⟩ := Finset.card_pos.1 (Nat.lt_of_lt_of_eq (Nat.succ_pos 2) (hvert : _ = 3).symm)
  have hend := eq_tail_or_eq_head hmem ((Finset.mem_filter.1 he').2.imp Eq.symm Eq.symm)
  rw [he₁, he₂] at hend
  have hend' : AffineMap.lineMap (D.node c o) (D.node c k) (a + s * (1 - a)) = D.node c o ∨
      AffineMap.lineMap (D.node c o) (D.node c k) (a + s * (1 - a)) = D.node c k := by
    rcases hko with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [(hend.imp Eq.symm Eq.symm).symm, hend.imp Eq.symm Eq.symm]
  rcases hend' with h | h
  · rcases eq_or_ne (D.node c o) (D.node c k) with e' | e'
    · exact hkv (by rwa [h, e'] at hvert)
    have h0 : a + s * (1 - a) = 0 :=
      AffineMap.lineMap_injective ℝ e' (h.trans (AffineMap.lineMap_apply_zero _ _).symm)
    have : a = 0 := le_antisymm (h0 ▸ hb.1) ha.1
    exact hv (by rwa [this, AffineMap.lineMap_apply_zero, ← h])
  · exact hkv (by rwa [h] at hvert)

/-- Away from the middles one reaches a plain point or a corner without meeting a vertex. -/
theorem exists_joinedIn (hu : D.IsUncoloured) {p : ℝ × ℝ} (hp : p ∈ openSupport D r) :
    (∃ m ∈ plainSupport D ∪ ⋃ c, corners D c, JoinedIn (openSupport D r) p m) ∨
      ∃ c, (r c : ℕ) = 1 ∧ p ∈ rail D c 2 := by
  rcases mem_webSupport_resolution_iff.1 hp.1 with h | ⟨c, h⟩
  · exact .inl ⟨p, .inl h, JoinedIn.refl hp⟩
  obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.1 h
  by_cases hmid : i = 2 ∧ (r c : ℕ) = 1
  · exact .inr ⟨c, hmid.2, hmid.1 ▸ hpi⟩
  left
  have hnv : ∀ k : Fin 8, (k ≠ 4 ∧ k ≠ 7 ∨ (r c : ℕ) ≠ 1) →
      ¬ (D.resolution r).IsVertex (D.node c k) := by
    intro k hk hv
    obtain ⟨c', hc', e | e⟩ := exists_node_of_isVertex hu hv
    all_goals
      obtain ⟨rfl, rfl⟩ := D.inner_inj (show (4 : Fin 8) ≤ _ by decide) e.symm
      exact hk.elim (fun h => by simp at h) fun h => h hc'
  -- a corner directly, or after a second piece
  have one : ∀ k : Fin 8, k < 4 → (k = ladderSource i ∨ k = ladderTarget i) →
      ∃ m ∈ plainSupport D ∪ ⋃ c, corners D c, JoinedIn (openSupport D r) p m := fun k hk hki =>
    ⟨_, .inr (mem_iUnion.2 ⟨c, node_mem_corners c hk⟩), joinedIn_rail hi hki
      (hnv k (.inl ⟨(hk.trans_le (by decide)).ne, (hk.trans_le (by decide)).ne⟩)) hpi hp.2⟩
  have two : ∀ k j k' : Fin 8, k' < 4 → (k = ladderSource i ∨ k = ladderTarget i) →
      (k = ladderSource j ∨ k = ladderTarget j) → (k' = ladderSource j ∨ k' = ladderTarget j) →
      D.pieceThickness r (.inr (c, j)) ≠ 0 → (k ≠ 4 ∧ k ≠ 7 ∨ (r c : ℕ) ≠ 1) →
      ∃ m ∈ plainSupport D ∪ ⋃ c, corners D c, JoinedIn (openSupport D r) p m :=
    fun k j k' hk' hki hkj hk'j hj hk =>
      ⟨_, .inr (mem_iUnion.2 ⟨c, node_mem_corners c hk'⟩),
        (joinedIn_rail hi hki (hnv k hk) hpi hp.2).trans (joinedIn_rail hj hk'j
          (hnv k' (.inl ⟨(hk'.trans_le (by decide)).ne, (hk'.trans_le (by decide)).ne⟩))
          (node_mem_rail c hkj) (hnv k hk))⟩
  have pres : ∀ j : Fin 8, j = 0 ∨ j = 1 ∨ j = 6 ∨ j = 7 →
      D.pieceThickness r (.inr (c, j)) ≠ 0 := by
    rintro j (rfl | rfl | rfl | rfl) <;> rw [pieceThickness_inr hu] <;>
      rcases state_eq_zero_or_one (r := r) (c := c) hu with h | h <;> simp [h, ladderLabel]
  change D.pieceThickness r (.inr (c, i)) ≠ 0 at hi
  fin_cases i
  · exact one 0 (by decide) (by decide)
  · exact one 1 (by decide) (by decide)
  · exact two 4 0 0 (by decide) (by decide) (by decide) (by decide) (pres 0 (by decide))
      (.inr fun h => hmid ⟨rfl, h⟩)
  · exact two 5 1 1 (by decide) (by decide) (by decide) (by decide) (pres 1 (by decide))
      (.inl (by decide))
  · exact two 5 1 1 (by decide) (by decide) (by decide) (by decide) (pres 1 (by decide))
      (.inl (by decide))
  · exact two 6 6 2 (by decide) (by decide) (by decide) (by decide) (pres 6 (by decide))
      (.inl (by decide))
  · exact one 2 (by decide) (by decide)
  · exact one 3 (by decide) (by decide)

/-- If crossings are drawn apart one reaches a plain point. -/
theorem exists_joinedIn_plain (hD : CrossingsApart D) (hu : D.IsUncoloured) {p : ℝ × ℝ}
    (hp : p ∈ openSupport D r) :
    (∃ m ∈ plainSupport D, JoinedIn (openSupport D r) p m) ∨
      ∃ c, (r c : ℕ) = 1 ∧ p ∈ rail D c 2 := by
  refine (exists_joinedIn hu hp).imp_left fun ⟨m, hm, hj⟩ => ⟨m, hm.elim id fun h => ?_, hj⟩
  obtain ⟨c, hc⟩ := mem_iUnion.1 h
  obtain ⟨k, hk, rfl⟩ := D.exists_corner c hc
  exact node_mem_plainSupport hD hk

/-- Images of points of a resolution off its vertices. -/
theorem Keeps.mem_openSupport (h : Keeps D r g) (hu : D.IsUncoloured) {x : ℝ × ℝ}
    (hx : x ∈ openSupport D r) : g x ∈ openSupport D r :=
  ⟨h.web.subset ⟨x, hx.1, rfl⟩, fun hv => hx.2 (by
    rwa [g.injective (h.apply_of_isVertex hu hv)] at hv)⟩

/-- Images of points joined off the vertices. -/
theorem Keeps.joinedIn (h : Keeps D r g) (hu : D.IsUncoloured) {x y : ℝ × ℝ}
    (hxy : JoinedIn (openSupport D r) x y) : JoinedIn (openSupport D r) (g x) (g y) :=
  (hxy.map g.continuous).mono (image_subset_iff.2 fun _ => h.mem_openSupport hu)

/-- **The colours are kept** if they are at plain points. -/
theorem Keeps.colour_eq (h : Keeps D r g) (hu : D.IsUncoloured)
    (hγ : (D.resolution r).IsColouring γ)
    (hplain : ∀ m ∈ plainSupport D, ∀ a b : Fin (D.resolution r).numEdges,
      m ∈ segment ℝ ((D.resolution r).tail a) ((D.resolution r).head a) →
      g m ∈ segment ℝ ((D.resolution r).tail b) ((D.resolution r).head b) → γ a = γ b)
    {p : ℝ × ℝ} (hp : ¬ (D.resolution r).IsVertex p) {e f : Fin (D.resolution r).numEdges}
    (he : p ∈ segment ℝ ((D.resolution r).tail e) ((D.resolution r).head e))
    (hf : g p ∈ segment ℝ ((D.resolution r).tail f) ((D.resolution r).head f)) : γ e = γ f := by
  -- a point joined to a plain point or to a corner
  have main : ∀ m ∈ plainSupport D ∪ ⋃ c, corners D c, JoinedIn (openSupport D r) p m →
      γ e = γ f := by
    intro m hm hj
    obtain ⟨a, ha⟩ := mem_iUnion.1 hj.target_mem.1
    obtain ⟨b, hb⟩ := mem_iUnion.1 (h.mem_openSupport hu hj.target_mem).1
    rw [colour_eq_of_joinedIn hγ he ha hj, colour_eq_of_joinedIn hγ hf hb (h.joinedIn hu hj)]
    rcases hm with hm | hm
    · exact hplain m hm a b ha hb
    · obtain ⟨c, hc⟩ := mem_iUnion.1 hm
      rw [h.corner c m hc] at hb
      exact colour_eq_of_not_isVertex hγ hj.target_mem.2 ha hb
  have hpo : p ∈ openSupport D r := ⟨mem_iUnion.2 ⟨e, he⟩, hp⟩
  have hgo := h.mem_openSupport hu hpo
  rcases exists_joinedIn hu hpo with ⟨m, hm, hj⟩ | ⟨c, hc, hpc⟩
  · exact main m hm hj
  rcases exists_joinedIn hu hgo with ⟨m, hm, hj⟩ | ⟨c', hc', hpc'⟩
  · have := h.symm.joinedIn hu hj
    rw [g.symm_apply_apply] at this
    refine main _ (hm.imp (fun hm => ?_) fun hm => ?_) this
    · exact h.symm.plain.subset ⟨m, hm, rfl⟩
    · obtain ⟨c, hc⟩ := mem_iUnion.1 hm
      rwa [h.symm.corner c m hc]
  have hi : ∀ {d}, (r d : ℕ) = 1 → D.pieceThickness r (.inr (d, 2)) ≠ 0 := fun hd =>
    (present_iff hu hd).2 (by decide)
  have hpl := rail_subset_ladder (hi hc) hpc
  by_cases hcor : p ∈ corners D c
  · exact main p (.inr (mem_iUnion.2 ⟨c, hcor⟩)) (JoinedIn.refl hpo)
  obtain rfl := h.eq_of_mem_ladder hpl hcor (h.mem_ladder hu hc hpl)
    (rail_subset_ladder (hi hc') hpc')
  obtain ⟨i, h₁, h₂⟩ := exists_segment_rail (hi hc)
  rw [colour_eq_of_not_isVertex hγ hp he (e' := i) (by rw [h₁, h₂]; exact hpc),
    colour_eq_of_not_isVertex hγ hgo.2 hf (e' := i) (by rw [h₁, h₂]; exact hpc')]

/-- A colour is kept on plain segments. -/
theorem Respects.colour_eq_plain (h : Respects D r g) (hD : CrossingsApart D)
    (hu : D.IsUncoloured) (hγ : (D.resolution r).IsColouring γ) {m : ℝ × ℝ}
    (hm : m ∈ plainSupport D) {a b : Fin (D.resolution r).numEdges}
    (ha : m ∈ segment ℝ ((D.resolution r).tail a) ((D.resolution r).head a))
    (hb : g m ∈ segment ℝ ((D.resolution r).tail b) ((D.resolution r).head b)) : γ a = γ b := by
  classical
  let col : Fin D.numEdges → Finset (Fin N) := fun e =>
    if he : D.IsPlain e then γ (exists_segment_plain (r := r) he).choose else ∅
  have hval : ∀ e (_ : D.IsPlain e) z, z ∈ segment ℝ (D.tail e) (D.head e) →
      ∀ a, z ∈ segment ℝ ((D.resolution r).tail a) ((D.resolution r).head a) → col e = γ a := by
    intro e he z hz a ha
    simp only [col, dif_pos he]
    obtain ⟨h₁, h₂⟩ := (exists_segment_plain (r := r) he).choose_spec
    exact colour_eq_of_not_isVertex hγ (not_isVertex_of_mem_plainSupport hu
      (mem_iUnion₂.2 ⟨e, he, hz⟩)) (by rwa [h₁, h₂]) ha
  have hgm : g m ∈ plainSupport D := h.plain.subset ⟨m, hm, rfl⟩
  obtain ⟨e, he, hme⟩ := mem_iUnion₂.1 hm
  obtain ⟨e', he', hme'⟩ := mem_iUnion₂.1 hgm
  rw [← hval e he m hme a ha, ← hval e' he' _ hme' b hb]
  refine apply_eq_of_joinedIn hD col (fun x y hx hy hxy => ?_) he he' hme hme' (h.free m hm)
  obtain ⟨i, h₁, h₂⟩ := exists_segment_plain (r := r) hy
  have hz : D.head x ∈ segment ℝ ((D.resolution r).tail i) ((D.resolution r).head i) := by
    rw [h₁, h₂, ← hxy]
    exact left_mem_segment ℝ _ _
  rw [hval x hx _ (right_mem_segment ℝ _ _) i hz,
    hval y hy _ (hxy ▸ left_mem_segment ℝ _ _) i hz]

/-- **The colours are kept** when plain points move along free arcs. -/
theorem Respects.colour_eq (h : Respects D r g) (hD : CrossingsApart D) (hu : D.IsUncoloured)
    (hγ : (D.resolution r).IsColouring γ) {p : ℝ × ℝ} (hp : ¬ (D.resolution r).IsVertex p)
    {e f : Fin (D.resolution r).numEdges}
    (he : p ∈ segment ℝ ((D.resolution r).tail e) ((D.resolution r).head e))
    (hf : g p ∈ segment ℝ ((D.resolution r).tail f) ((D.resolution r).head f)) : γ e = γ f :=
  h.keeps.colour_eq hu hγ (fun _ hm _ _ => h.colour_eq_plain hD hu hγ hm) hp he hf

end FloerLinks.TraceMatching
