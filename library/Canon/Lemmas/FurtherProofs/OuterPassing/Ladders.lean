/-
The ladders of two diagrams under a homeomorphism that carries the crossings over.
-/
import Canon.Lemmas.FloerLinks.TraceMatching.Composites
import Canon.Lemmas.FloerLinks.TraceMatching.Rigidity
import Canon.Lemmas.FoamCategories.Lasagna.InsideResolutions

/-!
# Carried ladders

A trace map takes the corners of a crossing to those of its image, so it takes the two vertices
of a thick ladder to those of the image ladder: each is where the three ways between the corners
branch.  In a coloured ladder every piece has the colour of a corner, except a thick middle,
which has that of the two pieces that enter it together.

## Main results

* `FloerLinks.OuterPassing.apply_node`: vertices go to vertices.
* `FloerLinks.OuterPassing.colour_eq_ladder`: ladders with equal colours at the corners.
-/

noncomputable section

open Set GlFoam FoamCat FloerLinks.TraceMatching

namespace FloerLinks.OuterPassing

set_option maxSynthPendingDepth 3

/-- A point at which three branches meet goes to the point at which their images meet. -/
theorem apply_eq_of_carried_branches {X : Type*} [TopologicalSpace X] (g : X ≃ₜ X)
    (B B' : Fin 3 → Set X) (f f' : Fin 3 → X) {z z' : X} (hclosed : ∀ i, IsClosed (B i))
    (hpre : ∀ i, IsPreconnected (B' i)) (hf : ∀ i, f i ∈ B i) (hf' : ∀ i, f' i ∈ B' i)
    (hz' : ∀ i, z' ∈ B' i) (hmeet : ∀ i j, i ≠ j → B i ∩ B j ⊆ {z})
    (hmeet' : ∀ i j, i ≠ j → B' i ∩ B' j ⊆ {z'}) (hgf : ∀ i, g (f i) = f' i)
    (hinv : ∀ x ∈ ⋃ i, B' i, g.symm x ∈ ⋃ i, B i) : g z = z' := by
  have key : ∀ i j, i ≠ j → g z ∈ B' i ∨ g z ∈ B' j := by
    intro i j hij
    have hS : IsPreconnected (g.symm '' (B' i ∪ B' j)) :=
      ((hpre i).union z' (hz' i) (hz' j) (hpre j)).image g.symm g.symm.continuous.continuousOn
    have hsym : ∀ k, g.symm (f' k) = f k := fun k => by rw [g.symm_apply_eq, hgf]
    obtain ⟨y, hy, hyz⟩ := mem_of_isPreconnected (z := z) hS (hclosed i)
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
      ⟨⟨f' i, .inl (hf' i), hsym i⟩, hf i⟩
      ⟨⟨f' j, .inr (hf' j), hsym j⟩, mem_biUnion (show j ∈ {k | k ≠ i} from hij.symm) (hf j)⟩
    rw [← hyz, Homeomorph.apply_symm_apply]
    exact hy
  rcases key 0 1 (by decide) with h | h
  · rcases key 1 2 (by decide) with h' | h'
    exacts [hmeet' 0 1 (by decide) ⟨h, h'⟩, hmeet' 0 2 (by decide) ⟨h, h'⟩]
  · rcases key 0 2 (by decide) with h' | h'
    exacts [hmeet' 0 1 (by decide) ⟨h', h⟩, hmeet' 1 2 (by decide) ⟨h, h'⟩]

variable {N : ℕ} {D E : DrawnDiagram}

/-- An end of a segment of a crossing is one of the four corner points of its ladder. -/
theorem exists_node_of_mem_corners {c : Fin D.numCrossings} {z : ℝ × ℝ}
    (hz : z ∈ TraceMatching.corners D c) : ∃ k : Fin 8, k < 4 ∧ D.node c k = z := by
  rw [TraceMatching.corners, ← D.corner_set c] at hz
  rcases hz with rfl | rfl | rfl | rfl
  exacts [⟨0, by decide, rfl⟩, ⟨1, by decide, rfl⟩, ⟨2, by decide, rfl⟩, ⟨3, by decide, rfl⟩]

section Carried

variable {ω : PlaneIsotopy} {σ : Fin D.numCrossings ≃ Fin E.numCrossings}
  {F : GradedChainMap N D E 0} (hF : IsTraceMap ω σ F)

include hF

/-- A trace map takes each corner of a ladder to the corner with the same number. -/
theorem apply_corner (c : Fin D.numCrossings) {k : Fin 8} (hk : k < 4) :
    ω.toFun 1 (D.node c k) = E.node (σ c) k := by
  classical
  obtain ⟨o₁, o₂, u₁, u₂⟩ := hF.corner c
  by_cases h : D.IsPositive c
  · have h' := (hF.positive c).2 h
    revert hk
    fin_cases k <;> intro hk <;>
      first
        | exact absurd hk (by decide)
        | simp [DrawnDiagram.node, ladderNode, DrawnDiagram.leftStrand, DrawnDiagram.rightStrand,
            h, h', o₁, o₂, u₁, u₂]
  · have h' := mt (hF.positive c).1 h
    revert hk
    fin_cases k <;> intro hk <;>
      first
        | exact absurd hk (by decide)
        | simp [DrawnDiagram.node, ladderNode, DrawnDiagram.leftStrand, DrawnDiagram.rightStrand,
            h, h', o₁, o₂, u₁, u₂]

variable {r : D.State} {s : E.State} {W : FoamBetween (D.resolution r) (E.resolution s)}
  (hW : IsTraceFoam ω W)

include hW

/-- Going back, points of the image of a thick ladder lie on the ladder. -/
theorem symm_mem_ladder (hD : CrossingsApart D) {c : Fin D.numCrossings}
    (hs : (s (σ c) : ℕ) = 1) {x : ℝ × ℝ} (hx : x ∈ ladder E s (σ c)) :
    (ω.toFun 1).symm x ∈ ladder D r c := by
  have hu := hF.uncoloured
  have hu' := hF.uncoloured'
  set g := (ω.toFun 1).symm with hg
  have hback : ∀ k : Fin 8, k < 4 → g (E.node (σ c) k) = D.node c k := fun k hk => by
    rw [hg, Homeomorph.symm_apply_eq, apply_corner hF c hk]
  have hcorner : ∀ k : Fin 8, k < 4 → D.node c k ∈ ladder D r c := by
    intro k hk
    have : ∀ i : Fin 8, i = 0 ∨ i = 1 ∨ i = 6 ∨ i = 7 →
        D.pieceThickness r (.inr (c, i)) ≠ 0 := by
      rintro i (rfl | rfl | rfl | rfl) <;> rw [TraceMatching.pieceThickness_inr hu] <;>
        rcases state_eq_zero_or_one (r := r) (c := c) hu with h | h <;> simp [h, ladderLabel]
    revert hk
    fin_cases k <;> intro hk <;>
      first
        | exact absurd hk (by decide)
        | exact rail_subset_ladder (this 0 (by decide)) (node_mem_rail c (by decide))
        | exact rail_subset_ladder (this 1 (by decide)) (node_mem_rail c (by decide))
        | exact rail_subset_ladder (this 6 (by decide)) (node_mem_rail c (by decide))
        | exact rail_subset_ladder (this 7 (by decide)) (node_mem_rail c (by decide))
  have hexists : ∀ {y}, y ∈ ladder E s (σ c) → ∃ d, g y ∈ ladder D r d := by
    intro y hy
    obtain ⟨w, hw, hwy⟩ := (image_webSupport hW).symm.subset
      (mem_webSupport_resolution_iff.2 (.inr ⟨σ c, hy⟩))
    rw [hg, ← hwy, Homeomorph.symm_apply_apply]
    rcases mem_webSupport_resolution_iff.1 hw with hp | hp
    · have hyp : y ∈ plainSupport E := hF.plain.subset ⟨w, hp, hwy⟩
      obtain ⟨k, hk, e⟩ := exists_node_of_mem_corners (mem_corners_of_mem_plainSupport hy hyp)
      refine ⟨c, ?_⟩
      rw [show w = D.node c k by rw [← hback k hk, e, hg, ← hwy, Homeomorph.symm_apply_apply]]
      exact hcorner k hk
    · exact hp
  by_contra hno
  have h0 : E.node (σ c) 0 ∈ ladder E s (σ c) :=
    rail_subset_ladder ((present_iff hu' hs).2 (by decide : (0 : Fin 8) ≠ 3))
      (node_mem_rail _ (.inl (by decide)))
  obtain ⟨y, -, hy₁, hy₂⟩ := isPreconnected_closed_iff.1
    ((isPreconnected_ladder hu' hs).image g g.continuous.continuousOn) (ladder D r c)
    (⋃ d ∈ {d | d ≠ c}, ladder D r d) isClosed_ladder
    ((toFinite _).isClosed_biUnion fun _ _ => isClosed_ladder)
    (fun z hz => by
      obtain ⟨w, hw, rfl⟩ := hz
      obtain ⟨d, hd⟩ := hexists hw
      rcases eq_or_ne d c with rfl | hne
      exacts [.inl hd, .inr (mem_biUnion (show d ∈ {d | d ≠ c} from hne) hd)])
    ⟨_, ⟨_, h0, hback 0 (by decide)⟩, hcorner 0 (by decide)⟩
    (by
      obtain ⟨d, hd⟩ := hexists hx
      exact ⟨_, ⟨x, hx, rfl⟩, mem_biUnion
        (show d ∈ {d | d ≠ c} from fun e => hno (e ▸ hd)) hd⟩)
  obtain ⟨d, hne, hy'⟩ := mem_iUnion₂.1 hy₂
  exact hne (eq_of_mem_ladder hD hy' hy₁)

/-- **Vertices go to vertices.** -/
theorem apply_node (hD : CrossingsApart D) {c : Fin D.numCrossings}
    (hr : (r c : ℕ) = 1) (hs : (s (σ c) : ℕ) = 1) {k : Fin 8} (hk : k = 4 ∨ k = 7) :
    ω.toFun 1 (D.node c k) = E.node (σ c) k := by
  classical
  have hu := hF.uncoloured
  have hu' := hF.uncoloured'
  have key : ∀ (z : Fin 8) (S : Fin 3 → Finset (Fin 8)) (v : Fin 3 → Fin 8),
      (∀ i, i ≠ (3 : Fin 8) → ∃ a, i ∈ S a) → (∀ a, ∀ i ∈ S a, i ≠ (3 : Fin 8)) →
      (∀ a, v a < 4) → (∀ a, ∃ i ∈ S a, v a = ladderSource i ∨ v a = ladderTarget i) →
      (∀ a, ∃ i ∈ S a, z = ladderSource i ∨ z = ladderTarget i) →
      (∀ a b, a ≠ b → ∀ i ∈ S a, ∀ j ∈ S b, i ≠ j ∧ ∀ l, (l = ladderSource i ∨ l = ladderTarget i) →
        (l = ladderSource j ∨ l = ladderTarget j) → l = z) →
      (∀ a, IsPreconnected (⋃ i ∈ S a, rail E (σ c) i)) →
      ω.toFun 1 (D.node c z) = E.node (σ c) z := by
    intro z S v hcov h3 hv hvS hzS hmeet hpre
    have hfv : ∀ {G : DrawnDiagram} (d : Fin G.numCrossings) a,
        G.node d (v a) ∈ ⋃ i ∈ S a, rail G d i := fun {G} d a => by
      obtain ⟨i, hi, hvi⟩ := hvS a
      exact mem_biUnion hi (node_mem_rail d hvi)
    have hcl : ∀ a, IsClosed (⋃ i ∈ S a, rail D c i) := fun a =>
      (S a).finite_toSet.isClosed_biUnion fun i _ => by
        rw [rail, segment_eq_image_lineMap]
        exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed
    have hzmem : ∀ a, E.node (σ c) z ∈ ⋃ i ∈ S a, rail E (σ c) i := fun a => by
      obtain ⟨i, hi, hzi⟩ := hzS a
      exact mem_biUnion hi (node_mem_rail _ hzi)
    have meet : ∀ {G : DrawnDiagram} (q : G.State) (d : Fin G.numCrossings), G.IsUncoloured →
        (q d : ℕ) = 1 → ∀ a b, a ≠ b →
          (⋃ i ∈ S a, rail G d i) ∩ (⋃ i ∈ S b, rail G d i) ⊆ {G.node d z} := by
      intro G q d hG hq a b hab y hy
      obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 hy.1
      obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hy.2
      obtain ⟨hne, hl⟩ := hmeet a b hab i hi j hj
      obtain ⟨l, ⟨hli, hlj⟩, rfl⟩ := rail_inter_subset hne ((present_iff hG hq).2 (h3 a i hi))
        ((present_iff hG hq).2 (h3 b j hj)) ⟨hyi, hyj⟩
      exact congrArg _ (hl l hli hlj)
    refine apply_eq_of_carried_branches (ω.toFun 1) (fun a => ⋃ i ∈ S a, rail D c i)
      (fun a => ⋃ i ∈ S a, rail E (σ c) i) _ _ hcl hpre (hfv c) (hfv (σ c)) hzmem
      (meet r c hu hr) (meet s (σ c) hu' hs) (fun a => apply_corner hF c (hv a)) fun x hx => ?_
    obtain ⟨a, ha⟩ := mem_iUnion.1 hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 ha
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 (symm_mem_ladder hF hW hD hs
      (rail_subset_ladder ((present_iff hu' hs).2 (h3 a i hi)) hxi))
    obtain ⟨b, hb⟩ := hcov j ((present_iff hu hr).1 hj)
    exact mem_iUnion.2 ⟨b, mem_biUnion hb hxj⟩
  have hp := fun i => isPreconnected_rail (D := E) (σ c) i
  have hn := fun {i k} => node_mem_rail (D := E) (σ c) (i := i) (k := k)
  rcases hk with rfl | rfl
  · refine key 4 ![{0}, {1, 4}, {6, 5, 2, 7}] ![0, 1, 3] (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) fun a => ?_
    fin_cases a <;> simp
    · exact hp 0
    · exact (hp 1).union (E.node (σ c) 5) (hn (by decide)) (hn (by decide)) (hp 4)
    · exact (hp 6).union (E.node (σ c) 6) (hn (by decide)) (.inl (hn (by decide)))
        ((hp 5).union (E.node (σ c) 7) (hn (by decide)) (.inl (hn (by decide)))
          ((hp 2).union (E.node (σ c) 7) (hn (by decide)) (hn (by decide)) (hp 7)))
  · refine key 7 ![{7}, {5, 6}, {1, 4, 0, 2}] ![3, 2, 0] (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) fun a => ?_
    fin_cases a <;> simp
    · exact hp 7
    · exact (hp 5).union (E.node (σ c) 6) (hn (by decide)) (hn (by decide)) (hp 6)
    · exact (hp 1).union (E.node (σ c) 5) (hn (by decide)) (.inl (hn (by decide)))
        ((hp 4).union (E.node (σ c) 4) (hn (by decide)) (.inl (hn (by decide)))
          ((hp 0).union (E.node (σ c) 4) (hn (by decide)) (hn (by decide)) (hp 2)))

end Carried

section Colours

variable {r : D.State} {c : Fin D.numCrossings}

/-- A segment of a resolution at an inner point of a ladder is a piece of that ladder. -/
theorem exists_piece_at_node {k : Fin 8} (hk : 4 ≤ k) {a : Fin (D.resolution r).numEdges} :
    ((D.resolution r).tail a = D.node c k → ∃ i, D.pieceThickness r (.inr (c, i)) ≠ 0 ∧
        ladderSource i = k ∧ (D.resolution r).head a = D.node c (ladderTarget i)) ∧
      ((D.resolution r).head a = D.node c k → ∃ i, D.pieceThickness r (.inr (c, i)) ≠ 0 ∧
        ladderTarget i = k ∧ (D.resolution r).tail a = D.node c (ladderSource i)) := by
  have hne := D.pieceThickness_pieceAt r a
  constructor <;> intro h
  · change D.pieceTail (D.pieceAt r a) = _ at h
    show ∃ i, _ ∧ _ ∧ D.pieceHead (D.pieceAt r a) = _
    generalize D.pieceAt r a = x at h hne
    rcases x with e | ⟨c', i⟩
    · exact absurd h.symm (D.inner_ne_end c hk e).1
    · obtain ⟨rfl, rfl⟩ := D.inner_inj hk h.symm
      exact ⟨i, hne, rfl, rfl⟩
  · change D.pieceHead (D.pieceAt r a) = _ at h
    show ∃ i, _ ∧ _ ∧ D.pieceTail (D.pieceAt r a) = _
    generalize D.pieceAt r a = x at h hne
    rcases x with e | ⟨c', i⟩
    · exact absurd h.symm (D.inner_ne_end c hk e).2
    · obtain ⟨rfl, rfl⟩ := D.inner_inj hk h.symm
      exact ⟨i, hne, rfl, rfl⟩

/-- An inner point of a ladder is a vertex only at the ends of a thick middle. -/
theorem not_isVertex_node (hu : D.IsUncoloured) {k : Fin 8}
    (hk : k ≠ 4 ∧ k ≠ 7 ∨ (r c : ℕ) ≠ 1) : ¬ (D.resolution r).IsVertex (D.node c k) := by
  intro hv
  obtain ⟨c', hc', e | e⟩ := exists_node_of_isVertex hu hv
  all_goals
    obtain ⟨rfl, rfl⟩ := D.inner_inj (show (4 : Fin 8) ≤ _ by decide) e.symm
    exact hk.elim (fun h => by simp at h) fun h => h hc'

variable {γ : Fin (D.resolution r).numEdges → Finset (Fin N)}

/-- Two present pieces with a common end that is no vertex have one colour. -/
theorem colour_eq_rails (hu : D.IsUncoloured) (hγ : (D.resolution r).IsColouring γ) {i j k : Fin 8}
    (hki : k = ladderSource i ∨ k = ladderTarget i) (hkj : k = ladderSource j ∨ k = ladderTarget j)
    (hk : k ≠ 4 ∧ k ≠ 7 ∨ (r c : ℕ) ≠ 1) {a b : Fin (D.resolution r).numEdges}
    (ha : (D.resolution r).tail a = D.node c (ladderSource i) ∧
      (D.resolution r).head a = D.node c (ladderTarget i))
    (hb : (D.resolution r).tail b = D.node c (ladderSource j) ∧
      (D.resolution r).head b = D.node c (ladderTarget j)) : γ a = γ b :=
  colour_eq_of_not_isVertex hγ (not_isVertex_node hu hk)
    (by rw [ha.1, ha.2]; exact node_mem_rail c hki) (by rw [hb.1, hb.2]; exact node_mem_rail c hkj)

/-- A thick middle has the colours of the two pieces that enter it. -/
theorem colour_middle (hγ : (D.resolution r).IsColouring γ)
    {a b b' : Fin (D.resolution r).numEdges}
    (ha : (D.resolution r).tail a = D.node c 4 ∧ (D.resolution r).head a = D.node c 7)
    (hb : (D.resolution r).tail b = D.node c 0 ∧ (D.resolution r).head b = D.node c 4)
    (hb' : (D.resolution r).tail b' = D.node c 5 ∧ (D.resolution r).head b' = D.node c 4) :
    γ a = γ b ∪ γ b' := by
  have src : ∀ i : Fin 8, ladderSource i = 4 → i = 2 := by decide
  have tgt : ∀ i : Fin 8, ladderTarget i = 4 → i = 0 ∨ i = 4 := by decide
  ext t
  have hflow := hγ.2.2.2 (D.node c 4) t
  constructor
  · intro ht
    obtain ⟨e, he, hte⟩ := hflow.2 ⟨a, ha.1, ht⟩
    obtain ⟨i, -, hi, htail⟩ := (exists_piece_at_node (k := 4) le_rfl).2 he
    rcases tgt i hi with rfl | rfl
    · rw [(D.resolution r).eq_of_ends (e := e) (e' := b)
        (by rw [htail, he, hb.1, hb.2]; rfl)] at hte
      exact Finset.mem_union_left _ hte
    · rw [(D.resolution r).eq_of_ends (e := e) (e' := b')
        (by rw [htail, he, hb'.1, hb'.2]; rfl)] at hte
      exact Finset.mem_union_right _ hte
  · intro ht
    obtain ⟨e, he, hte⟩ := hflow.1 (by
      rcases Finset.mem_union.1 ht with h | h
      exacts [⟨b, hb.2, h⟩, ⟨b', hb'.2, h⟩])
    obtain ⟨i, -, hi, hhead⟩ := (exists_piece_at_node (k := 4) le_rfl).1 he
    obtain rfl := src i hi
    rwa [(D.resolution r).eq_of_ends (e := e) (e' := a)
      (by rw [he, hhead, ha.1, ha.2]; rfl)] at hte

/-- **Ladders with equal corners** and equal colours there have equal colours everywhere. -/
theorem colour_eq_ladder {s : E.State} {d : Fin E.numCrossings} (hu : D.IsUncoloured)
    (hu' : E.IsUncoloured) (hnode : E.node d = D.node c) (hs : (s d : ℕ) = r c)
    {δ : Fin (E.resolution s).numEdges → Finset (Fin N)} (hγ : (D.resolution r).IsColouring γ)
    (hδ : (E.resolution s).IsColouring δ)
    (hcorner : ∀ k : Fin 8, k < 4 → ∀ a b,
      D.node c k ∈ segment ℝ ((D.resolution r).tail a) ((D.resolution r).head a) →
      D.node c k ∈ segment ℝ ((E.resolution s).tail b) ((E.resolution s).head b) → γ a = δ b)
    {i : Fin 8} {a : Fin (D.resolution r).numEdges} {b : Fin (E.resolution s).numEdges}
    (ha : (D.resolution r).tail a = D.node c (ladderSource i) ∧
      (D.resolution r).head a = D.node c (ladderTarget i))
    (hb : (E.resolution s).tail b = D.node c (ladderSource i) ∧
      (E.resolution s).head b = D.node c (ladderTarget i))
    (hi : D.pieceThickness r (.inr (c, i)) ≠ 0) : γ a = δ b := by
  have hlab : ∀ j, D.pieceThickness r (.inr (c, j)) ≠ 0 →
      E.pieceThickness s (.inr (d, j)) ≠ 0 := fun j hj => by
    rwa [TraceMatching.pieceThickness_inr hu', hs, ← TraceMatching.pieceThickness_inr hu]
  have fromE : ∀ j, D.pieceThickness r (.inr (c, j)) ≠ 0 → ∃ e,
      (E.resolution s).tail e = E.node d (ladderSource j) ∧
        (E.resolution s).head e = E.node d (ladderTarget j) := fun j hj =>
    exists_segment_rail (hlab j hj)
  have outer : ∀ j : Fin 8, j = 0 ∨ j = 1 ∨ j = 6 ∨ j = 7 →
      D.pieceThickness r (.inr (c, j)) ≠ 0 := by
    rintro j (rfl | rfl | rfl | rfl) <;> rw [TraceMatching.pieceThickness_inr hu] <;>
      rcases state_eq_zero_or_one (r := r) (c := c) hu with h | h <;> simp [h, ladderLabel]
  rw [← hnode] at hb
  -- a piece next to one at a corner
  have via : ∀ {j k k' : Fin 8}, k' < 4 → (k' = ladderSource j ∨ k' = ladderTarget j) →
      ∀ {i : Fin 8}, (k = ladderSource i ∨ k = ladderTarget i) →
      (k = ladderSource j ∨ k = ladderTarget j) → (k ≠ 4 ∧ k ≠ 7 ∨ (r c : ℕ) ≠ 1) →
      D.pieceThickness r (.inr (c, j)) ≠ 0 →
      ∀ {a : Fin (D.resolution r).numEdges} {b : Fin (E.resolution s).numEdges},
      ((D.resolution r).tail a = D.node c (ladderSource i) ∧
        (D.resolution r).head a = D.node c (ladderTarget i)) →
      ((E.resolution s).tail b = E.node d (ladderSource i) ∧
        (E.resolution s).head b = E.node d (ladderTarget i)) → γ a = δ b := by
    intro j k k' hk' hk'j i hki hkj hk hj a b ha hb
    obtain ⟨a', ha'⟩ := exists_segment_rail hj
    obtain ⟨b', hb'⟩ := fromE j hj
    rw [colour_eq_rails hu hγ hki hkj hk ha ha',
      colour_eq_rails hu' hδ hki hkj (hs.symm ▸ hk) hb hb']
    exact hcorner k' hk' a' b' (by rw [ha'.1, ha'.2]; exact node_mem_rail c hk'j)
      (by rw [hb'.1, hb'.2, hnode]; exact node_mem_rail c hk'j)
  have side : ∀ {i : Fin 8}, i = 0 ∨ i = 4 → D.pieceThickness r (.inr (c, i)) ≠ 0 →
      ∀ {a b}, ((D.resolution r).tail a = D.node c (ladderSource i) ∧
        (D.resolution r).head a = D.node c (ladderTarget i)) →
      ((E.resolution s).tail b = E.node d (ladderSource i) ∧
        (E.resolution s).head b = E.node d (ladderTarget i)) → γ a = δ b := by
    rintro i (rfl | rfl) - a b ha hb
    · exact via (j := 0) (k := 0) (k' := 0) (by decide) (by decide) (by decide) (by decide)
        (.inl (by decide)) (outer 0 (by decide)) ha hb
    · exact via (j := 1) (k := 5) (k' := 1) (by decide) (by decide) (by decide) (by decide)
        (.inl (by decide)) (outer 1 (by decide)) ha hb
  rcases eq_or_ne i 2 with rfl | hi2
  · rcases state_eq_zero_or_one (r := r) (c := c) hu with h | h
    · exact via (j := 0) (k := 4) (k' := 0) (by decide) (by decide) (by decide) (by decide)
        (.inr (by omega)) (outer 0 (by decide)) ha hb
    · have h4 : D.pieceThickness r (.inr (c, 4)) ≠ 0 := (present_iff hu h).2 (by decide)
      obtain ⟨a₀, ha₀⟩ := exists_segment_rail (outer 0 (by decide))
      obtain ⟨a₁, ha₁⟩ := exists_segment_rail h4
      obtain ⟨b₀, hb₀⟩ := fromE 0 (outer 0 (by decide))
      obtain ⟨b₁, hb₁⟩ := fromE 4 h4
      rw [colour_middle hγ ha ha₀ ha₁, colour_middle hδ hb hb₀ hb₁,
        side (.inl rfl) (outer 0 (by decide)) ha₀ hb₀, side (.inr rfl) h4 ha₁ hb₁]
  fin_cases i
  · exact side (.inl rfl) hi ha hb
  · exact via (j := 1) (k := 1) (k' := 1) (by decide) (by decide) (by decide) (by decide)
      (.inl (by decide)) (outer 1 (by decide)) ha hb
  · exact absurd rfl hi2
  · exact via (j := 1) (k := 5) (k' := 1) (by decide) (by decide) (by decide) (by decide)
      (.inl (by decide)) (outer 1 (by decide)) ha hb
  · exact side (.inr rfl) hi ha hb
  · exact via (j := 6) (k := 6) (k' := 2) (by decide) (by decide) (by decide) (by decide)
      (.inl (by decide)) (outer 6 (by decide)) ha hb
  · exact via (j := 6) (k := 2) (k' := 2) (by decide) (by decide) (by decide) (by decide)
      (.inl (by decide)) (outer 6 (by decide)) ha hb
  · exact via (j := 7) (k := 3) (k' := 3) (by decide) (by decide) (by decide) (by decide)
      (.inl (by decide)) (outer 7 (by decide)) ha hb

end Colours

end FloerLinks.OuterPassing

end
