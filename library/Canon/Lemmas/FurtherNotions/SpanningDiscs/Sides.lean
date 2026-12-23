/-
The white faces on the two sides of a product disc.
-/
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.DiscClasses
import Canon.Lemmas.FurtherNotions.SpanningDiscs.Jumps
import Canon.Lemmas.FurtherNotions.SpanningDiscs.Levels
import Canon.Lemmas.FurtherNotions.SpanningDiscs.Outside

/-!
# The sides of a product disc

A product disc has white faces on both of its sides.  The function that tells these sides apart
jumps at the two ideal vertices of the disc.  For disjoint discs these functions do not cross.

## Main definitions

* `FurtherNotions.SpanningDiscs.whitePoint`: a point in every white face.

## Main results

* `FurtherNotions.SpanningDiscs.exists_side`: the function of a disc.
* `FurtherNotions.SpanningDiscs.jumpsAt_side`: its jumps.
* `FurtherNotions.SpanningDiscs.exists_forall_ne`: disjoint discs do not cross.
-/

open FurtherTheory FurtherTheory.IdealPolyhedron FurtherTheory.MapSurface FurtherTheory.TameDisc Set

namespace FurtherNotions.SpanningDiscs

/-- A function without zeros on a connected set has one sign there. -/
theorem pos_iff_pos {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) {f : X → ℝ}
    (hf : Continuous f) (h : ∀ x ∈ S, f x ≠ 0) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    0 < f x ↔ 0 < f y := by
  have key {x y : X} (hx : x ∈ S) (hy : y ∈ S) (h0 : 0 < f x) : 0 < f y := by
    by_contra! h1
    obtain ⟨z, hz, hz'⟩ := hS.intermediate_value hy hx hf.continuousOn ⟨h1, h0.le⟩
    exact h z hz hz'
  exact ⟨key hx hy, key hy hx⟩

variable {IdealEdge ShadedFace IdealVertex WhiteFace : Type*} [Finite IdealEdge]
  {Q : CombinatorialMapB IdealEdge ShadedFace IdealVertex WhiteFace} (e : Drawing (medialMap Q))

/-- A point of a white face, drawn on the ball. -/
noncomputable def whitePoint (W : WhiteFace) : Ball :=
  draw e (isConnected_openFace (medialMap Q) (.inl W)).nonempty.some

variable {e}

/-- Drawing a set keeps it connected. -/
theorem isPreconnected_image_draw {S : Set (Surface (medialMap Q))} (hS : IsPreconnected S) :
    IsPreconnected (draw e '' S) :=
  hS.image _ (isEmbedding_ofSphere.continuous.comp e.continuous).continuousOn

/-- A connected set round a white face contains its point. -/
theorem whitePoint_mem_image {W : WhiteFace} {S : Set (Surface (medialMap Q))}
    (h : openFace (medialMap Q) (.inl W) ⊆ S) : whitePoint e W ∈ draw e '' S :=
  ⟨_, h (isConnected_openFace (medialMap Q) (.inl W)).nonempty.some_mem, rfl⟩

/-- The white faces are off the product discs and the ideal vertices. -/
theorem draw_notMem (D : ProductDisc e) {W : WhiteFace} {b : Surface (medialMap Q)}
    (hb : b ∈ openFace (medialMap Q) (.inl W)) : draw e b ∉ vertexPoints e ∪ D.1 := by
  rintro (⟨d, hd⟩ | h)
  · obtain rfl := (ofSphere_injective.comp e.injective) hd
    exact vertex_notMem_openFace _ _ _ (vertex_vert (medialMap Q) d ▸ hb)
  · exact disjoint_left.1 (disjoint_shadedPart W) hb (D.2.2.1 h)

/-- **A function tells the sides of a product disc apart**, as far as white faces lie there. -/
theorem exists_side (D : ProductDisc e) : ∃ s : WhiteFace → ZMod 2, (∃ W W', s W ≠ s W') ∧ ∀ W W',
    (s W = s W' → whitePoint e W' ∈ connectedComponentIn (vertexPoints e ∪ D.1)ᶜ (whitePoint e W)) ∧
      (whitePoint e W' ∈ connectedComponentIn D.1ᶜ (whitePoint e W) → s W = s W') := by
  classical
  obtain ⟨φ, hφ, h0, hr, hconn⟩ := exists_level D.2.1
  have hmem (W : WhiteFace) := (isConnected_openFace (medialMap Q) (.inl W)).nonempty.some_mem
  have hne {W : WhiteFace} {b} (hb : b ∈ openFace (medialMap Q) (.inl W)) : φ (draw e b) ≠ 0 :=
    fun h => draw_notMem D hb (Or.inr ((h0 _).1 h))
  -- there are white faces on both sides
  have hside (r : ℝ) (h1 : |r| ≤ 1) (hr0 : r ≠ 0) : ∃ W, 0 < r * φ (whitePoint e W) := by
    obtain ⟨x, rfl⟩ := hr r h1
    have h := connectedComponentIn_compl_eq hφ hr0 (by simpa using (hconn ∅ (by simp)).2 (φ x))
    rw [(Set.ext h0 : {z | φ z = 0} = D.1)] at h
    obtain ⟨b, hb, hbW⟩ := D.2.2.2.2 _ ⟨x, fun h => hr0 ((h0 x).2 h), h⟩
    obtain ⟨W, hbW⟩ := mem_iUnion.1 hbW
    exact ⟨W, (pos_iff_pos (isPreconnected_image_draw (isConnected_openFace _ _).isPreconnected)
      (continuous_const.mul hφ) (forall_mem_image.2 fun b hb => mul_ne_zero hr0 (hne hb))
        (mem_image_of_mem _ hbW) (mem_image_of_mem _ (hmem W))).1 hb⟩
  have hiff {a b : ℝ} : (if 0 < a then 1 else 0 : ZMod 2) = (if 0 < b then 1 else 0) ↔
      (0 < a ↔ 0 < b) := by
    split_ifs <;> simp [*]
  refine ⟨fun W => if 0 < φ (whitePoint e W) then 1 else 0, ?_, fun W W' => ?_⟩
  · obtain ⟨W, hW⟩ := hside 1 (by simp) one_ne_zero
    obtain ⟨W', hW'⟩ := hside (-1) (by simp) (by simp)
    rw [one_mul] at hW
    exact ⟨W, W', fun h => by linarith [(hiff.1 h).1 hW]⟩
  · rw [hiff]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · refine ((hconn (vertexPoints e) (forall_mem_range.2 fun d => norm_ofSphere _)).2
        (φ (whitePoint e W))).subset_connectedComponentIn ⟨mul_self_pos.2 (hne (hmem W)),
          fun h => draw_notMem D (hmem W) (Or.inl h)⟩ ?_ ⟨?_,
            fun h => draw_notMem D (hmem W') (Or.inl h)⟩
      · rintro z ⟨hz, hz'⟩ (h | h)
        · exact hz' h
        · simp [(h0 z).2 h] at hz
      · rcases (hne (hmem W)).lt_or_gt with h' | h'
        · exact mul_pos_of_neg_of_neg h' ((hne (hmem W')).lt_of_le
            (not_lt.1 (h.not.1 h'.not_gt)))
        · exact mul_pos h' (h.1 h')
    · exact pos_iff_pos (isPreconnected_connectedComponentIn (F := D.1ᶜ)) hφ (fun z hz h' =>
        connectedComponentIn_subset _ _ hz ((h0 z).1 h')) (mem_connectedComponentIn fun h =>
          draw_notMem D (hmem W) (Or.inr h)) h

/-- The function that tells the sides of a product disc apart. -/
noncomputable def side (D : ProductDisc e) : WhiteFace → ZMod 2 := (exists_side D).choose

/-- White faces on one side of a disc stay joined when the ideal vertices are taken out. -/
theorem whitePoint_mem_of_side_eq {D : ProductDisc e} {W W' : WhiteFace}
    (h : side D W = side D W') :
    whitePoint e W' ∈ connectedComponentIn (vertexPoints e ∪ D.1)ᶜ (whitePoint e W) :=
  ((exists_side D).choose_spec.2 W W').1 h

/-- White faces in a connected set off a disc are on one side. -/
theorem side_eq_of_subset {D : ProductDisc e} {W W' : WhiteFace} {S : Set Ball}
    (hS : IsPreconnected S) (hSD : S ⊆ D.1ᶜ) (hW : whitePoint e W ∈ S) (hW' : whitePoint e W' ∈ S) :
    side D W = side D W' :=
  ((exists_side D).choose_spec.2 W W').2 (hS.subset_connectedComponentIn hW hSD hW')

/-- The white face to the left of a dart reaches the ideal vertex on its edge. -/
theorem vertex_mem_closure (d : IdealEdge) : vertex (medialMap Q) (Q.edge d) ∈
    closure (openFace (medialMap Q) (.inl (Q.face d))) := by
  refine (vertex_mem_closure_iff _).2 ⟨((Q.rot⁻¹ * Q.flip) d, true), ?_, ?_⟩
  · exact (congrArg Q.edge (Q.rot.apply_symm_apply (Q.flip d))).trans (edge_flip d)
  · exact congrArg Sum.inl ((Q.face_eq_iff _ _).2 ⟨-1, by simp⟩)

/-- **The function of a disc jumps at its two ideal vertices.** -/
theorem jumpsAt_side (hne : ∀ d, Q.vert d ≠ Q.vert (Q.flip d)) {D : ProductDisc e}
    {u v : IdealVertex} (h : Joins D.curve s(u, v)) : JumpsAt Q (side D) u v := by
  classical
  have := preconnectedSpace_of_homeomorph e
  have : Finite IdealVertex := .of_surjective _ Q.edge_surjective
  have := Fintype.ofFinite IdealVertex
  -- the white faces at another ideal vertex are on one side
  have hjump (w : IdealVertex) (hw : w ∉ s(u, v)) : jump Q w (side D) = 0 := by
    obtain ⟨d, rfl⟩ := Q.edge_surjective w
    have hd := isPreconnected_insert (vertex_mem_closure (Q := Q) (Q.flip d))
    rw [edge_flip] at hd
    rw [jump_edge, CharTwo.add_eq_zero]
    refine side_eq_of_subset (isPreconnected_image_draw
      ((isPreconnected_insert (vertex_mem_closure d)).union _ (mem_insert _ _) (mem_insert _ _) hd))
        ?_ (whitePoint_mem_image ((subset_insert _ _).trans subset_union_left))
          (whitePoint_mem_image ((subset_insert _ _).trans subset_union_right))
    rintro _ ⟨b, (rfl | hb) | (rfl | hb), rfl⟩ hbD
    exacts [hw ((h _).1 hbD), draw_notMem D hb (Or.inr hbD), hw ((h _).1 hbD),
      draw_notMem D hb (Or.inr hbD)]
  -- so the jumps at the two ideal vertices of the disc are equal
  obtain ⟨huv, d, d', rfl, rfl, h₁, -⟩ := adj_of_joins hne h
  have hsum := sum_jump_eq_zero hne (Q.vert d) (side D)
  rw [Finset.sum_eq_add (Q.edge d) (Q.edge d') huv (fun w _ hw => hjump w (by simpa using hw))
    (fun h => (h (by simpa using ⟨d, rfl, rfl⟩)).elim)
      (fun h => (h (by simpa using ⟨d', rfl, h₁.symm⟩)).elim), CharTwo.add_eq_zero] at hsum
  have h1 : jump Q (Q.edge d) (side D) = 1 := by
    refine (by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) _ fun h0 => ?_
    obtain ⟨W, W', hW⟩ := (exists_side D).choose_spec.1
    obtain ⟨N, hN⟩ := exists_forall_add_eq_sum (Q := Q) W W'
    refine hW (CharTwo.add_eq_zero.1 ((hN (side D)).trans (Finset.sum_eq_zero fun w _ => ?_)))
    by_cases hw : w ∈ s(Q.edge d, Q.edge d')
    · rcases Sym2.mem_iff.1 hw with rfl | rfl
      exacts [by rw [h0, mul_zero], by rw [← hsum, h0, mul_zero]]
    · rw [hjump w hw, mul_zero]
  intro w
  by_cases hw : w ∈ s(Q.edge d, Q.edge d')
  · rcases Sym2.mem_iff.1 hw with rfl | rfl
    exacts [by simp [h1, huv], by simp [← hsum, h1, huv.symm]]
  · rw [hjump w hw]
    rw [Sym2.mem_iff, not_or] at hw
    simp [hw.1, hw.2]

/-- **Disjoint discs do not cross**: one of the four parts into which they cut the boundary contains
no white face. -/
theorem exists_forall_ne {D D' : ProductDisc e} (h : AreDisjoint D D') :
    ∃ p q, ∀ W, side D W = p → side D' W ≠ q := by
  by_contra! hex
  choose W hW hW' using hex
  -- the other disc, without its ideal vertices, reaches both sides
  have hmem (p : ZMod 2) : ∃ S ⊆ D.1ᶜ, IsPreconnected S ∧ whitePoint e (W p 0) ∈ S ∧
      (S ∩ (D'.1 \ vertexPoints e)).Nonempty := by
    have hS := whitePoint_mem_of_side_eq ((hW p 0).trans (hW p 1).symm)
    have hS' := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, hS⟩)
    have hsub := connectedComponentIn_subset (vertexPoints e ∪ D.1)ᶜ (whitePoint e (W p 0))
    refine ⟨_, hsub.trans (compl_subset_compl.2 subset_union_right),
      isPreconnected_connectedComponentIn, hS', ?_⟩
    by_contra! h0
    have := side_eq_of_subset isPreconnected_connectedComponentIn
      (fun z hz hzD => h0.le ⟨hz, hzD, fun hv => hsub hz (Or.inl hv)⟩) hS' hS
    rw [hW', hW'] at this
    exact zero_ne_one this
  obtain ⟨S, hSD, hS, hWS, hSD'⟩ := hmem 0
  obtain ⟨T, hTD, hT, hWT, z, hzT, hzD'⟩ := hmem 1
  obtain ⟨_, _, _, _, hconn⟩ := exists_level D'.2.1
  have hD' := (hconn (vertexPoints e) (forall_mem_range.2 fun d => norm_ofSphere _)).1
  have := side_eq_of_subset ((hS.union' hSD' hD').union' ⟨z, Or.inr hzD', hzT⟩ hT)
    (union_subset (union_subset hSD fun z hz hzD => hz.2 (h ⟨hzD, hz.1⟩)) hTD)
      (Or.inl (Or.inl hWS)) (Or.inr hWT)
  rw [hW, hW] at this
  exact zero_ne_one this

end FurtherNotions.SpanningDiscs
