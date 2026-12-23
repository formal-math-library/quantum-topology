/-
The resolutions of the middle of two tangle maps.
-/
import Canon.Lemmas.FoamCategories.Lasagna.Insertion
import Canon.Lemmas.FoamCategories.Lasagna.ClearResolutions
import Canon.Lemmas.FoamCategories.Lasagna.InsideResolutions
import Canon.FoamCategories.Lasagna.MoveMaps

/-!
# The webs between two tangle maps

Let two diagrams agree outside a strictly convex disc, the rim ends of the segments in the disc of
the second being ends of segments of the first.  Then a resolution of the second has no points on
and outside the rim but those of one of the first with equal choices outside, and all of that
outside.  The states of the second with given choices outside are numbered by the choices inside.

## Main definitions

* `FloerLinks.TangleMaps.choiceWord`: choices inside as a sequence.
* `FloerLinks.TangleMaps.middleState`: the state with given choices inside and those of another
  state outside.

## Main results

* `FloerLinks.TangleMaps.resolution_sdiff_interior_subset`,
  `FloerLinks.TangleMaps.resolution_sdiff_subset`: the two inclusions.
* `FloerLinks.TangleMaps.sum_sameOuter`: a sum over the states with given choices outside.
-/

noncomputable section

open GlFoam FoamCat Set

namespace FloerLinks.TangleMaps

set_option maxSynthPendingDepth 3

variable {D D' D'' : DrawnDiagram} {U : Set (ℝ × ℝ)} {m k : ℕ}

/-- Every end of a segment of an uncoloured diagram is a point of every resolution. -/
theorem end_mem_resolution (hD : D.IsUncoloured) (r : D.State) {e : Fin D.numEdges} {x : ℝ × ℝ}
    (hx : x = D.tail e ∨ x = D.head e) : x ∈ webSupport (D.resolution r) := by
  obtain ⟨y, hy, hyx⟩ : ∃ y, D.pieceThickness r y ≠ 0 ∧ (x = D.pieceTail y ∨ x = D.pieceHead y) := by
    by_cases hp : D.IsPlain e
    · exact ⟨.inl e, by simp [DrawnDiagram.pieceThickness, hp, hD e], hx⟩
    · obtain ⟨c, hc⟩ := not_forall.1 hp
      obtain ⟨j, hj, rfl⟩ := D.exists_corner c (x := x) (by
        rw [not_and_or, not_not, not_not] at hc
        rcases hc with rfl | rfl <;> rcases hx with rfl | rfl <;> simp)
      obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      · exact ⟨.inr (c, 0), by rw [pieceThickness_ladder hD]; simp [ladderLabel], .inl rfl⟩
      · exact ⟨.inr (c, 1), by rw [pieceThickness_ladder hD]; simp [ladderLabel], .inl rfl⟩
      · exact ⟨.inr (c, 6), by rw [pieceThickness_ladder hD]; simp [ladderLabel], .inr rfl⟩
      · exact ⟨.inr (c, 7), by rw [pieceThickness_ladder hD]; simp [ladderLabel], .inr rfl⟩
  obtain ⟨i, it, ih, -⟩ := ResolutionPieces.exists_segment D r y hy
  refine mem_iUnion.2 ⟨i, ?_⟩
  rw [it, ih]
  rcases hyx with rfl | rfl
  exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]

/-- The ends on the rim of segments in the disc of the second diagram are ends of the first. -/
def SharesRim (D D' : DrawnDiagram) (U : Set (ℝ × ℝ)) : Prop :=
  ∀ f, InDisc D' U f → ∀ x, (x = D'.tail f ∨ x = D'.head f) → x ∉ interior U →
    ∃ g, x = D.tail g ∨ x = D.head g

/-- A diagram that touches the rim only where it leaves the disc shares the rim. -/
theorem sharesRim_of_touchesRimAtEnds (h : AgreeOutside D D' U m) (hrim : TouchesRimAtEnds D' U) :
    SharesRim D D' U := by
  intro f hf x hx hi
  rcases hx with rfl | rfl
  · obtain ⟨e', he', hee⟩ := ((hrim f hf).1).resolve_left hi
    obtain ⟨e, -, -, he⟩ := h.symm.exists_not_inDisc he'
    exact ⟨e, .inr (hee.symm.trans he)⟩
  · obtain ⟨e', he', hee⟩ := ((hrim f hf).2).resolve_left hi
    obtain ⟨e, -, he, -⟩ := h.symm.exists_not_inDisc he'
    exact ⟨e, .inl (hee.symm.trans he)⟩

/-- **A resolution of the second has no points on and outside the rim but those of the first.** -/
theorem resolution_sdiff_interior_subset (h : AgreeOutside D D' U m) (hrim : SharesRim D D' U)
    (r : D.State) (r' : D'.State) (hr : SameOuter D D' m r r') :
    webSupport (D'.resolution r') \ interior U ⊆ webSupport (D.resolution r) \ interior U := by
  have hcongr := outerSegments_resolution_congr h r r' hr
  obtain ⟨hU, -, hint, hDu, -, -, hD', -, -⟩ := id h
  rintro x ⟨hx, hxi⟩
  refine ⟨?_, hxi⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  by_cases hin : (D'.resolution r').tail i ∈ U ∧ (D'.resolution r').head i ∈ U
  · have hend : x = (D'.resolution r').tail i ∨ x = (D'.resolution r').head i := by
      rw [← convexHull_pair] at hi
      simpa using mem_of_mem_convexHull_of_notMem_interior hU
        (insert_subset hin.1 (singleton_subset_iff.2 hin.2)) hi hxi
    change x = D'.pieceTail (D'.pieceAt r' i) ∨ x = D'.pieceHead (D'.pieceAt r' i) at hend
    obtain ⟨ht, hh⟩ := hin
    change D'.pieceTail (D'.pieceAt r' i) ∈ U at ht
    change D'.pieceHead (D'.pieceAt r' i) ∈ U at hh
    obtain ⟨f, hf, hxf⟩ : ∃ f, InDisc D' U f ∧ (x = D'.tail f ∨ x = D'.head f) := by
      generalize D'.pieceAt r' i = y at ht hh hend
      rcases y with f | ⟨c, j⟩
      · exact ⟨f, ⟨ht, hh⟩, hend⟩
      · have hc : m ≤ (c : ℕ) := by
          by_contra hlt
          have hout := fun {q : ℝ × ℝ} (hq : q ∈ interior (convexHull ℝ (corners D' c))) =>
            notMem_of_mem_interior hU.convex hint (hD'.2.2.1 c (not_le.1 hlt)) hq
          rcases (piece_mem_interior c j).1 with q | q
          exacts [hout q ht, hout q hh]
        obtain ⟨hov, hun⟩ := hD'.2.2.2 c hc
        have hhull : x ∈ convexHull ℝ (corners D' c) := by
          rcases hend with rfl | rfl <;> exact D'.node_mem_hull c _
        have hsub : corners D' c ⊆ U := by
          rintro q (rfl | rfl | rfl | rfl)
          exacts [hov.1, hov.2, hun.1, hun.2]
        rcases mem_of_mem_convexHull_of_notMem_interior hU hsub hhull hxi with q | q | q | q
        exacts [⟨_, hov, .inl q⟩, ⟨_, hov, .inr q⟩, ⟨_, hun, .inl q⟩, ⟨_, hun, .inr q⟩]
    obtain ⟨g, hg⟩ := hrim f hf x hxf hxi
    exact end_mem_resolution hDu r hg
  · obtain ⟨j, -, hj⟩ : ((D'.resolution r').tail i, (D'.resolution r').head i) ∈
        outerSegments U (D.resolution r) := hcongr ▸ ⟨i, not_and_or.1 hin, rfl⟩
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hj
    exact mem_iUnion.2 ⟨j, by rw [← h₁, ← h₂]; exact hi⟩

/-- **Outside the disc a resolution of the second has all points of the first.** -/
theorem resolution_sdiff_subset (h : AgreeOutside D D' U m) (r : D.State) (r' : D'.State)
    (hr : SameOuter D D' m r r') :
    webSupport (D.resolution r) \ U ⊆ webSupport (D'.resolution r') := by
  rintro x ⟨hx, hxU⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  have hout : (D.resolution r).tail i ∉ U ∨ (D.resolution r).head i ∉ U :=
    not_and_or.1 fun hin => hxU (h.1.convex.segment_subset hin.1 hin.2 hi)
  obtain ⟨j, -, hj⟩ : ((D.resolution r).tail i, (D.resolution r).head i) ∈
      outerSegments U (D'.resolution r') :=
    outerSegments_resolution_congr h r r' hr ▸ ⟨i, hout, rfl⟩
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hj
  exact mem_iUnion.2 ⟨j, by rw [← h₁, ← h₂]; exact hi⟩

/-- The choices inside as a sequence, zero beyond the last crossing. -/
def choiceWord {k : ℕ} (u : Fin k → Fin 2) (i : ℕ) : ℕ :=
  if h : i < k then (u ⟨i, h⟩ : ℕ) else 0

/-- A state of an uncoloured diagram has one of two choices at each crossing. -/
theorem state_lt_two (hD : D.IsUncoloured) (r : D.State) (c : Fin D.numCrossings) :
    (r c : ℕ) < 2 := by
  have := (r c).isLt
  simp only [DrawnDiagram.leftColour, DrawnDiagram.rightColour, hD _, min_self] at this
  omega

/-- Equal choices outside compose. -/
theorem sameOuter_trans (hm : m ≤ D'.numCrossings) {r : D.State} {r' : D'.State} {r'' : D''.State}
    (h : SameOuter D D' m r r') (h' : SameOuter D' D'' m r' r'') : SameOuter D D'' m r r'' :=
  fun c c'' e hc => (h c ⟨c, hc.trans_le hm⟩ rfl hc).trans (h' ⟨c, hc.trans_le hm⟩ c'' e hc)

/-- Equal choices outside are symmetric. -/
theorem sameOuter_symm {r : D.State} {r' : D'.State} (h : SameOuter D D' m r r') :
    SameOuter D' D m r' r := fun c c' e hc => (h c' c e.symm (e ▸ hc)).symm

section Sum

variable (hDu : D.IsUncoloured) (hD'u : D'.IsUncoloured) (hm : m ≤ D.numCrossings)

/-- The state with the choices of `r` outside and `u` inside. -/
def middleState (r : D.State) (u : Fin k → Fin 2) : D'.State := fun c =>
  ⟨if h : (c : ℕ) < m then (r ⟨c, h.trans_le hm⟩ : ℕ) else choiceWord u ((c : ℕ) - m), by
    simp only [DrawnDiagram.leftColour, DrawnDiagram.rightColour, hD'u _, min_self]
    split_ifs with h
    · exact state_lt_two hDu r _
    · unfold choiceWord
      split_ifs with h'
      · exact (u _).isLt
      · norm_num⟩

/-- It has the choices of `r` outside. -/
theorem sameOuter_middleState (r : D.State) (u : Fin k → Fin 2) :
    SameOuter D D' m r (middleState hDu hD'u hm r u) := fun c c' e hc => by
  show _ = dite _ _ _
  rw [dif_pos (e ▸ hc)]
  exact congrArg (fun d => (r d : ℕ)) (Fin.ext e)

variable (hk : m + k = D'.numCrossings)
include hk

/-- Its choices inside are the given ones. -/
theorem innerState_middleState (r : D.State) (u : Fin k → Fin 2) :
    innerState D' m (middleState hDu hD'u hm r u) = choiceWord u := by
  funext i
  unfold innerState
  by_cases h : m + i < D'.numCrossings
  · rw [dif_pos h]
    show dite _ _ _ = _
    rw [dif_neg (by simp)]
    simp
  · rw [dif_neg h, choiceWord, dif_neg (by omega)]

/-- Different choices inside give different states. -/
theorem middleState_injective (r : D.State) :
    Function.Injective (middleState (k := k) hDu hD'u hm r) := fun u v e => funext fun i => by
  have h := congrFun (congrArg (innerState D' m) e) i
  rw [innerState_middleState hDu hD'u hm hk, innerState_middleState hDu hD'u hm hk] at h
  simpa [choiceWord, i.isLt, Fin.ext_iff] using h

/-- Every state with those choices outside is of this kind. -/
theorem exists_middleState_eq {r : D.State} {r' : D'.State} (h : SameOuter D D' m r r') :
    ∃ u : Fin k → Fin 2, middleState hDu hD'u hm r u = r' := by
  refine ⟨fun i => ⟨r' ⟨m + i, by omega⟩, state_lt_two hD'u r' _⟩, funext fun c => Fin.ext ?_⟩
  show dite _ _ _ = (r' c : ℕ)
  split_ifs with hc
  · exact h ⟨c, hc.trans_le hm⟩ c rfl hc
  · have hlt : (c : ℕ) - m < k := by have := c.isLt; omega
    rw [choiceWord, dif_pos hlt]
    exact congrArg (fun d => (r' d : ℕ)) (Fin.ext (show m + ((c : ℕ) - m) = c by omega))

/-- **A sum supported on the states with given choices outside is one over the choices inside.** -/
theorem sum_sameOuter {M : Type*} [AddCommMonoid M] (r : D.State) (F : D'.State → M)
    (hF : ∀ r', ¬ SameOuter D D' m r r' → F r' = 0) :
    ∑ r', F r' = ∑ u : Fin k → Fin 2, F (middleState hDu hD'u hm r u) := by
  refine (Fintype.sum_of_injective _ (middleState_injective hDu hD'u hm hk r) _ F
    (fun r' hr' => hF r' fun h => hr' ?_) fun _ => rfl).symm
  obtain ⟨u, hu⟩ := exists_middleState_eq hDu hD'u hm hk h
  exact ⟨u, hu⟩

end Sum

end FloerLinks.TangleMaps

end
