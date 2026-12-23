/-
Annuli over intervals glued to incoming circles.
-/
import Canon.Lemmas.ChainFactorization.Cellular.GlueRelabelling
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.OpenCircles.Relations

/-!
# Intervals in place of incoming circles: annuli

A surface is glued to thin strips and to annuli that have one incoming interval each.  Its incoming
circles become intervals, and the brane of an annulus goes to the corners on the circle glued to it.

## Main results

* `FurtherNotions.CircleCap.exists_glueTerms_openCircles`
-/

universe u

namespace FurtherNotions.CircleCap

open ChainFactorization ChainFactorization.CellItem ChainFactorization.CellList List

variable {L : Type u} {α β γ δ : OpenClosedBoundary L} {d : ℤ}

/-- An annulus with only the slot at its marked point gives its brane to the corners on the circle
glued to it. -/
theorem insertAnnulus_label (g₀ : List (PairItem α β γ)) (c : Fin β.numClosed)
    (g : List (PairItem α β γ)) (s t : ℕ) (v : Option L)
    (hs : (g₀.filterMap closedInIndex).lookup (.inr c) = some s) :
    insertAnnulus d g₀ c [(t, v)] g =
      [(0, (g.filter fun x => (x.closedInIndex.map Prod.fst) != some (.inr c)).map
        (modifyWord (map fun z =>
          if z.1 ∈ circleCorners g₀ s then (if z.1 = s then t else z.1, v) else z)))] := by
  unfold insertAnnulus
  simp only [hs, distributions_nil, List.map_cons, List.map_nil, List.map_map]
  simp only [Function.comp_def]
  simp only [foldr_insertAfter_nil, cornerLabels_nil, lookup_map_const]
  refine congrArg (fun l => [((0 : ℤ), l)]) (List.map_congr_left fun x hx => ?_)
  rw [modifyWord_eq_const, modifyWord_eq_const x (List.map _)]
  congr 1
  funext _
  refine List.map_congr_left fun z hz => ?_
  by_cases hc : z.1 ∈ circleCorners g₀ s <;> simp [hc]

/-- Gluing annuli with only the slots at their marked points, on the side of the second cell. -/
theorem foldl_rightStep_label (r : CellList β γ) (v : Option L)
    (slotIn slotOut : Fin β.numClosed → ℕ)
    (hs : ∀ c, ((pairList ([] : CellList α β) r).filterMap closedInIndex).lookup (.inr c) =
      some (slotIn c))
    (hne : ∀ c c', slotIn c ≠ slotOut c')
    (hout : ∀ c c', slotOut c ∉ circleCorners (pairList ([] : CellList α β) r) (slotIn c'))
    (cs : List (Fin β.numClosed)) : ∀ (e : ℤ) (G : List (PairItem α β γ)),
    cs.foldl (fun ts c => ts.flatMap (rightStep d r (fun c => [(slotOut c, v)]) c)) [(e, G)] =
      [(e, (G.filter fun x => cs.all fun c =>
          (x.closedInIndex.map Prod.fst) != some (.inr c)).map
        (modifyWord (map fun z => (((cs.find? fun c => slotIn c == z.1).map slotOut).getD z.1,
          if ∃ c ∈ cs, z.1 ∈ circleCorners (pairList ([] : CellList α β) r) (slotIn c) then v
          else z.2))))] := by
  induction cs with
  | nil =>
    intro e G
    simp only [List.foldl_nil, List.find?_nil, Option.map_none, Option.getD_none, List.all_nil,
      List.filter_true, List.not_mem_nil, false_and, exists_false, if_false]
    refine congrArg (fun l => [(e, l)]) ((List.map_id G).symm.trans (List.map_congr_left ?_))
    intro x _
    cases x <;> simp [modifyWord]
  | cons c cs ih =>
    intro e G
    have hexp : ((([(slotOut c, v)] : List (ℕ × Option L)).length - 1 : ℕ) : ℤ) = 0 := by simp
    rw [List.foldl_cons, List.flatMap_singleton, rightStep,
      insertAnnulus_label _ c G (slotIn c) (slotOut c) v (hs c)]
    simp only [List.map_cons, List.map_nil, hexp, zero_mul, add_zero]
    rw [ih e]
    refine congrArg (fun l => [(e, l)]) ?_
    rw [List.filter_map, List.filter_filter, List.map_map]
    refine congrArg₂ List.map (funext fun x => ?_) (List.filter_congr fun x _ => ?_)
    · simp only [Function.comp_apply, modifyWord_modifyWord]
      rw [modifyWord_eq_const, modifyWord_eq_const x (List.map _)]
      congr 1
      funext _
      simp only [Function.comp_apply, List.map_map]
      refine List.map_congr_left fun z _ => ?_
      have hself : slotIn c ∈ circleCorners (pairList ([] : CellList α β) r) (slotIn c) :=
        List.mem_cons_self
      simp only [Function.comp_apply, List.find?_cons]
      by_cases hz : z.1 = slotIn c
      · have hnone : cs.find? (fun c' => slotIn c' == slotOut c) = none :=
          List.find?_eq_none.2 fun c' _ => by simp [hne c' c]
        simp [hz, hnone, hself, hout]
      · by_cases hc : z.1 ∈ circleCorners (pairList ([] : CellList α β) r) (slotIn c)
        · simp [hz, hc, beq_eq_false_iff_ne.2 (Ne.symm hz)]
        · simp [hc, beq_eq_false_iff_ne.2 (Ne.symm hz)]
    · simp only [Function.comp_apply, List.all_cons]
      cases x <;> simp [closedInIndex, modifyWord, Bool.and_comm]

/-- An item of a cell whose incoming boundaries are glued, with slots renamed by `ρ` and the brane
`v` at the corners without one. -/
def renamedItem (ρ : ℕ → ℕ) (v : Option L) :
    CellItem L (Fin γ.numClosed) (Fin β.numClosed) (Fin β.numOpen) (Fin γ.numOpen) →
      Option (CellItem L (Fin γ.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin γ.numOpen))
  | freeDisc l => some (freeDisc l)
  | disc w => some (disc (w.map fun z => (ρ z.1, z.2.or v)))
  | annulus c w => some (annulus c (w.map fun z => (ρ z.1, z.2.or v)))
  | edge a b => some (edge (2 * a + 1) (2 * b + 1))
  | openOut o a => some (openOut o (2 * a + 1))
  | _ => none

/-- Where every annulus has only the slot at its marked point, nothing moves the exponent. -/
theorem leftExponent_eq_zero (cs : List (Fin β.numClosed)) (l : CellList α β)
    (h : ∀ c ∈ cs, (annulusWord l c).length = 1) (hn : cs.Nodup) : leftExponent d cs l = 0 := by
  induction cs generalizing l with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨hc, hn⟩ := List.nodup_cons.1 hn
    rw [leftExponent, h c List.mem_cons_self, ih _ (fun c' hc' => ?_) hn]
    · simp
    · rw [annulusWord_filter_ne _ fun e => hc (by rwa [← e])]
      exact h c' (List.mem_cons_of_mem _ hc')

variable (d) in
/-- **The terms of a composite** whose first cell has annuli with only the slots at their marked
points: the brane of an annulus goes to the corners on the circle glued to it. -/
theorem exists_glueTerms_eq {r : CellList β γ} (hr : r.IsNodal) (t : Fin β.numClosed → ℕ) :
    ∃ ρ : ℕ → ℕ, ∀ (α : OpenClosedBoundary L) (l : CellList α β) (v : Option L), l.IsNodal →
      (∀ c, annulusWord l c = [(t c, v)]) → glueTerms d l r =
        [(0, r.filterMap (renamedItem ρ v) ++ l.filterMap (glueLeftItem (inSlot r)))] := by
  have hcin : ∀ c : Fin β.numClosed, ∃ a, closedIn c a ∈ r := fun c => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (hr.closedIn_perm.mem_iff.2 (List.mem_finRange c))
    obtain ⟨x, hx, hxp⟩ := List.mem_filterMap.1 hp
    cases x <;> simp [closedInIndex] at hxp
    subst hxp
    exact ⟨_, hx⟩
  choose sa hsa using hcin
  let slotIn : Fin β.numClosed → ℕ := fun c => 2 * sa c + 1
  let slotOut : Fin β.numClosed → ℕ := fun c => 2 * t c
  refine ⟨fun a => (((List.finRange β.numClosed).find? fun c => slotIn c == 2 * a + 1).map
    slotOut).getD (2 * a + 1), fun α l v hl hw => ?_⟩
  have hs : ∀ c, ((pairList ([] : CellList α β) r).filterMap closedInIndex).lookup (.inr c) =
      some (slotIn c) := by
    intro c
    rw [lookup_closedInIndex_pairList, lookup_eq_some_of_mem (p := (c, sa c))
      (hr.closedIn_perm.nodup_iff.2 (List.nodup_finRange _))
      (List.mem_filterMap.2 ⟨_, hsa c, rfl⟩)]
    rfl
  have hne : ∀ c c', slotIn c ≠ slotOut c' := fun c c' => by simp only [slotIn, slotOut]; omega
  have hout : ∀ c c',
      slotOut c ∉ circleCorners (pairList ([] : CellList α β) r) (slotIn c') := fun c c' hx => by
    obtain ⟨a, ha, -⟩ := exists_of_mem_circleCorners _ r hx
    simp only [slotOut] at ha
    omega
  have hV : pairWord l = fun c => [(slotOut c, v)] := funext fun c => by
    rw [pairWord, hw]
    rfl
  rw [glueTerms_eq d hl hr, glueRight, hV, foldl_rightStep_label r v slotIn slotOut hs hne hout,
    leftExponent_eq_zero _ l (fun c _ => by rw [hw]; rfl) (List.nodup_finRange _)]
  have hmem : ∀ c a, r.faceStep.SameCycle (sa c) a →
      2 * a + 1 ∈ circleCorners (pairList ([] : CellList α β) r) (slotIn c) := fun c a h => by
    have hc := hr.end_mem_slots (hsa c) (a := sa c) (by simp [ends])
    have hC := isCircleList_circleCorners (isWellFormed_pairList hl hr) (s := slotIn c)
      ((isWellFormed_pairList hl hr).end_mem_slots (List.mem_append_left _
        (List.mem_map_of_mem (hsa c))) List.mem_cons_self)
    rw [circleCorners_pairList l hr hc] at hC
    refine mem_of_sameCycle
      (S := {x | 2 * x + 1 ∈ circleCorners (pairList ([] : CellList α β) r) (slotIn c)})
      ((List.finite_toSet _).preimage fun a _ b _ h => by simpa using h) (fun x hx => ?_) h
        hC.self_mem
    have := hC.apply_mem hx
    rw [boundaryStep_apply, nextSlot_pairList_odd, oppositeEnd_pairList_odd] at this
    exact this
  have hlab : ∀ x ∈ r, ∀ z ∈ x.word, (if ∃ c ∈ List.finRange β.numClosed, 2 * z.1 + 1 ∈
      circleCorners (pairList ([] : CellList α β) r) (slotIn c) then v else z.2) = z.2.or v := by
    intro x hx z hz
    obtain ⟨hzs, hzl⟩ := hr.labelAfter_of_mem hx hz
    obtain ⟨a, _ | u⟩ := z
    · obtain ⟨s, hs', h⟩ := hr.closed_face a hzs hzl
      obtain ⟨c, hc⟩ := mem_closedInSlots.1 hs'
      obtain rfl : s = sa c := by
        have hn := hr.closedIn_perm.nodup_iff.2 (List.nodup_finRange _)
        exact Option.some.inj ((lookup_eq_some_of_mem (p := (c, s)) hn
          (List.mem_filterMap.2 ⟨_, hc, rfl⟩)).symm.trans (lookup_eq_some_of_mem (p := (c, sa c)) hn
          (List.mem_filterMap.2 ⟨_, hsa c, rfl⟩)))
      rw [if_pos ⟨c, List.mem_finRange c, hmem c a h.symm⟩]
      rfl
    · refine if_neg fun ⟨c, _, hc⟩ => ?_
      obtain ⟨a', ha, h⟩ := exists_of_mem_circleCorners _ r hc
      obtain rfl : a = a' := by simpa using ha
      exact absurd (hzl.symm.trans (labelAfter_of_closedIn hr (hsa c) h).2) (by simp)
  refine congrArg (fun t => [((0 : ℤ), t ++ _)]) ?_
  rw [List.filterMap_map, List.filterMap_filter, joinOpen_pairList_nil, List.filterMap_filterMap]
  refine List.filterMap_congr fun x hx => ?_
  have hx' := hlab x hx
  cases x with
  | disc w =>
    simp [joinRightItem, mapSlots, mapIndex, modifyWord, lowerItem, closedInIndex, renamedItem,
      bne_some_inr]
    exact fun a u h => by simpa using hx' (a, u) h
  | annulus c w =>
    simp [joinRightItem, mapSlots, mapIndex, modifyWord, lowerItem, closedInIndex, renamedItem,
      bne_some_inr]
    exact fun a u h => by simpa using hx' (a, u) h
  | closedIn c a =>
    simp [joinRightItem, mapSlots, mapIndex, modifyWord, lowerItem, closedInIndex, renamedItem,
      bne_some_inr]
  | _ =>
    simp [joinRightItem, mapSlots, mapIndex, modifyWord, lowerItem, closedInIndex, renamedItem,
      bne_some_inr]

/-- The words of the annuli, with branes. -/
theorem annulusWord_openCircles (b : L) (e : Fin α.numClosed ⊕ Fin α.numOpen ≃ Fin δ.numOpen)
    (l : CellList α β) (c : Fin β.numClosed) :
    annulusWord (openCircles b e l) c = (annulusWord l c).map (fillCorner b) := by
  have h (x : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)) :
      (openItem b e x : CellItem L _ (Fin δ.numClosed) _ _).annulusIndex = x.annulusIndex := by
    cases x <;> rfl
  rw [annulusWord, annulusWord, openCircles, List.find?_map, Option.map_map]
  simp only [Function.comp_def, h, word_openItem]
  cases l.find? fun x => x.annulusIndex == some c <;> rfl

/-- The words of the annuli of an identity. -/
theorem annulusWord_relabelling (c : Fin α.numClosed) :
    annulusWord (relabelling α α (Equiv.refl _) (Equiv.refl _)) c = [(2 * c.val + 1, none)] := by
  have hl := CellList.isNodal_relabelling α α (Equiv.refl _) (Equiv.refl _) (fun _ => rfl)
    fun _ => rfl
  obtain ⟨A, w, C, hsplit, hw, -⟩ := exists_split_annulus
    (hl.annulus_perm.nodup_iff.2 (List.nodup_finRange _))
    (hl.annulus_perm.mem_iff.2 (List.mem_finRange c))
  have hmem : annulus c w ∈ relabelling α α (Equiv.refl _) (Equiv.refl _) :=
    hsplit ▸ List.mem_append_right _ List.mem_cons_self
  rw [relabelling, List.mem_append, List.mem_flatMap, List.mem_flatMap] at hmem
  rcases hmem with ⟨o, -, ho⟩ | ⟨c', -, hc'⟩
  · simp at ho
  · simp only [List.mem_cons, CellItem.annulus.injEq, List.not_mem_nil, or_false,
      reduceCtorEq] at hc'
    obtain ⟨rfl, rfl⟩ := hc'
    exact hw

/-- **Gluing annuli over intervals** gives the surface with intervals in place of incoming circles,
where gluing the identity gives the surface. -/
theorem exists_glueTerms_openCircles {b : L} {e : Fin α.numClosed ⊕ Fin α.numOpen ≃ Fin δ.numOpen}
    [IsEmpty (Fin δ.numClosed)] (h₁ : ∀ k, δ.src (e (.inl k)) = b ∧ δ.tgt (e (.inl k)) = b)
    (h₂ : ∀ k, δ.src (e (.inr k)) = α.src k ∧ δ.tgt (e (.inr k)) = α.tgt k)
    {r : CellList α β} (hr : r.IsNodal) (d : ℤ) : ∃ F : CellList α β, F.IsNodal ∧
      glueTerms d (relabelling α α (Equiv.refl _) (Equiv.refl _)) r = [(0, F)] ∧
      glueTerms d (openCircles b e (relabelling α α (Equiv.refl _) (Equiv.refl _))) r =
        [(0, openCircles b e F)] := by
  have hl := CellList.isNodal_relabelling α α (Equiv.refl _) (Equiv.refl _) (fun _ => rfl)
    fun _ => rfl
  obtain ⟨ρ, hρ⟩ := exists_glueTerms_eq d hr fun c : Fin α.numClosed => 2 * c.val + 1
  have h₃ := hρ α _ none hl annulusWord_relabelling
  refine ⟨_, (isNodal_degree_glueTerms hl hr d (h₃ ▸ List.mem_singleton_self _)).1, h₃,
    (hρ δ _ (some b) (isNodal_openCircles h₁ h₂ hl) fun c => by
      rw [annulusWord_openCircles, annulusWord_relabelling]
      rfl).trans (congrArg (fun F => [(0, F)]) ?_)⟩
  rw [openCircles, openCircles, List.map_append, List.map_filterMap, List.map_filterMap,
    List.filterMap_map]
  refine congrArg₂ (· ++ ·) (List.filterMap_congr fun x _ => ?_)
    (List.filterMap_congr fun x _ => ?_)
  · cases x <;> simp [renamedItem, openItem, fillCorner]
  · cases x <;> simp [glueLeftItem, openItem, fillCorner, Function.comp_def]

end FurtherNotions.CircleCap
