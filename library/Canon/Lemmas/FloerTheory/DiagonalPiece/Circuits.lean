/-
The circuits of the reflected and capped code.
-/
import Canon.Lemmas.FloerTheory.DiagonalPiece.Loop

/-!
# The circuits of the reflected and capped code

A circuit of the new code is the reflection of one of the old code, continued through the piece,
or one of the six that stay in the piece and at the new extra point.  The marked circuits are
the reflections of the marked ones.

## Main definitions

* `FloerTheory.DiagonalPiece.circuitLabel`: the old corner or inner cell of a new corner.

## Main statements

* `FloerTheory.DiagonalPiece.exists_iterate_label`: every corner follows its representative.
* `FloerTheory.DiagonalPiece.card_faces`, `FloerTheory.DiagonalPiece.card_marked_faces`: the numbers.
-/

namespace FloerTheory.DiagonalPiece

open BorderedFloer BorderedFloer.CurvePairing BorderedFloer.CodeGluing HeegaardFloer
  FloerAnalysis.CodeDarts Function

variable {m g : ℕ} {p₀ : Fin m} {edge₀ : Fin m × ZMod 4 → Fin m × ZMod 4}
  {P₀ : Finset (Fin m × ZMod 4)} {low₀ : Fin m → Fin g ⊕ Fin 2}

/-- A corner at the new extra point or in the piece. -/
abbrev LocalCorner : Type :=
  ZMod 4 ⊕ (Path × ZMod 4)

/-- The next corner, as long as the circuit stays at the new extra point and in the piece. -/
def localNext : Option LocalCorner → Option LocalCorner
  | none => none
  | some (Sum.inl j) => some (Sum.inr (topCorner j))
  | some (Sum.inr s) => Sum.elim (fun t => some (Sum.inr (t.1, t.2 - 1)))
      (Sum.elim (fun i => some (Sum.inl (i - 1))) fun _ => none) (pathEdge s.1 s.2)

/-- The cell of a local corner. -/
def localCell : LocalCorner → Fin 4 × Fin 4
  | Sum.inl j => cornerCell (topCorner j).1 (topCorner j).2
  | Sum.inr s => cornerCell s.1 s.2

/-- The old corner that a cell continues, or its number as an inner cell. -/
def cellClass (c : Fin 4 × Fin 4) : ZMod 4 ⊕ Fin 6 :=
  if IsOuterCell c then Sum.inl 0 else if c.2 = 3 then Sum.inl (endOfSide c.1)
    else Sum.inr (if c.1 = 0 then c.2.castLE (by omega) else if c.1 = 1 then c.2.castLE (by omega) + 2
      else 5)

/-- A corner of each inner cell. -/
def innerCorner : Fin 6 → Path × ZMod 4 :=
  ![(⟨(0, 0), by decide⟩, 0), (⟨(0, 1), by decide⟩, 0), (⟨(0, 2), by decide⟩, 0),
    (⟨(1, 1), by decide⟩, 0), (⟨(1, 2), by decide⟩, 0), (⟨(0, 0), by decide⟩, 2)]

/-- A circuit keeps the class of its cells. -/
theorem cellClass_localNext : ∀ s t : LocalCorner, localNext (some s) = some t →
    cellClass (localCell t) = cellClass (localCell s) := by
  set_option synthInstance.maxSize 1000 in decide +kernel

/-- The class of a cell that a circuit leaves to the right. -/
theorem cellClass_exit : ∀ (q : Path) (j i : ZMod 4),
    pathEdge q j = Sum.inr (Sum.inr i) → cellClass (cornerCell q j) = Sum.inl (i - 1) := by
  set_option synthInstance.maxSize 1000 in decide +kernel

/-- The class of a first corner on the right. -/
theorem cellClass_sideCorner : ∀ i : ZMod 4,
    cellClass (cornerCell (sideCorner i).1 (sideCorner i).2) = Sum.inl i := by
  decide +kernel

/-- The classes of the chosen corners. -/
theorem cellClass_innerCorner : ∀ r : Fin 6,
    cellClass (cornerCell (innerCorner r).1 (innerCorner r).2) = Sum.inr r := by
  decide +kernel

/-- A continued old circuit goes through all cells of its class. -/
theorem exists_localNext_side : ∀ (s : LocalCorner) (i : ZMod 4),
    cellClass (localCell s) = Sum.inl i →
      ∃ k : Fin 10, localNext^[k] (some (Sum.inr (sideCorner i))) = some s := by
  set_option synthInstance.maxSize 1000 in decide +kernel

/-- It leaves the piece at the next end. -/
theorem exists_localNext_exit : ∀ i : ZMod 4,
    ∃ k : Fin 10, localNext^[k] (some (Sum.inr (sideCorner i))) =
      some (Sum.inr (sideTarget (i + 1))) := by
  set_option synthInstance.maxSize 1000 in decide +kernel

/-- A circuit in an inner cell stays there. -/
theorem exists_localNext_inner : ∀ (s : LocalCorner) (r : Fin 6),
    cellClass (localCell s) = Sum.inr r →
      ∃ k : Fin 5, localNext^[k] (some (Sum.inr (innerCorner r))) = some s := by
  set_option synthInstance.maxSize 1000 in decide +kernel

/-- A local corner in the new code. -/
def placeCorner (p₀ : Fin m) : LocalCorner → Fin (m + 8) × ZMod 4
  | Sum.inl j => (oldPoint p₀, j)
  | Sum.inr s => (newPoint s.1, s.2)

/-- Local circuits are circuits of the new code. -/
theorem faceNext_placeCorner {s t : LocalCorner} (h : localNext (some s) = some t) :
    faceNext (edge p₀ edge₀) (placeCorner p₀ s) = placeCorner p₀ t := by
  rcases s with j | ⟨q, j⟩
  · obtain rfl := Option.some.inj h
    exact faceNext_extra j
  · simp only [localNext] at h
    rcases hq : pathEdge q j with t' | i | i <;> rw [hq] at h
    · obtain rfl := Option.some.inj h
      show faceNext (edge p₀ edge₀) (newPoint q, j) = _
      rw [faceNext, edge_inner hq]
      rfl
    · obtain rfl := Option.some.inj h
      exact faceNext_top hq
    · simp at h

/-- Several local steps are steps of the new code. -/
theorem iterate_placeCorner {s t : LocalCorner} {k : ℕ} (h : localNext^[k] (some s) = some t) :
    (faceNext (edge p₀ edge₀))^[k] (placeCorner p₀ s) = placeCorner p₀ t := by
  induction k generalizing t with
  | zero => exact congrArg (placeCorner p₀) (Option.some.inj h)
  | succ k ih =>
    rw [iterate_succ_apply'] at h ⊢
    rcases hk : localNext^[k] (some s) with _ | u
    · rw [hk] at h
      simp [localNext] at h
    · rw [hk] at h
      rw [ih hk, faceNext_placeCorner h]

/-- The old corner or inner cell of a new corner. -/
def circuitLabel (p₀ : Fin m) (d : Fin (m + 8) × ZMod 4) : Fin m × ZMod 4 ⊕ Fin 6 :=
  Sum.elim
    (fun p => if p = p₀ then Sum.map (Prod.mk p₀) id (cellClass (localCell (Sum.inl d.2)))
      else Sum.inl (p, -d.2))
    (fun q => Sum.map (Prod.mk p₀) id (cellClass (cornerCell q d.2))) (point.symm d.1)

/-- The label of a local corner. -/
theorem circuitLabel_placeCorner (s : LocalCorner) :
    circuitLabel p₀ (placeCorner p₀ s) = Sum.map (Prod.mk p₀) id (cellClass (localCell s)) := by
  rcases s with j | ⟨q, j⟩ <;> simp [circuitLabel, placeCorner, oldPoint, newPoint, localCell]

/-- The label of a corner at an old crossing. -/
theorem circuitLabel_old {p : Fin m} (hp : p ≠ p₀) (j : ZMod 4) :
    circuitLabel p₀ (oldPoint p, j) = Sum.inl (p, -j) := by
  simp [circuitLabel, oldPoint, hp]

/-- The label of a reflected corner. -/
theorem circuitLabel_reflectCorner (c : Fin m × ZMod 4) :
    circuitLabel p₀ (reflectCorner p₀ c) = Sum.inl c := by
  obtain ⟨p, k⟩ := c
  by_cases hp : p = p₀
  · subst hp
    rw [reflectCorner_point]
    refine (circuitLabel_placeCorner (Sum.inr (sideCorner k))).trans ?_
    rw [localCell, cellClass_sideCorner]
    rfl
  · rw [reflectCorner_old hp, circuitLabel_old hp, neg_neg]

/-- The representative of a label. -/
def labelCorner (p₀ : Fin m) : Fin m × ZMod 4 ⊕ Fin 6 → Fin (m + 8) × ZMod 4 :=
  Sum.elim (reflectCorner p₀) fun r => placeCorner p₀ (Sum.inr (innerCorner r))

/-- **Every corner follows the representative of its label.** -/
theorem exists_iterate_label (d : Fin (m + 8) × ZMod 4) :
    ∃ k, (faceNext (edge p₀ edge₀))^[k] (labelCorner p₀ (circuitLabel p₀ d)) = d := by
  have hlocal : ∀ s : LocalCorner, ∃ k, (faceNext (edge p₀ edge₀))^[k]
      (labelCorner p₀ (circuitLabel p₀ (placeCorner p₀ s))) = placeCorner p₀ s := fun s => by
    rw [circuitLabel_placeCorner]
    rcases hs : cellClass (localCell s) with i | r
    · obtain ⟨k, hk⟩ := exists_localNext_side s i hs
      refine ⟨k, ?_⟩
      rw [← iterate_placeCorner (edge₀ := edge₀) hk]
      simp [labelCorner, reflectCorner_point, placeCorner]
    · obtain ⟨k, hk⟩ := exists_localNext_inner s r hs
      exact ⟨k, iterate_placeCorner hk⟩
  obtain ⟨z, j⟩ := d
  rcases point_cases z with ⟨p, rfl⟩ | ⟨q, rfl⟩
  · by_cases hp : p = p₀
    · subst hp
      exact hlocal (Sum.inl j)
    · exact ⟨0, by simp [circuitLabel_old hp, labelCorner, reflectCorner_old hp]⟩
  · exact hlocal (Sum.inr (q, j))

/-- The reflection of the next old corner is followed by that of the corner. -/
theorem exists_iterate_reflectCorner (h : ∀ d, edge₀ (edge₀ d) = d) (c : Fin m × ZMod 4) :
    ∃ k, (faceNext (edge p₀ edge₀))^[k] (reflectCorner p₀ (faceNext edge₀ c)) =
      reflectCorner p₀ c := by
  by_cases hp : (faceNext edge₀ c).1 = p₀
  · obtain ⟨i, hi⟩ : ∃ i, edge₀ c = (p₀, i + 1) :=
      ⟨(edge₀ c).2 - 1, Prod.ext hp (sub_add_cancel _ _).symm⟩
    obtain ⟨k, hk⟩ := exists_localNext_exit i
    refine ⟨k + 1, ?_⟩
    rw [iterate_succ_apply', show faceNext edge₀ c = (p₀, i) by simp [faceNext, hi],
      show reflectCorner p₀ (p₀, i) = placeCorner p₀ (Sum.inr (sideCorner i)) from
        reflectCorner_point i,
      iterate_placeCorner hk,
      show placeCorner p₀ (Sum.inr (sideTarget (i + 1))) = reflectEnd p₀ (p₀, i + 1) from
        (reflectEnd_point _).symm,
      faceNext_reflectEnd, ← hi, h]
  · exact ⟨1, faceNext_reflectCorner h c hp⟩

/-- A property that passes along new circuits passes along old ones. -/
theorem iff_reflectCorner_faceNext (h : ∀ d, edge₀ (edge₀ d) = d)
    {R : Fin (m + 8) × ZMod 4 → Prop} (hface : ∀ d, R (faceNext (edge p₀ edge₀) d) ↔ R d)
    (c : Fin m × ZMod 4) :
    R (reflectCorner p₀ (faceNext edge₀ c)) ↔ R (reflectCorner p₀ c) := by
  have hiter : ∀ k d, R ((faceNext (edge p₀ edge₀))^[k] d) ↔ R d := fun k => by
    induction k with
    | zero => exact fun d => Iff.rfl
    | succ k ih => exact fun d => by rw [iterate_succ_apply', hface, ih]
  obtain ⟨k, hk⟩ := exists_iterate_reflectCorner (p₀ := p₀) h c
  rw [← hk, hiter]

/-- The old circuit of a label, or its inner cell. -/
def labelFace (edge₀ : Fin m × ZMod 4 → Fin m × ZMod 4) :
    Fin m × ZMod 4 ⊕ Fin 6 → Finset (Fin m × ZMod 4) ⊕ Fin 6 :=
  Sum.map (faceOf edge₀) id

/-- Along a new circuit the old circuit of the label stays. -/
theorem labelFace_faceNext (h : ∀ d, edge₀ (edge₀ d) = d) (d : Fin (m + 8) × ZMod 4) :
    labelFace edge₀ (circuitLabel p₀ (faceNext (edge p₀ edge₀) d)) =
      labelFace edge₀ (circuitLabel p₀ d) := by
  have hlocal : ∀ s t : LocalCorner, localNext (some s) = some t →
      labelFace edge₀ (circuitLabel p₀ (faceNext (edge p₀ edge₀) (placeCorner p₀ s))) =
        labelFace edge₀ (circuitLabel p₀ (placeCorner p₀ s)) := fun s t hst => by
    rw [faceNext_placeCorner hst, circuitLabel_placeCorner, circuitLabel_placeCorner,
      cellClass_localNext s t hst]
  rcases end_cases (p₀ := p₀) d with ⟨j, rfl⟩ | ⟨q, j, t, hq, rfl⟩ | ⟨q, j, i, hq, rfl⟩ | ⟨t, rfl⟩
  · exact hlocal (Sum.inl j) _ rfl
  · exact hlocal (Sum.inr (q, j)) (Sum.inr (t.1, t.2 - 1)) (by simp [localNext, hq])
  · exact hlocal (Sum.inr (q, j)) (Sum.inl (i - 1)) (by simp [localNext, hq])
  · rw [faceNext_reflectEnd, circuitLabel_reflectCorner]
    have e : circuitLabel p₀ (reflectEnd p₀ t) = Sum.inl (t.1, t.2 - 1) := by
      obtain ⟨p, k⟩ := t
      by_cases hp : p = p₀
      · subst hp
        rw [reflectEnd_point]
        refine (circuitLabel_placeCorner (Sum.inr (sideTarget k))).trans ?_
        rw [localCell, cellClass_exit (sideTarget k).1 (sideTarget k).2 k ((pathEdge_side _ _ k).2 rfl)]
        rfl
      · rw [reflectEnd_old hp, circuitLabel_old hp, neg_sub]
    rw [e]
    show Sum.inl _ = Sum.inl _
    refine congrArg Sum.inl (faceOf_eq_of_mem h ?_).symm
    exact (mem_faceOf_iff h).2 ⟨1, by simp [faceNext, h]⟩

/-- **Two corners are on one circuit exactly when their labels have one circuit.** -/
theorem faceOf_eq_iff_labelFace (h : ∀ d, edge₀ (edge₀ d) = d) (d d' : Fin (m + 8) × ZMod 4) :
    faceOf (edge p₀ edge₀) d = faceOf (edge p₀ edge₀) d' ↔
      labelFace edge₀ (circuitLabel p₀ d) = labelFace edge₀ (circuitLabel p₀ d') := by
  have hee := edge_edge (p₀ := p₀) h
  have hiter : ∀ k x, labelFace edge₀ (circuitLabel p₀ ((faceNext (edge p₀ edge₀))^[k] x)) =
      labelFace edge₀ (circuitLabel p₀ x) := fun k => by
    induction k with
    | zero => exact fun x => rfl
    | succ k ih => exact fun x => by rw [iterate_succ_apply', labelFace_faceNext h, ih]
  have hrep : ∀ x, faceOf (edge p₀ edge₀) x =
      faceOf (edge p₀ edge₀) (labelCorner p₀ (circuitLabel p₀ x)) := fun x =>
    faceOf_eq_of_mem hee ((mem_faceOf_iff hee).2 (exists_iterate_label x))
  refine ⟨fun e => ?_, fun e => ?_⟩
  · obtain ⟨k, hk⟩ := (mem_faceOf_iff hee).1 (show d' ∈ faceOf (edge p₀ edge₀) d from
      e ▸ mem_faceOf_self hee d')
    rw [← hk, hiter]
  · rw [hrep d, hrep d']
    rcases hd : circuitLabel p₀ d with c | r <;> rcases hd' : circuitLabel p₀ d' with c' | r' <;>
      rw [hd, hd'] at e <;> simp [labelFace] at e
    · obtain ⟨k, hk⟩ := (mem_faceOf_iff h).1 (show c' ∈ faceOf edge₀ c from
        e ▸ mem_faceOf_self h c')
      rw [← hk]
      clear hk e hd'
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [iterate_succ_apply', ih]
        obtain ⟨n, hn⟩ :=
          exists_iterate_reflectCorner (p₀ := p₀) h ((faceNext edge₀)^[k] c)
        exact faceOf_eq_of_mem hee ((mem_faceOf_iff hee).2 ⟨n, hn⟩)
    · rw [e]

/-- A marked corner is one with a marked label. -/
theorem mem_marked_iff_label (h : IsLoopCode p₀ edge₀ low₀ P₀) (d : Fin (m + 8) × ZMod 4) :
    d ∈ marked p₀ P₀ ↔ ∃ c ∈ P₀, circuitLabel p₀ d = Sum.inl c := by
  have hiter : ∀ k x, (faceNext (edge p₀ edge₀))^[k] x ∈ marked p₀ P₀ ↔ x ∈ marked p₀ P₀ :=
    fun k x => iterate_mem_iff (faceNext_mem_marked h.base_mem h.edge_edge h.faceNext_mem) k x
  obtain ⟨k, hk⟩ := exists_iterate_label (p₀ := p₀) (edge₀ := edge₀) d
  conv_lhs => rw [← hk, hiter]
  rcases circuitLabel p₀ d with c | r
  · simp [labelCorner, mem_marked_reflectCorner h.base_mem]
  · have key : ∀ r, ¬IsOuterCell (cornerCell (innerCorner r).1 (innerCorner r).2) ∧
        (cornerCell (innerCorner r).1 (innerCorner r).2).2 ≠ 3 := by decide +kernel
    simp [labelCorner, placeCorner, mem_marked_new, IsMarkedCell, key r]

/-- Images under maps with the same fibres have the same size. -/
theorem card_image_eq_of_iff {α β γ : Type*} [DecidableEq β] [DecidableEq γ] (S : Finset α)
    (f : α → β) (f' : α → γ) (h : ∀ x y, f x = f y ↔ f' x = f' y) :
    (S.image f).card = (S.image f').card := by
  set T := S.image fun x => (f x, f' x)
  have hfst : Set.InjOn (Prod.fst : β × γ → β) T := fun a ha b hb e => by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hb
    exact Prod.ext e ((h x y).1 e)
  have hsnd : Set.InjOn (Prod.snd : β × γ → γ) T := fun a ha b hb e => by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hb
    exact Prod.ext ((h x y).2 e) e
  calc (S.image f).card = (T.image Prod.fst).card := by rw [Finset.image_image]; rfl
    _ = T.card := Finset.card_image_of_injOn hfst
    _ = (T.image Prod.snd).card := (Finset.card_image_of_injOn hsnd).symm
    _ = (S.image f').card := by rw [Finset.image_image]; rfl

/-- **The faces of the new code: the old ones and six in the piece.** -/
theorem card_faces (h : IsLoopCode p₀ edge₀ low₀ P₀) :
    (faces (edge p₀ edge₀) (marked p₀ P₀)).card = (faces edge₀ P₀).card + 6 := by
  rw [faces, card_image_eq_of_iff _ _ (fun d => labelFace edge₀ (circuitLabel p₀ d))
    (faceOf_eq_iff_labelFace h.edge_edge),
    show (faces edge₀ P₀).card + 6 =
      ((faces edge₀ P₀).disjSum (Finset.univ : Finset (Fin 6))).card by simp]
  refine congrArg Finset.card (Finset.ext fun x => ?_)
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_marked_iff_label h, not_exists, not_and]
  constructor
  · rintro ⟨d, hd, rfl⟩
    rcases hl : circuitLabel p₀ d with c | r
    · exact Finset.inl_mem_disjSum.2 (Finset.mem_image.2
        ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hc => hd c hc hl⟩, rfl⟩)
    · exact Finset.inr_mem_disjSum.2 (Finset.mem_univ r)
  · intro hx
    rcases x with F | r
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 (Finset.inl_mem_disjSum.1 hx)
      refine ⟨reflectCorner p₀ c, fun c' hc' e => ?_, by simp [circuitLabel_reflectCorner, labelFace]⟩
      rw [circuitLabel_reflectCorner] at e
      obtain rfl := Sum.inl_injective e
      exact (Finset.mem_filter.1 hc).2 hc'
    · refine ⟨placeCorner p₀ (Sum.inr (innerCorner r)), fun c' _ => ?_, ?_⟩ <;>
        simp [circuitLabel_placeCorner, localCell, cellClass_innerCorner, labelFace]

/-- **The marked circuits are the reflections of the old ones.** -/
theorem card_marked_faces (h : IsLoopCode p₀ edge₀ low₀ P₀) :
    ((marked p₀ P₀).image (faceOf (edge p₀ edge₀))).card = (P₀.image (faceOf edge₀)).card := by
  rw [card_image_eq_of_iff _ _ (fun d => labelFace edge₀ (circuitLabel p₀ d))
    (faceOf_eq_iff_labelFace h.edge_edge),
    ← Finset.card_image_of_injective (P₀.image (faceOf edge₀))
      (Sum.inl_injective (β := Fin 6))]
  refine congrArg Finset.card (Finset.ext fun x => ?_)
  simp only [Finset.mem_image, mem_marked_iff_label h]
  constructor
  · rintro ⟨d, ⟨c, hc, e⟩, rfl⟩
    exact ⟨_, ⟨c, hc, rfl⟩, by rw [e]; rfl⟩
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨reflectCorner p₀ c, ⟨c, hc, circuitLabel_reflectCorner c⟩,
      by simp [circuitLabel_reflectCorner, labelFace]⟩

end FloerTheory.DiagonalPiece
