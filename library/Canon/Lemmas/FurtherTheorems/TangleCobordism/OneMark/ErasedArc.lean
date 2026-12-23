import Canon.Lemmas.FurtherTheorems.TangleCobordism.Marks.Erased
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Matching

/-!
# The tensor factors when a mark is erased

A mark on the link of a frame is erased, next to another one with no crossing between them.  The
tensor factors of the complex remain, but for the arc between the two marks.  If this arc does not
close a component without crossings, the arcs that do so remain.

## Main results

* `FurtherTheorems.TangleCobordism.ErasesMark.exists_ends_eq`: the factors that remain.
* `FurtherTheorems.TangleCobordism.ErasesMark.isClosingArc_iff`: the arcs that close components.
-/

noncomputable section

open KhovanovRozansky

namespace FurtherTheorems.TangleCobordism

/-- Rotation raises every number by one, but the last one becomes zero. -/
theorem val_finRotate {k : ℕ} (r : Fin k) :
    (finRotate k r : ℕ) = if (r : ℕ) + 1 = k then 0 else (r : ℕ) + 1 := by
  obtain _ | k := k
  · exact r.elim0
  · simp only [coe_finRotate, Fin.ext_iff, Fin.val_last, add_left_inj]

section Loops

variable {X : Σ P : Diagram.PD, P.Orientation} {K : Knot.Frame X} {ι : Type*} [Finite ι]

/-- The marks next to the crossings do not lie on components without crossings. -/
theorem markLocation_markAt_ne (M : PlacedMarks (framePlacement K) ι) (d : X.1.Dart)
    (l : Fin X.1.loops) :
    M.linkMarking.markLocation (M.linkMarking.markAt d) ≠ .inr l := by
  intro hl
  rw [M.markLocation_eq_inr_iff] at hl
  have key : (dartPoint K (.inl d)).1 = K.loop l := by
    rcases hd : X.2.out d with _ | _
    · obtain ⟨δ, -, h1, -⟩ := (M.linkIndex_markAt_eq_iff_of_not_out hd).1 rfl
      exact (congrArg Sigma.fst h1).symm.trans hl
    · obtain ⟨δ, -, h1, -⟩ := (M.linkIndex_markAt_eq_iff_of_out hd).1 rfl
      exact (congrArg Sigma.fst h1).trans hl
  have h1 : K.comp d = K.loop l := key
  exact (K.loop l).2 _ (h1 ▸ K.isMarking.apply_mem_crossings d)

/-- A mark on a component without crossings is one of the numbered marks there. -/
theorem exists_loopMark_eq {m : LinkMarking X} {z : m.MarkVar} {l : Fin X.1.loops}
    (h : m.markLocation z = .inr l) : ∃ r, z = m.loopMark _ l r := by
  rcases z with p | ⟨⟨d | p, hd⟩, r⟩ | ⟨l', r⟩
  · exact isEmptyElim p
  · cases h
  · exact (IsEmpty.false (α := Fin 0 ⊕ Fin 0) p).elim
  · obtain rfl := Sum.inr.inj h
    exact ⟨r, rfl⟩

/-- The places of the marks on a component without crossings grow with their numbers. -/
theorem pos_loopMark_lt_iff (M : PlacedMarks (framePlacement K) ι) {l : Fin X.1.loops}
    {r s : Fin (M.linkMarking.loopMarks l)} :
    M.places.pos (M.linkIndex (M.linkMarking.loopMark _ l r)) <
      M.places.pos (M.linkIndex (M.linkMarking.loopMark _ l s)) ↔ (r : ℕ) < s :=
  (M.places.strictMono_loopEquiv l).lt_iff_lt

/-- An arc closes a component without crossings if it does not lead to a later place there. -/
theorem isClosingArc_iff_not_lt (M : PlacedMarks (framePlacement K) ι)
    {a : Fin M.linkMarking.linkArcs.length} : M.linkMarking.IsClosingArc a ↔
      (∃ l, M.linkMarking.markLocation (M.linkMarking.linkArcs.get a).1 = .inr l) ∧
        ¬ M.places.pos (M.linkIndex (M.linkMarking.linkArcs.get a).1) <
          M.places.pos (M.linkIndex (M.linkMarking.linkArcs.get a).2) := by
  constructor
  · rintro ⟨l, r, s, h₁, h₂, h₃⟩
    rw [h₃]
    refine ⟨⟨l, rfl⟩, ?_⟩
    rw [pos_loopMark_lt_iff, h₁]
    exact Nat.not_lt_zero _
  · rintro ⟨⟨l, hl⟩, h⟩
    obtain ⟨r, hr⟩ := exists_loopMark_eq hl
    have e : (M.linkMarking.linkArcs.get a).2 = M.linkMarking.loopMark _ l (finRotate _ r) :=
      eq_of_mem_linkArcs_left M (List.get_mem M.linkMarking.linkArcs a)
        (hr ▸ (mem_arcs_iff _ _).2 (.inr ⟨l, r, rfl⟩))
    rw [hr, e, pos_loopMark_lt_iff, val_finRotate] at h
    split_ifs at h with h'
    · exact ⟨l, _, r, (val_finRotate r).trans (if_pos h'), h', Prod.ext hr e⟩
    · exact absurd (Nat.lt_succ_self _) h

/-- No mark lies between the ends of an arc: the others come before both or after both. -/
theorem pos_lt_iff_of_mem_linkArcs (M : PlacedMarks (framePlacement K) ι)
    {u v z : M.linkMarking.MarkVar} (h : (u, v) ∈ M.linkMarking.linkArcs) {l : Fin X.1.loops}
    (hu : M.linkMarking.markLocation u = .inr l) (hz : M.linkMarking.markLocation z = .inr l)
    (huv : M.places.pos (M.linkIndex u) < M.places.pos (M.linkIndex v)) :
    (z ≠ v → (M.places.pos (M.linkIndex v) < M.places.pos (M.linkIndex z) ↔
      M.places.pos (M.linkIndex u) < M.places.pos (M.linkIndex z))) ∧
    (z ≠ u → (M.places.pos (M.linkIndex z) < M.places.pos (M.linkIndex u) ↔
      M.places.pos (M.linkIndex z) < M.places.pos (M.linkIndex v))) := by
  obtain ⟨r, rfl⟩ := exists_loopMark_eq hu
  obtain ⟨s, rfl⟩ := exists_loopMark_eq hz
  obtain rfl := eq_of_mem_linkArcs_left M h ((mem_arcs_iff _ _).2 (.inr ⟨l, r, rfl⟩))
  have key : ∀ {s t : Fin (M.linkMarking.loopMarks l)},
      M.linkMarking.loopMark (linkOrientation X.1 X.2) l s ≠ M.linkMarking.loopMark _ l t →
        (s : ℕ) ≠ t := fun h e => h (congrArg _ (Fin.ext e))
  simp only [pos_loopMark_lt_iff] at huv ⊢
  rw [val_finRotate] at huv ⊢
  split_ifs at huv ⊢ with h'
  · omega
  · refine ⟨fun h₁ => ?_, fun h₁ => ?_⟩ <;> replace h₁ := key h₁
    · rw [val_finRotate, if_neg h'] at h₁
      omega
    · omega

/-- The factors next to a mark on a component without crossings are arcs. -/
theorem exists_arc_of_mem_ends (M : PlacedMarks (framePlacement K) ι)
    {y : M.linkMarking.MarkVar} {l : Fin X.1.loops} (hl : M.linkMarking.markLocation y = .inr l)
    {r : M.linkMarking.Position} (hr : y ∈ M.linkMarking.ends r) : ∃ a, r = .inr (.inl a) ∧
      (y = (M.linkMarking.linkArcs.get a).1 ∨ y = (M.linkMarking.linkArcs.get a).2) := by
  rcases r with d | a | q
  · obtain ⟨d', rfl⟩ : ∃ d', y = M.linkMarking.markAt d' := by
      simp only [LinkMarking.ends, complex.crossingMarks, List.mem_cons, List.not_mem_nil,
        or_false] at hr
      rcases hr with e | e | e | e <;> exact ⟨_, e⟩
    exact absurd hl (markLocation_markAt_ne M d' l)
  · exact ⟨a, rfl, by simpa [LinkMarking.ends] using hr⟩
  · exact absurd hr List.not_mem_nil

/-- The mark at the end of an arc that closes a component without crossings lies on another arc,
which does not close a component. -/
theorem exists_other_arc (M : PlacedMarks (framePlacement K) ι) {y : M.linkMarking.MarkVar}
    {i : Fin M.linkMarking.linkArcs.length}
    (hy : y = (M.linkMarking.linkArcs.get i).1 ∨ y = (M.linkMarking.linkArcs.get i).2)
    (hi : (M.linkMarking.linkArcs.get i).1 ≠ (M.linkMarking.linkArcs.get i).2)
    (hc : M.linkMarking.IsClosingArc i) : ∃ j,
      (y = (M.linkMarking.linkArcs.get j).1 ∨ y = (M.linkMarking.linkArcs.get j).2) ∧
      (M.linkMarking.linkArcs.get j).1 ≠ (M.linkMarking.linkArcs.get j).2 ∧
      ¬ M.linkMarking.IsClosingArc j ∧
      ∀ r, y ∈ M.linkMarking.ends r → r = .inr (.inl i) ∨ r = .inr (.inl j) := by
  have hn := List.nodup_iff_injective_get.1
    (nodup_map_fst_arcs M.linkMarking (linkOrientation X.1 X.2)).of_map
  have h₁ : ∀ {a b : Fin M.linkMarking.linkArcs.length},
      (M.linkMarking.linkArcs.get a).1 = (M.linkMarking.linkArcs.get b).1 → a = b := fun {a b} e =>
    hn (Prod.ext e (eq_of_mem_linkArcs_left M (List.get_mem M.linkMarking.linkArcs a)
      (e ▸ List.get_mem M.linkMarking.linkArcs b)))
  have h₂ : ∀ {a b : Fin M.linkMarking.linkArcs.length},
      (M.linkMarking.linkArcs.get a).2 = (M.linkMarking.linkArcs.get b).2 → a = b := fun {a b} e =>
    hn (Prod.ext (eq_of_mem_linkArcs_right M (List.get_mem M.linkMarking.linkArcs a)
      (e ▸ List.get_mem M.linkMarking.linkArcs b)) e)
  obtain ⟨l, f, f', h₃, h₄, h₅⟩ := hc
  have h₆ : (f' : ℕ) ≠ f := fun e => hi (by rw [h₅, Fin.ext e])
  have key : ∀ {l'} {s : Fin (M.linkMarking.loopMarks l)} {t : Fin (M.linkMarking.loopMarks l')},
      M.linkMarking.loopMark (linkOrientation X.1 X.2) l s = M.linkMarking.loopMark _ l' t →
        M.linkMarking.loopMarks l = M.linkMarking.loopMarks l' ∧ (s : ℕ) = t := fun e => by
    cases e
    exact ⟨rfl, rfl⟩
  rcases hy with rfl | rfl
  · obtain ⟨j, hj⟩ := List.get_of_mem
      ((mem_arcs_iff M.linkMarking _).2 (.inr ⟨l, (finRotate _).symm f', rfl⟩))
    rw [Equiv.apply_symm_apply] at hj
    have hj' : (M.linkMarking.linkArcs.get j).2 = (M.linkMarking.linkArcs.get i).1 := by
      rw [h₅]
      exact congrArg Prod.snd hj
    refine ⟨j, .inr hj'.symm, fun e => ?_, ?_, fun r hr => ?_⟩
    · obtain rfl := h₁ (e.trans hj')
      exact hi hj'.symm
    · rintro ⟨l', g, g', h₇, h₈, h₉⟩
      have e := key ((congrArg Prod.fst h₅).symm.trans (hj'.symm.trans (congrArg Prod.snd h₉)))
      omega
    · obtain ⟨a, rfl, ha | ha⟩ := exists_arc_of_mem_ends M (l := l) (by rw [h₅]; rfl) hr
      · exact .inl (by rw [h₁ ha])
      · exact .inr (by rw [h₂ (hj'.trans ha)])
  · obtain ⟨j, hj⟩ := List.get_of_mem ((mem_arcs_iff M.linkMarking _).2 (.inr ⟨l, f, rfl⟩))
    have hj' : (M.linkMarking.linkArcs.get j).1 = (M.linkMarking.linkArcs.get i).2 := by
      rw [h₅]
      exact congrArg Prod.fst hj
    refine ⟨j, .inl hj'.symm, fun e => ?_, ?_, fun r hr => ?_⟩
    · obtain rfl := h₂ (e.symm.trans hj')
      exact hi hj'
    · rintro ⟨l', g, g', h₇, h₈, h₉⟩
      have e := key ((congrArg Prod.snd h₅).symm.trans (hj'.symm.trans (congrArg Prod.fst h₉)))
      omega
    · obtain ⟨a, rfl, ha | ha⟩ := exists_arc_of_mem_ends M (l := l) (by rw [h₅]; rfl) hr
      · exact .inr (by rw [h₁ (hj'.trans ha)])
      · exact .inl (by rw [h₂ ha])

end Loops

namespace ErasesMark

variable {X : Σ P : Diagram.PD, P.Orientation} {K : Knot.Frame X} {ι ι' : Type*} [Finite ι]
  [Finite ι'] {M : PlacedMarks (framePlacement K) ι} {M' : PlacedMarks (framePlacement K) ι'}
  {ρ : M.linkMarking.MarkVar → M'.linkMarking.MarkVar} {x y : M.linkMarking.MarkVar}
  (h : ErasesMark M M' ρ x y)
include h

/-- The marks next to a crossing. -/
theorem ends_crossing (c : X.1.Crossing) :
    M'.linkMarking.ends (.inl c) = (M.linkMarking.ends (.inl c)).map ρ := by
  have e : ∀ k, M'.linkMarking.nearMark (linkOrientation X.1 X.2) (Sum.inl (c, k)) =
      ρ (M.linkMarking.nearMark (linkOrientation X.1 X.2) (Sum.inl (c, k))) :=
    fun k => (h.apply_markAt (c, k)).symm
  simp [LinkMarking.ends, complex.crossingMarks, e]

/-- The other marks keep their places. -/
theorem pos_apply {z : M.linkMarking.MarkVar} (hz : z ≠ y) :
    M'.places.pos (M'.linkIndex (ρ z)) = M.places.pos (M.linkIndex z) :=
  ((M'.isAt_places _).unique (h.mark_apply z hz ▸ M.isAt_places _)).2

variable {i : Fin M.linkMarking.linkArcs.length}
  (hi : (M.linkMarking.linkArcs.get i).1 ≠ (M.linkMarking.linkArcs.get i).2)
  (hρ : ρ (M.linkMarking.linkArcs.get i).1 = ρ (M.linkMarking.linkArcs.get i).2)
include hi hρ

/-- The other arcs remain. -/
theorem exists_ends_eq {a : Fin M.linkMarking.linkArcs.length} (ha : a ≠ i) :
    ∃ a', M'.linkMarking.ends (.inr (.inl a')) = (M.linkMarking.ends (.inr (.inl a))).map ρ := by
  have hn := List.nodup_iff_injective_get.1
    (nodup_map_fst_arcs M.linkMarking (linkOrientation X.1 X.2)).of_map
  obtain ⟨a', ha'⟩ := List.get_of_mem ((h.mem_linkArcs_iff (List.get_mem _ i) hi hρ).2
    ⟨_, List.get_mem _ a, fun e => ha (hn e), rfl⟩)
  refine ⟨a', ?_⟩
  show [(M'.linkMarking.linkArcs.get a').1, (M'.linkMarking.linkArcs.get a').2] = _
  rw [ha']
  rfl

/-- Different factors remain different. -/
theorem eq_of_map_ends_eq (hM : ∀ l, 0 < M.linkMarking.loopMarks l) {r r' : M.linkMarking.Position}
    (hr : r ≠ .inr (.inl i)) (hr' : r' ≠ .inr (.inl i))
    (e : (M.linkMarking.ends r).map ρ = (M.linkMarking.ends r').map ρ) : r = r' := by
  rcases r with c | a | q <;> rcases r' with c' | a' | q'
  · rw [← h.ends_crossing, ← h.ends_crossing] at e
    exact congrArg Sum.inl (Sum.inl.inj (ends_injOn M'.linkMarking e (by simp [LinkMarking.ends])))
  · simpa [LinkMarking.ends] using congrArg List.length e
  · simpa [LinkMarking.ends] using congrArg List.length e
  · simpa [LinkMarking.ends] using congrArg List.length e
  · have hn := List.nodup_iff_injective_get.1
      (nodup_map_fst_arcs M.linkMarking (linkOrientation X.1 X.2)).of_map
    exact congrArg _ (congrArg _ (hn (h.eq_of_apply_fst_eq (List.get_mem _ i) hi hρ
      (List.get_mem _ a) (List.get_mem _ a') (fun e => hr (congrArg _ (congrArg _ (hn e))))
      (fun e => hr' (congrArg _ (congrArg _ (hn e)))) (List.head_eq_of_cons_eq e))))
  · simpa [LinkMarking.ends] using congrArg List.length e
  · simpa [LinkMarking.ends] using congrArg List.length e
  · simpa [LinkMarking.ends] using congrArg List.length e
  · exact (LinkMarking.isEmpty_marklessLoops hM).elim q

/-- If an arc that does not close a component is erased, those that close components remain. -/
theorem isClosingArc_iff (hc : ¬ M.linkMarking.IsClosingArc i)
    {a : Fin M.linkMarking.linkArcs.length} (ha : a ≠ i)
    {a' : Fin M'.linkMarking.linkArcs.length}
    (e : M'.linkMarking.ends (.inr (.inl a')) = (M.linkMarking.ends (.inr (.inl a))).map ρ) :
    M.linkMarking.IsClosingArc a ↔ M'.linkMarking.IsClosingArc a' := by
  have e₁ : (M'.linkMarking.linkArcs.get a').1 = ρ (M.linkMarking.linkArcs.get a).1 :=
    List.head_eq_of_cons_eq e
  have e₂ : (M'.linkMarking.linkArcs.get a').2 = ρ (M.linkMarking.linkArcs.get a).2 :=
    List.head_eq_of_cons_eq (List.tail_eq_of_cons_eq e)
  have hn := List.nodup_iff_injective_get.1
    (nodup_map_fst_arcs M.linkMarking (linkOrientation X.1 X.2)).of_map
  have ha' := hn.ne ha
  have hm := List.get_mem M.linkMarking.linkArcs a
  have hm' := List.get_mem M.linkMarking.linkArcs i
  rw [isClosingArc_iff_not_lt] at hc ⊢
  rw [isClosingArc_iff_not_lt, e₁, e₂]
  simp only [h.markLocation_apply]
  refine and_congr_right fun ⟨l, hl⟩ => not_congr ?_
  generalize M.linkMarking.linkArcs.get a = q, M.linkMarking.linkArcs.get i = p at *
  obtain ⟨u, v⟩ := q
  obtain ⟨p, p'⟩ := p
  have hv' := (markLocation_eq_of_mem_linkArcs M hm).trans hl
  by_cases hu : u = y <;> by_cases hv : v = y
  · subst hu
    subst hv
    rcases h.eq_or_eq hi hρ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [absurd (eq_of_mem_linkArcs_right M hm' hm) hi,
      absurd (eq_of_mem_linkArcs_left M hm' hm) hi.symm]
  · subst hu
    rw [h.apply_eq, h.pos_apply h.ne, h.pos_apply hv]
    rcases h.eq_or_eq hi hρ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hp := (markLocation_eq_of_mem_linkArcs M hm').symm.trans hl
      exact (pos_lt_iff_of_mem_linkArcs M hm' hp hv' (by_contra fun h₁ => hc ⟨⟨l, hp⟩, h₁⟩)).1 hv
    · exact absurd (congrArg _ (eq_of_mem_linkArcs_left M hm hm')) ha'
  · subst hv
    rw [h.apply_eq, h.pos_apply h.ne, h.pos_apply hu]
    rcases h.eq_or_eq hi hρ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (congrArg (·, _) (eq_of_mem_linkArcs_right M hm hm')) ha'
    · exact (pos_lt_iff_of_mem_linkArcs M hm' hv' hl (by_contra fun h₁ => hc ⟨⟨l, hv'⟩, h₁⟩)).2 hu
  · rw [h.pos_apply hu, h.pos_apply hv]

end ErasesMark

end FurtherTheorems.TangleCobordism
