/-
The code of the drawn closure of a braid word.
-/
import Canon.Lemmas.Braid.ClosureDiagram.Arcs
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidDrawing
import Canon.Lemmas.LinkPoly.FoamEvaluation.CodeArcs

/-!
# The drawn closure of a braid word has the closure diagram as its code

The drawn diagram `GlFoam.BraidDrawing.diagram w` is coded by `Braid.closureDiagram w` with the
orientation `Braid.closureOrientation w`: seen with both strands pointing up, the lower left end
of the crossing of a letter is its dart `1`, above on the right in the braid.

## Main results

* `GlFoam.BraidDrawing.diagram_isCodedBy`: the statement.
* `GlFoam.BraidDrawing.colour_diagram`: the diagram is uncoloured.
-/

namespace GlFoam

namespace BraidDrawing

variable {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The drawn closure of a braid word is uncoloured. -/
theorem colour_diagram (e : Fin (diagram w).numEdges) : (diagram w).colour e = 1 := rfl

/-- The segment of the index `j` at the position `p`, as a segment of the diagram. -/
def seg (j : Fin (turn w)) (p : Fin m) : Fin (diagram w).numEdges := finProdFinEquiv (j, p)

/-- The segments are those of the indices and positions. -/
theorem exists_seg (e : Fin (diagram w).numEdges) : ∃ j p, seg w j p = e :=
  ⟨(finProdFinEquiv.symm e).1, (finProdFinEquiv.symm e).2, finProdFinEquiv.apply_symm_apply e⟩

/-- Different indices or positions are different segments. -/
theorem seg_inj {j j' : Fin (turn w)} {p p' : Fin m} (h : seg w j p = seg w j' p') :
    j = j' ∧ p = p' :=
  Prod.ext_iff.1 (finProdFinEquiv.injective h)

/-- What follows a segment. -/
theorem follows_seg_iff {j : Fin (turn w)} {p : Fin m} {e : Fin (diagram w).numEdges} :
    (diagram w).Follows (seg w j p) e ↔ e = seg w (next w j) (shift w j p) := by
  obtain ⟨j', p', rfl⟩ := exists_seg w e
  simp only [DrawnDiagram.Follows, diagram, seg, Equiv.symm_apply_apply, tail_eq_head_iff, succ,
    finProdFinEquiv.injective.eq_iff]

/-- The crossing of a letter is positive exactly for a generator. -/
theorem isPositive_iff (c : Fin w.length) :
    (diagram w).IsPositive c ↔ (w.get c).2 = true := by
  simp only [DrawnDiagram.IsPositive, diagram, Equiv.symm_apply_apply, (crosses w c).1]
  cases (w.get c).2 <;> norm_num

/-- Seen pointing up, the strand from the lower left comes from the right in the braid. -/
theorem leftStrand_eq (c : Fin w.length) :
    (diagram w).leftStrand c = finProdFinEquiv (fromRight w c) := by
  unfold DrawnDiagram.leftStrand
  by_cases h : (w.get c).2 = true
  · rw [if_pos ((isPositive_iff w c).2 h)]
    show finProdFinEquiv (over w c) = _
    rw [over, if_pos h]
  · rw [if_neg fun h' => h ((isPositive_iff w c).1 h')]
    show finProdFinEquiv (under w c) = _
    rw [under, if_neg h]

/-- Seen pointing up, the strand from the lower right comes from the left in the braid. -/
theorem rightStrand_eq (c : Fin w.length) :
    (diagram w).rightStrand c = finProdFinEquiv (fromLeft w c) := by
  unfold DrawnDiagram.rightStrand
  by_cases h : (w.get c).2 = true
  · rw [if_pos ((isPositive_iff w c).2 h)]
    show finProdFinEquiv (under w c) = _
    rw [under, if_pos h]
  · rw [if_neg fun h' => h ((isPositive_iff w c).1 h')]
    show finProdFinEquiv (over w c) = _
    rw [over, if_neg h]

/-- A segment takes part in no crossing exactly when no letter touches it in its row. -/
theorem isPlain_seg_iff (j : Fin (turn w)) (p : Fin m) :
    (diagram w).IsPlain (seg w j p) ↔
      ∀ c : Fin w.length, j.1 = 2 * c.1 → ¬ Braid.Touches w p.1 c := by
  rw [DrawnDiagram.isPlain_iff]
  constructor
  · intro h c hj ht
    rcases (eq_crossing_iff w c (j, p)).2 ⟨hj, ht⟩ with he | he
    · exact h (.inr c) ((rightStrand_eq w c).trans (congrArg _ he.symm))
    · exact h (.inl c) ((leftStrand_eq w c).trans (congrArg _ he.symm))
  · rintro h (c | c) he <;> simp only [Sum.elim_inl, Sum.elim_inr] at he
    · replace he := (leftStrand_eq w c).symm.trans he
      obtain ⟨h1, h2⟩ := (eq_crossing_iff w c (j, p)).1
        (.inr (finProdFinEquiv.injective he).symm)
      exact h c h1 h2
    · replace he := (rightStrand_eq w c).symm.trans he
      obtain ⟨h1, h2⟩ := (eq_crossing_iff w c (j, p)).1
        (.inl (finProdFinEquiv.injective he).symm)
      exact h c h1 h2

/-- A plain segment keeps its position. -/
theorem shift_of_isPlain {j : Fin (turn w)} {p : Fin m} (h : (diagram w).IsPlain (seg w j p)) :
    shift w j p = p := by
  rcases shift_eq w j.1 p with ⟨c, hc, hp⟩ | ⟨hp, -⟩
  · exact absurd (hp.imp And.left And.left) ((isPlain_seg_iff w j p).1 h c hc)
  · exact hp

/-- A plain segment is followed by the segment of the next index at its position. -/
theorem follows_of_isPlain {j : Fin (turn w)} {p : Fin m} (h : (diagram w).IsPlain (seg w j p)) :
    (diagram w).Follows (seg w j p) (seg w (next w j) p) := by
  rw [follows_seg_iff, shift_of_isPlain w h]

/-- The step along plain segments. -/
def plainStep (x y : Fin (diagram w).numEdges) : Prop :=
  (diagram w).IsPlain x ∧ (diagram w).Follows x y

/-- Along a position that no letter touches between two indices the segments are plain. -/
theorem plain_run (p : Fin m) (a : ℕ) : ∀ b, a ≤ b → ∀ hb : b < turn w,
    (∀ c : Fin w.length, a ≤ 2 * c.1 → 2 * c.1 < b → ¬ Braid.Touches w p.1 c) →
    ∀ ha : a < turn w,
      Relation.ReflTransGen (plainStep w) (seg w ⟨a, ha⟩ p) (seg w ⟨b, hb⟩ p) := by
  intro b
  induction b with
  | zero =>
    intro hab _ _ _
    obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab
    exact .refl
  | succ b ih =>
    intro hab hb hc ha
    rcases Nat.lt_or_ge b a with hlt | hge
    · obtain rfl : a = b + 1 := Nat.le_antisymm hab (Nat.succ_le_of_lt hlt)
      exact .refl
    have hb' : b < 2 * w.length + 4 := by simp only [turn] at hb; exact Nat.lt_of_succ_lt_succ hb
    refine (ih hge (by simp only [turn]; exact Nat.lt_succ_of_le hb'.le)
      (fun c h1 h2 => hc c h1 (Nat.lt_succ_of_le h2.le)) ha).tail ?_
    have hp : (diagram w).IsPlain (seg w ⟨b, by simp only [turn]; exact Nat.lt_succ_of_le hb'.le⟩ p)
        :=
      (isPlain_seg_iff w _ _).2 fun c he => by
        simp only at he
        exact hc c (hge.trans he.le) (Nat.lt_succ_of_le he.ge)
    refine ⟨hp, ?_⟩
    have he : next w ⟨b, by simp only [turn]; exact Nat.lt_succ_of_le hb'.le⟩ = ⟨b + 1, hb⟩ :=
        Fin.ext (next_val w hb')
    exact he ▸ follows_of_isPlain w hp

/-- The last index is followed by the first. -/
theorem plain_wrap (p : Fin m) :
  plainStep w (seg w ⟨2 * w.length + 4, by simp only [turn]; omega⟩ p)
    (seg w ⟨0, by simp only [turn]; omega⟩ p) := by
  have hp : (diagram w).IsPlain (seg w ⟨2 * w.length + 4, by simp only [turn]; omega⟩ p) :=
    (isPlain_seg_iff w _ _).2 fun c he => absurd he (by have := c.isLt; simp only; omega)
  refine ⟨hp, ?_⟩
  have he : next w ⟨2 * w.length + 4, by simp only [turn]; exact Nat.lt_of_succ_le le_rfl⟩ =
      ⟨0, by simp only [turn]; exact Nat.succ_pos _⟩ := Fin.ext (next_last w rfl)
  exact he ▸ follows_of_isPlain w hp

/-- An arc leads from the segment of a crossing that ends at a position to the segment of the
cyclically next crossing that starts there. -/
theorem arcTo_next {c c' : Fin w.length} {p q : Fin m}
    (hq : shift w (2 * c.1) p = q) (h : Braid.IsCyclicNext (Braid.Touches w q.1) c c') :
    (diagram w).ArcTo (seg w ⟨2 * c.1, by have := c.isLt; simp only [turn]; omega⟩ p)
      (seg w ⟨2 * c'.1, by have := c'.isLt; simp only [turn]; omega⟩ q) := by
  have hc := c.isLt
  have hc' := c'.isLt
  refine ⟨fun hp => (isPlain_seg_iff w _ _).1 hp c' rfl h.1,
    seg w ⟨2 * c.1 + 1, by simp only [turn]; omega⟩ q, (follows_seg_iff w).2 ?_, ?_⟩
  · show _ = seg w (next w _) (shift w (2 * c.1) p)
    rw [hq]
    congr 1
    exact Fin.ext
      (next_val w (j := ⟨2 * c.1, by simp only [turn]; omega⟩) (by simp only; omega)).symm
  rcases h.2 with ⟨hlt, hno⟩ | ⟨hle, hafter, hbefore⟩
  · exact plain_run w q _ _ (by omega) _ (fun d h1 h2 => hno d (by omega) (by omega)) _
  · refine ((plain_run w q _ (2 * w.length + 4) (by omega) (by simp only [turn]; omega)
      (fun d h1 _ => hafter d (by omega)) _).tail (plain_wrap w q)).trans ?_
    exact plain_run w q 0 _ (Nat.zero_le _) _ (fun d _ h2 => hbefore d (by omega)) _

/-- The position at which the crossing segment from the lower left or lower right ends. -/
theorem out_position (c : Fin w.length) (l : Bool) :
    ∃ p q : Fin m, (bif l then (diagram w).leftStrand c else (diagram w).rightStrand c) =
        seg w ⟨2 * c.1, by have := c.isLt; simp only [turn]; omega⟩ p ∧
      shift w (2 * c.1) p = q ∧ Braid.Touches w q.1 c ∧
      p.1 = (w.get c).1.1 + (bif l then 1 else 0) ∧
      q.1 = (w.get c).1.1 + (bif l then 0 else 1) := by
  have hi : (w.get c).1.1 + 1 < m := by have := (w.get c).1.isLt; exact Nat.add_lt_of_lt_sub this
  have hp : (w.get c).1.1 + (bif l then 1 else 0) < m := by cases l <;> simp at hi ⊢ <;> omega
  rcases shift_eq w (2 * c.1) ⟨(w.get c).1.1 + (bif l then 1 else 0), hp⟩
    with ⟨d, hd, h⟩ | ⟨-, h⟩
  · obtain rfl : c = d := Fin.ext (by omega)
    refine ⟨⟨_, hp⟩, _, ?_, rfl, ?_, rfl, ?_⟩
    · cases l
      · rw [cond_false, rightStrand_eq]
        exact congrArg finProdFinEquiv (Prod.ext rfl (Fin.ext (by simp [fromLeft])))
      · rw [cond_true, leftStrand_eq]
        exact congrArg finProdFinEquiv (Prod.ext rfl (Fin.ext (by simp [fromRight])))
    · rcases h with h | h
      · exact .inr h.2
      · exact .inl h.2
    · cases l <;> simp at h ⊢ <;> omega
  · have := h c rfl
    cases l <;> simp at this

/-- The component of a position that no letter touches. -/
def component (p : Fin m) : Set (Fin (diagram w).numEdges) :=
  {x | Relation.ReflTransGen (diagram w).Follows (seg w ⟨0, by simp only [turn]; omega⟩ p) x}

/-- Along plain segments one can follow. -/
theorem follows_of_plainStep {x y : Fin (diagram w).numEdges}
    (h : Relation.ReflTransGen (plainStep w) x y) :
    Relation.ReflTransGen (diagram w).Follows x y :=
  Relation.ReflTransGen.mono (fun _ _ h => h.2) _ _ h

/-- All segments of a position that no letter touches follow each other. -/
theorem reflTransGen_untouched {p : Fin m} (hp : ∀ c, ¬ Braid.Touches w p.1 c)
    (j j' : Fin (turn w)) :
    Relation.ReflTransGen (diagram w).Follows (seg w j p) (seg w j' p) := by
  have hj : j.1 ≤ 2 * w.length + 4 := by have := j.isLt; simp only [turn] at this; omega
  exact follows_of_plainStep w (((plain_run w p _ _ hj (by simp only [turn]; omega)
    (fun c _ _ => hp c) j.isLt).tail (plain_wrap w p)).trans
      (plain_run w p 0 _ (Nat.zero_le _) j'.isLt (fun c _ _ => hp c) _))

/-- What can be reached from a position that no letter touches stays at it. -/
theorem eq_of_reflTransGen {p : Fin m} (hp : ∀ c, ¬ Braid.Touches w p.1 c) {j : Fin (turn w)}
    {x : Fin (diagram w).numEdges}
    (h : Relation.ReflTransGen (diagram w).Follows (seg w j p) x) : ∃ j', x = seg w j' p := by
  induction h with
  | refl => exact ⟨j, rfl⟩
  | tail _ h ih =>
    obtain ⟨j', rfl⟩ := ih
    have hpl : (diagram w).IsPlain (seg w j' p) := (isPlain_seg_iff w _ _).2 fun c _ => hp c
    exact ⟨next w j', by rw [(follows_seg_iff w).1 h, shift_of_isPlain w hpl]⟩

/-- The position of a component without crossings is touched by no letter. -/
theorem untouched_of_plain {j : Fin (turn w)} {p : Fin m}
    (h : ∀ x, Relation.ReflTransGen (diagram w).Follows (seg w j p) x → (diagram w).IsPlain x)
    (c : Fin w.length) : ¬ Braid.Touches w p.1 c := by
  have step : ∀ i, Relation.ReflTransGen (diagram w).Follows (seg w j p) (seg w i p) →
      Relation.ReflTransGen (diagram w).Follows (seg w j p) (seg w (next w i) p) := fun i hi =>
    hi.tail (follows_of_isPlain w (h _ hi))
  have up : ∀ (a : ℕ) (ha : a < turn w),
      Relation.ReflTransGen (diagram w).Follows (seg w j p) (seg w ⟨a, ha⟩ p) →
      ∀ (b : ℕ) (hb : b < turn w), a ≤ b →
        Relation.ReflTransGen (diagram w).Follows (seg w j p) (seg w ⟨b, hb⟩ p) := by
    intro a ha h0 b
    induction b with
    | zero =>
      intro hb hab
      obtain rfl : a = 0 := by omega
      exact h0
    | succ b ih =>
      intro hb hab
      rcases Nat.lt_or_ge b a with hlt | hge
      · obtain rfl : a = b + 1 := by omega
        exact h0
      · have hb' : b < turn w := by omega
        have := step ⟨b, hb'⟩ (ih hb' hge)
        rwa [show next w ⟨b, hb'⟩ = ⟨b + 1, hb⟩ from
          Fin.ext (next_val w (by simp only [turn] at hb; simp only; omega))] at this
  have hlast : 2 * w.length + 4 < turn w := by simp only [turn]; omega
  have h0 : Relation.ReflTransGen (diagram w).Follows (seg w j p)
      (seg w ⟨0, by simp only [turn]; omega⟩ p) := by
    have hj : j.1 ≤ 2 * w.length + 4 := by have := j.isLt; simp only [turn] at this; omega
    have := step ⟨_, hlast⟩ (up j.1 j.isLt .refl _ hlast hj)
    rwa [show next w ⟨_, hlast⟩ = ⟨0, _⟩ from Fin.ext (next_last w rfl)] at this
  have hc : 2 * c.1 < turn w := by have := c.isLt; simp only [turn]; omega
  exact (isPlain_seg_iff w _ _).1 (h _ (up 0 _ h0 _ hc (Nat.zero_le _))) c rfl

/-- The components without crossings are those of the positions that no letter touches. -/
theorem plainComponents_eq :
    (diagram w).plainComponents = component w '' {p | ∀ c, ¬ Braid.Touches w p.1 c} := by
  ext S
  constructor
  · rintro ⟨e, rfl, hS⟩
    obtain ⟨j, p, rfl⟩ := exists_seg w e
    have hp := untouched_of_plain w hS
    refine ⟨p, hp, Set.ext fun x => ?_⟩
    exact ⟨fun hx => (reflTransGen_untouched w hp _ _).trans hx,
      fun hx => (reflTransGen_untouched w hp _ _).trans hx⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨_, rfl, fun x hx => ?_⟩
    obtain ⟨j', rfl⟩ := eq_of_reflTransGen w hp hx
    exact (isPlain_seg_iff w _ _).2 fun c _ => hp c

/-- The number of components without crossings. -/
theorem ncard_plainComponents :
    (diagram w).plainComponents.ncard = (Braid.closureDiagram w).loops := by
  classical
  rw [plainComponents_eq, Set.InjOn.ncard_image]
  · show _ = (Finset.univ.filter fun p : Fin m =>
      ∀ a ∈ w, p.val ≠ a.1.val ∧ p.val ≠ a.1.val + 1).card
    rw [← Set.ncard_coe_finset]
    congr 1
    ext p
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and]
    constructor
    · intro h a ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      exact not_or.1 (h ⟨i, hi⟩)
    · intro h c
      exact not_or.2 (h _ (List.get_mem w c))
  · intro p hp q _ h
    have hq : seg w ⟨0, by simp only [turn]; exact Nat.succ_pos _⟩ q ∈ component w p :=
      h ▸ (Relation.ReflTransGen.refl : _)
    obtain ⟨j', hj'⟩ := eq_of_reflTransGen w hp hq
    exact (seg_inj w hj').2.symm

/-- **The code of the drawn closure of a braid word.**  The drawn diagram of the closure of a
braid word is coded by its closure diagram, directed along the braid. -/
theorem diagram_isCodedBy :
    (diagram w).IsCodedBy (Braid.closureDiagram w) (Braid.closureOrientation w) := by
  refine ⟨Equiv.refl _, fun _ => 1, fun c => ⟨rfl, rfl⟩, fun c => ?_, ?_,
    (ncard_plainComponents w).symm⟩
  · refine Iff.trans ?_ (isPositive_iff w c).symm
    show ((decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == (w.get c).2) = true) ↔ _
    cases (w.get c).2 <;> simp
  intro c c' l l' harc
  obtain ⟨p, q, hs, hq, ht, hpv, hqv⟩ := out_position w c l
  have hn := Braid.isCyclicNext_nextLetterAt w ht
  obtain ⟨p', q', hs', -, -, hpv', -⟩ := out_position w c' l'
  replace harc : (diagram w).ArcTo _ _ := hs ▸ hs' ▸ harc
  have hstrand : seg w ⟨2 * c.1, by have : c.1 < w.length := c.isLt; simp only [turn]; omega⟩
      p =
      (diagram w).strand (c, l) := by rw [← hs]; rfl
  have h1 := harc
  have h2 := arcTo_next w hq hn
  rw [hstrand, DrawnDiagram.arcTo_iff] at h1 h2
  obtain ⟨hj, hp⟩ := seg_inj w (h1.trans h2.symm)
  obtain rfl : c' = Braid.nextLetterAt w q.1 c := Fin.ext (by
    have := congrArg Fin.val hj; simp only at this; omega)
  have e := Braid.closureEdge_below ht hn
  have hl : Braid.dartAt w c q.1 true = 1 + bif l then 2 else 3 := by
    unfold Braid.dartAt
    cases l <;> simp only [cond_true, cond_false, Nat.add_zero] at hqv ⊢
    · rw [if_neg (by omega)]; rfl
    · rw [if_pos hqv]; rfl
  have hl' : Braid.dartAt w (Braid.nextLetterAt w q.1 c) q.1 false =
      1 + bif l' then 0 else 1 := by
    rw [hp] at hpv'
    unfold Braid.dartAt
    cases l' <;> simp only [cond_true, cond_false, Nat.add_zero] at hpv' ⊢
    · rw [if_pos hpv']; rfl
    · rw [if_neg (by omega)]; rfl
  rw [hl, hl'] at e
  exact e

end BraidDrawing

end GlFoam
