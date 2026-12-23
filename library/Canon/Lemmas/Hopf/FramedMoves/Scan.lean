/-
The systems of arcs read from a diagram and the arcs of its scan.
-/
import Canon.Lemmas.Diagram.SlicedChainScan
import Canon.Lemmas.Hopf.FramedMoves.Crossings
import Canon.Lemmas.Links3.Hopf.BeadDecoration

/-!
# Reading a diagram and scanning it

Let every crossing of a diagram carry a pure tensor.  Reading the diagram then leads from one system
of arcs to another one, or to the value `0` when a component closes.  The scan of the diagram,
`Diagram.Sliced.scan`, finds the same arcs, each with the list of the ends of pieces that it runs
through, and the products along the arcs are those of the elements that the universal invariant puts
at these ends.

## Main definitions

* `Supplements.FramedMoves.strandValue`: the product of the elements along a strand.
* `Supplements.FramedMoves.TracesAll`: the arcs of the scan are those of a system of arcs.

## Main results

* `Supplements.FramedMoves.exists_tracesAll_scanFrom`: this is kept when a word is read.
-/

open HopfAlgebra Hopf TensorProduct Diagram Diagram.Sliced
open Published3.Links.BeadProduct Published3.Links.BeadDecoration

namespace Supplements.FramedMoves

open Arcs

variable {k A M : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] [AddCommGroup M] [Module k M]
  {g : A} {φ : ℕ × ℕ → A × A} {w : List (List Elementary)} {i : ℕ} {s₁ s₂ : List Elementary}
  {e : Elementary} {s : Arcs A} {st : ScanState} {c : Arc}

/-! ### The elements along a strand -/

variable (k) in
/-- The product of the elements that the universal invariant puts on the strand with the events `F`,
the last one first, when the crossing `c` carries the pure tensor of the pair `φ c`. -/
noncomputable def strandValue (w : List (List Elementary)) (g : A) (φ : ℕ × ℕ → A × A)
    (F : List Event) : A :=
  ((code w (F.map Prod.fst)).map (value k g (antipode k g) φ)).prod

/-- The product along a strand that consists of two parts. -/
theorem strandValue_append (F G : List Event) :
    strandValue k w g φ (F ++ G) = strandValue k w g φ G * strandValue k w g φ F := by
  simp [strandValue, code]

/-- The element at one end of the piece `e` of a row. -/
theorem strandValue_singleton (hrow : w[i]? = some (s₁ ++ e :: s₂)) {side : Bool} {loc : ℕ}
    (hloc : loc < e.ends side) (m : Elementary × ℕ × ℕ) :
    strandValue k w g φ [((i, side, simpleEnds s₁ side + loc), m)] =
      ((match s₁.length, e, loc with
        | p, .crossPos, l => [Sum.inl ((i, p), Elementary.crossPos.over (side, l), false, !side)]
        | p, .crossNeg, l => [Sum.inl ((i, p), Elementary.crossNeg.over (side, l), true, !side)]
        | _, .max, 0 => [Sum.inr true]
        | _, .min, 0 => [Sum.inr false]
        | _, _, _ => []).map (value k g (antipode k g) φ)).prod := by
  have h := pieceAt_eq w i s₁ s₂ e hrow side loc hloc
  simp only [strandValue, code, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, tangleBeadAt, h]
  cases e <;> first | rfl | (rcases loc with _ | _ <;> rfl)

/-- The factors of the pure tensor of the pair `x` on the strand from the upper left and on the
strand from the upper right of the crossing `e`. -/
def legs (e : Elementary) (x : A × A) : A × A :=
  match e with
  | .crossNeg => x.swap
  | _ => x

/-- The elements at the ends of a crossing: they sit on its two strands, with the antipode where the
strand is entered from below. -/
theorem strandValue_crossing (hrow : w[i]? = some (s₁ ++ e :: s₂)) (he : e.isCross = true)
    (m : Elementary × ℕ × ℕ) :
    strandValue k w g φ [((i, true, simpleEnds s₁ true), m)] = (legs e (φ (i, s₁.length))).1 ∧
    strandValue k w g φ [((i, true, simpleEnds s₁ true + 1), m)] =
      (legs e (φ (i, s₁.length))).2 ∧
    strandValue k w g φ [((i, false, simpleEnds s₁ false + 1), m)] =
      antipode k (legs e (φ (i, s₁.length))).1 ∧
    strandValue k w g φ [((i, false, simpleEnds s₁ false), m)] =
      antipode k (legs e (φ (i, s₁.length))).2 := by
  have h := fun side loc hloc => strandValue_singleton (k := k) (g := g) (φ := φ) hrow
    (side := side) (loc := loc) hloc m
  cases e <;> first | exact absurd he (by decide) | skip
  all_goals
    have h1 := h true 0 (by decide)
    have h2 := h true 1 (by decide)
    have h3 := h false 1 (by decide)
    have h4 := h false 0 (by decide)
    rw [Nat.add_zero] at h1 h4
    rw [h1, h2, h3, h4]
    simp [legs, value, rawValue, Elementary.over]

/-- A pure tensor at a crossing, with its factors on the strands from the upper left and from the
upper right. -/
theorem mark_tmul (he : e.isCross = true) (x : A × A) :
    (mark e (x.1 ⊗ₜ[k] x.2)).2 = (legs e x).1 ⊗ₜ[k] (legs e x).2 := by
  cases e <;> first | exact absurd he (by decide) | skip
  · rfl
  · exact TensorProduct.comm_tmul _ _ _ _ _

/-! ### One arc -/

variable (k) in
/-- The arc of `s` at the first end of the arc `c` of the scan is the arc `c`, followed from its
first to its second end. -/
def Traces (w : List (List Elementary)) (g : A) (φ : ℕ × ℕ → A × A) (s : Arcs A) (c : Arc) :
    Prop :=
  s.mate c.1 = c.2.1 ∧ s.word c.1 = strandValue k w g φ c.2.2.1

/-- An arc prolonged through vertical strands. -/
theorem Traces.thread_id {eT eB : ℕ → List Event} (h : Traces k w g φ s c)
    (hT : ∀ x, strandValue k w g φ (eT x) = 1) (hB : ∀ x, strandValue k w g φ (eB x) = 1) :
    Traces k w g φ s (Arc.thread (fun x => x) eT eB c) := by
  refine ⟨h.1, ?_⟩
  change s.word c.1 = strandValue k w g φ (eB c.1 ++ c.2.2.1 ++ eT c.2.1)
  rw [strandValue_append, strandValue_append, hT, hB, one_mul, mul_one, h.2]

/-- An arc prolonged through a crossing. -/
theorem Traces.thread_cross {b : ℕ} {m : ℕ → A} {eT eB : ℕ → List Event} (h : Traces k w g φ s c)
    (hT : ∀ x, strandValue k w g φ (eT x) = m x)
    (hB : ∀ x, strandValue k w g φ (eB x) = antipode k (m x)) :
    Traces k w g φ ((s.attach k m).cross b) (Arc.thread (exch b) eT eB c) := by
  constructor
  · change exch b (s.mate (exch b (exch b c.1))) = exch b c.2.1
    rw [exch_exch, h.1]
  · change m (s.mate (exch b (exch b c.1))) * s.word (exch b (exch b c.1)) *
      antipode k (m (exch b (exch b c.1))) = strandValue k w g φ (eB c.1 ++ c.2.2.1 ++ eT c.2.1)
    rw [strandValue_append, strandValue_append, hT, hB, exch_exch, h.1, h.2, mul_assoc]

/-- An arc at the side of a maximum. -/
theorem Traces.move_max {b : ℕ} (h : Traces k w g φ s c) :
    Traces k w g φ (s.cap k g b) (Arc.move (fun x => if b ≤ x then x + 2 else x) c) := by
  have h1 : (fun x => if b ≤ x then x + 2 else x) = ins b := by
    funext x
    unfold ins
    split_ifs <;> omega
  have h2 : del b (ins b c.1) = c.1 := by unfold del ins; split_ifs <;> omega
  have h3 : ins b c.1 ≠ b := by unfold ins; split_ifs <;> omega
  have h4 : ins b c.1 ≠ b + 1 := by unfold ins; split_ifs <;> omega
  rw [h1]
  constructor
  · change (if ins b c.1 = b then _ else if ins b c.1 = b + 1 then _ else
      ins b (s.mate (del b (ins b c.1)))) = ins b c.2.1
    rw [if_neg h3, if_neg h4, h2, h.1]
  · change (if ins b c.1 = b then _ else if ins b c.1 = b + 1 then _ else
      s.word (del b (ins b c.1))) = strandValue k w g φ c.2.2.1
    rw [if_neg h3, if_neg h4, h2, h.2]

/-- A place that is not an end of a minimum, before and after the minimum is read. -/
theorem ins_sub {b x : ℕ} (h1 : x ≠ b) (h2 : x ≠ b + 1) :
    ins b (if b < x then x - 2 else x) = x ∧ del b x = if b < x then x - 2 else x := by
  unfold ins del; split_ifs <;> omega

/-- An arc at the side of a minimum. -/
theorem Traces.move_min {b : ℕ} (h : Traces k w g φ s c) (h1 : c.1 ≠ b) (h2 : c.1 ≠ b + 1)
    (h3 : c.2.1 ≠ b) (h4 : c.2.1 ≠ b + 1) :
    Traces k w g φ (s.cup g b) (Arc.move (fun x => if b < x then x - 2 else x) c) := by
  constructor
  · change del b ((s.join g b (b + 1)).mate (ins b (if b < c.1 then c.1 - 2 else c.1))) =
      if b < c.2.1 then c.2.1 - 2 else c.2.1
    rw [(ins_sub h1 h2).1, ← (ins_sub h3 h4).2]
    simp only [join, h.1, if_neg h3, if_neg h4]
  · change (s.join g b (b + 1)).word (ins b (if b < c.1 then c.1 - 2 else c.1)) =
      strandValue k w g φ c.2.2.1
    rw [(ins_sub h1 h2).1]
    simp only [join, h.1, if_neg h3, if_neg h4, h.2]

/-- Two arcs joined by a minimum, followed in both directions. -/
theorem Traces.join_min {b : ℕ} {α β : Arc} {eL eR : Event} (hα : Traces k w g φ s α)
    (hα' : Traces k w g φ s α.swap) (hβ : Traces k w g φ s β) (hβ' : Traces k w g φ s β.swap)
    (h1 : α.2.1 = b) (h2 : β.1 = b + 1) (h3 : α.1 ≠ b) (h4 : α.1 ≠ b + 1) (h5 : β.2.1 ≠ b)
    (h6 : β.2.1 ≠ b + 1) (hL : strandValue k w g φ [eL] = g) (hR : strandValue k w g φ [eR] = 1) :
    Traces k w g φ (s.cup g b) (Arc.move (fun x => if b < x then x - 2 else x)
        (α.1, β.2.1, α.2.2.1 ++ [eL] ++ β.2.2.1, β.2.2.2 ++ [eR] ++ α.2.2.2)) ∧
      Traces k w g φ (s.cup g b) (Arc.move (fun x => if b < x then x - 2 else x)
        (β.2.1, α.1, β.2.2.2 ++ [eR] ++ α.2.2.2, α.2.2.1 ++ [eL] ++ β.2.2.1)) := by
  obtain ⟨h7, h8⟩ := hα
  obtain ⟨h9, h10⟩ := hα'
  obtain ⟨h11, h12⟩ := hβ
  obtain ⟨h13, h14⟩ := hβ'
  simp only [Arc.swap] at h9 h10 h13 h14
  rw [h1] at h7 h9 h10
  rw [h2] at h11 h12 h13
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · change del b ((s.join g b (b + 1)).mate (ins b (if b < α.1 then α.1 - 2 else α.1))) =
      if b < β.2.1 then β.2.1 - 2 else β.2.1
    rw [(ins_sub h3 h4).1, ← (ins_sub h5 h6).2]
    simp only [join, h7, h11, if_pos]
  · change (s.join g b (b + 1)).word (ins b (if b < α.1 then α.1 - 2 else α.1)) =
      strandValue k w g φ (α.2.2.1 ++ [eL] ++ β.2.2.1)
    rw [(ins_sub h3 h4).1, strandValue_append, strandValue_append, hL]
    simp only [join, h7, h8, h12, if_pos, mul_assoc]
  · change del b ((s.join g b (b + 1)).mate (ins b (if b < β.2.1 then β.2.1 - 2 else β.2.1))) =
      if b < α.1 then α.1 - 2 else α.1
    rw [(ins_sub h5 h6).1, ← (ins_sub h3 h4).2]
    simp [join, h13, h9]
  · change (s.join g b (b + 1)).word (ins b (if b < β.2.1 then β.2.1 - 2 else β.2.1)) =
      strandValue k w g φ (β.2.2.2 ++ [eR] ++ α.2.2.2)
    rw [(ins_sub h5 h6).1, strandValue_append, strandValue_append, hR]
    simp [join, h13, h10, h14]

/-! ### All arcs -/

variable (k) in
/-- The arcs of the state `st` of the scan are the arcs of `s` at their ends. -/
def TracesAll (w : List (List Elementary)) (g : A) (φ : ℕ × ℕ → A × A) (s : Arcs A)
    (st : ScanState) : Prop :=
  ∀ c ∈ st.1, Traces k w g φ s c ∧ Traces k w g φ s c.swap

/-- Reading a vertical strand keeps the arcs. -/
theorem TracesAll.id (hrow : w[i]? = some (s₁ ++ .id :: s₂)) (h : TracesAll k w g φ s st) :
    TracesAll k w g φ s (pieceStep i (simpleEnds s₁ true) (simpleEnds s₁ false) .id st) := by
  have h1 := strandValue_singleton (k := k) (g := g) (φ := φ) hrow (side := true) (loc := 0)
    (by decide) (.id, 0, st.2.2)
  have h2 := strandValue_singleton (k := k) (g := g) (φ := φ) hrow (side := false) (loc := 0)
    (by decide) (.id, 0, st.2.2)
  intro c hc
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
  have h3 : ∀ x, strandValue k w g φ (if x = simpleEnds s₁ false then
      [((i, true, simpleEnds s₁ true), .id, 0, st.2.2)] else []) = 1 := fun x => by
    split_ifs
    · exact h1.trans (by simp)
    · rfl
  have h4 : ∀ x, strandValue k w g φ (if x = simpleEnds s₁ false then
      [((i, false, simpleEnds s₁ false), .id, 0, st.2.2)] else []) = 1 := fun x => by
    split_ifs
    · exact h2.trans (by simp)
    · rfl
  exact ⟨(h c₀ hc₀).1.thread_id h3 h4, (h c₀ hc₀).2.thread_id h3 h4⟩

/-- Reading a crossing keeps the arcs. -/
theorem TracesAll.cross (hrow : w[i]? = some (s₁ ++ e :: s₂)) (he : e.isCross = true)
    (h : TracesAll k w g φ s st) :
    TracesAll k w g φ ((s.attach k (two (simpleEnds s₁ false) (legs e (φ (i, s₁.length))).1
        (legs e (φ (i, s₁.length))).2)).cross (simpleEnds s₁ false))
      (pieceStep i (simpleEnds s₁ true) (simpleEnds s₁ false) e st) := by
  have h1 := fun m => strandValue_crossing (k := k) (g := g) (φ := φ) hrow he m
  have h2 : pieceStep i (simpleEnds s₁ true) (simpleEnds s₁ false) e st =
      (st.1.map (Arc.thread (exch (simpleEnds s₁ false))
        (fun x => if x = simpleEnds s₁ false then [((i, true, simpleEnds s₁ true), e, 0, st.2.2)]
          else if x = simpleEnds s₁ false + 1 then
            [((i, true, simpleEnds s₁ true + 1), e, 1, st.2.2)] else [])
        (fun x => if x = simpleEnds s₁ false then
            [((i, false, simpleEnds s₁ false + 1), e, 1, st.2.2)]
          else if x = simpleEnds s₁ false + 1 then
            [((i, false, simpleEnds s₁ false), e, 0, st.2.2)] else [])),
      st.2.1, st.2.2 + 1) := by
    cases e <;> first | rfl | exact absurd he (by decide)
  have hT : ∀ x, strandValue k w g φ (if x = simpleEnds s₁ false then
      [((i, true, simpleEnds s₁ true), e, 0, st.2.2)] else if x = simpleEnds s₁ false + 1 then
      [((i, true, simpleEnds s₁ true + 1), e, 1, st.2.2)] else []) =
      two (simpleEnds s₁ false) (legs e (φ (i, s₁.length))).1 (legs e (φ (i, s₁.length))).2 x := by
    intro x
    unfold two
    split_ifs
    · exact (h1 _).1
    · exact (h1 _).2.1
    · rfl
  have hB : ∀ x, strandValue k w g φ (if x = simpleEnds s₁ false then
      [((i, false, simpleEnds s₁ false + 1), e, 1, st.2.2)]
      else if x = simpleEnds s₁ false + 1 then
        [((i, false, simpleEnds s₁ false), e, 0, st.2.2)] else []) =
      antipode k (two (simpleEnds s₁ false) (legs e (φ (i, s₁.length))).1
        (legs e (φ (i, s₁.length))).2 x) := by
    intro x
    unfold two
    split_ifs
    · exact (h1 _).2.2.1
    · exact (h1 _).2.2.2
    · exact antipode_one.symm
  rw [h2]
  intro c hc
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
  exact ⟨(h c₀ hc₀).1.thread_cross hT hB, (h c₀ hc₀).2.thread_cross hT hB⟩

/-- Reading a maximum adds its arc. -/
theorem TracesAll.max (hrow : w[i]? = some (s₁ ++ .max :: s₂)) (h : TracesAll k w g φ s st) :
    TracesAll k w g φ (s.cap k g (simpleEnds s₁ false))
      (pieceStep i (simpleEnds s₁ true) (simpleEnds s₁ false) .max st) := by
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
    exact ⟨(h c₀ hc₀).1.move_max, (h c₀ hc₀).2.move_max⟩
  · rw [List.mem_singleton] at hc
    subst hc
    have h1 := strandValue_singleton (k := k) (g := g) (φ := φ) hrow (side := false) (loc := 0)
      (by decide)
    have h2 := strandValue_singleton (k := k) (g := g) (φ := φ) hrow (side := false) (loc := 1)
      (by decide)
    refine ⟨⟨if_pos rfl, ?_⟩, ?_, ?_⟩
    · refine (if_pos rfl).trans (Eq.trans ?_ (h1 _).symm)
      simp [value, rawValue]
    · exact (if_neg (Nat.succ_ne_self _)).trans (if_pos rfl)
    · refine ((if_neg (Nat.succ_ne_self _)).trans (if_pos rfl)).trans (Eq.trans ?_ (h2 _).symm)
      simp

/-- Reading a minimum closes a component or joins two arcs. -/
theorem TracesAll.min (hrow : w[i]? = some (s₁ ++ .min :: s₂)) {r : ℕ}
    (hst : ScanOK st (simpleEnds s₁ false + 2 + r)) (h : TracesAll k w g φ s st) :
    (s.mate (simpleEnds s₁ false) = simpleEnds s₁ false + 1 ∧
      (pieceStep i (simpleEnds s₁ true) (simpleEnds s₁ false) .min st).2.1 ≠ []) ∨
    (s.mate (simpleEnds s₁ false) ≠ simpleEnds s₁ false + 1 ∧
      (pieceStep i (simpleEnds s₁ true) (simpleEnds s₁ false) .min st).2.1 = st.2.1 ∧
      TracesAll k w g φ (s.cup g (simpleEnds s₁ false))
        (pieceStep i (simpleEnds s₁ true) (simpleEnds s₁ false) .min st)) := by
  obtain ⟨hnd, hmem, -, -⟩ := hst
  have h1 := strandValue_singleton (k := k) (g := g) (φ := φ) hrow (side := true) (loc := 0)
    (by decide) (.min, 0, st.2.2)
  have h2 := strandValue_singleton (k := k) (g := g) (φ := φ) hrow (side := true) (loc := 1)
    (by decide) (.min, 1, st.2.2)
  generalize simpleEnds s₁ false = b at *
  generalize simpleEnds s₁ true = a at *
  have ho : ∀ c ∈ st.1.map (Arc.orient b), Traces k w g φ s c ∧ Traces k w g φ s c.swap := by
    intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
    unfold Arc.orient
    split_ifs
    · exact (h c₀ hc₀).symm
    · exact h c₀ hc₀
  change (_ ∧ (joinStep b _ _ st).2.1 ≠ []) ∨ (_ ∧ (joinStep b _ _ st).2.1 = _ ∧
    TracesAll k w g φ _ (joinStep b _ _ st))
  rcases joinStep_cases b ((i, true, a), .min, 0, st.2.2) ((i, true, a + 1), .min, 1, st.2.2) st
    hnd ((hmem b).2 (by omega)) ((hmem _).2 (by omega)) with
    ⟨α, rest, hp, hα1, hα2, heq⟩ | ⟨α, β, rest, hp, hα2, hβ1, hα1, heq⟩
  · rw [heq]
    refine Or.inl ⟨?_, List.cons_ne_nil _ _⟩
    exact (congrArg s.mate hα2.symm).trans ((ho α (hp.mem_iff.2 List.mem_cons_self)).2.1.trans hα1)
  · rw [heq]
    have hα := ho α (hp.mem_iff.2 List.mem_cons_self)
    have hβ := ho β (hp.mem_iff.2 (List.mem_cons_of_mem _ List.mem_cons_self))
    have hp' : (arcEnds st.1).Perm (b :: (b + 1) :: α.1 :: β.2.1 :: arcEnds rest) := by
      have h3 := (arcEnds_perm hp).symm.trans (arcEnds_map_orient b st.1)
      rw [arcEnds_cons, arcEnds_cons, hα2, hβ1] at h3
      exact h3.symm.trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _))
    have hE := (places_nodup_of_perm_cons_cons hp' hnd hmem).2
    have hE1 := (hE α.1).1 List.mem_cons_self
    have hE2 := (hE β.2.1).1 (List.mem_cons_of_mem _ List.mem_cons_self)
    refine Or.inr ⟨fun h3 => hα1 ?_, rfl, fun c hc => ?_⟩
    · exact hα.2.1.symm.trans ((congrArg s.mate hα2).trans h3)
    · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
      rcases List.mem_cons.1 hc₀ with rfl | hc₀
      · exact hα.1.join_min hα.2 hβ.1 hβ.2 hα2 hβ1 hE1.2.1 hE1.2.2 hE2.2.1 hE2.2.2
          (h1.trans (by simp [value, rawValue])) (h2.trans (by simp))
      · have hE3 : ∀ x ∈ arcEnds rest, x ≠ b ∧ x ≠ b + 1 := fun x hx =>
          ((hE x).1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))).2
        have h3 := hE3 c₀.1 (mem_arcEnds.2 ⟨c₀, hc₀, Or.inl rfl⟩)
        have h4 := hE3 c₀.2.1 (mem_arcEnds.2 ⟨c₀, hc₀, Or.inr rfl⟩)
        have h5 := ho c₀ (hp.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc₀)))
        exact ⟨h5.1.move_min h3.1 h3.2 h4.1 h4.2, h5.2.move_min h4.1 h4.2 h3.1 h3.2⟩

/-! ### Pieces, rows and words -/

/-- Reading a piece: a component closes and the value read is `0`, or the arcs of the scan are again
those of a system of arcs, at which the value is taken. -/
theorem exists_tracesAll_pieceStep (hg : IsPivotalElem k g) (hrow : w[i]? = some (s₁ ++ e :: s₂))
    {r : ℕ} (hst : ScanOK st (simpleEnds s₁ false + e.ends true + r))
    (hs : Valid k g (simpleEnds s₁ false + e.ends true + r) s) (h : TracesAll k w g φ s st)
    {ψ : Arcs A → M} (hψ : IsLinear k g (simpleEnds s₁ false + e.ends false + r) ψ) :
    ((pieceStep i (simpleEnds s₁ true) (simpleEnds s₁ false) e st).2.1 ≠ [] ∧
      readPiece g (simpleEnds s₁ false)
        (mark e ((φ (i, s₁.length)).1 ⊗ₜ[k] (φ (i, s₁.length)).2)) ψ s = 0) ∨
    ∃ s', Valid k g (simpleEnds s₁ false + e.ends false + r) s' ∧
      TracesAll k w g φ s' (pieceStep i (simpleEnds s₁ true) (simpleEnds s₁ false) e st) ∧
      (pieceStep i (simpleEnds s₁ true) (simpleEnds s₁ false) e st).2.1 = st.2.1 ∧
      readPiece g (simpleEnds s₁ false)
        (mark e ((φ (i, s₁.length)).1 ⊗ₜ[k] (φ (i, s₁.length)).2)) ψ s = ψ s' := by
  have hc : e.isCross = true → Valid k g (simpleEnds s₁ false + 2 + r) s →
      IsLinear k g (simpleEnds s₁ false + 2 + r) ψ → ∃ s',
      Valid k g (simpleEnds s₁ false + 2 + r) s' ∧
      TracesAll k w g φ s' (pieceStep i (simpleEnds s₁ true) (simpleEnds s₁ false) e st) ∧
      (tensorSum (mark e ((φ (i, s₁.length)).1 ⊗ₜ[k] (φ (i, s₁.length)).2)).2 fun x y =>
        ψ ((s.attach k (two (simpleEnds s₁ false) x y)).cross (simpleEnds s₁ false))) = ψ s' := by
    intro he hs hψ
    obtain ⟨L, hL⟩ := (hψ.cross (b := simpleEnds s₁ false) (by omega)).two hg hs
      (b := simpleEnds s₁ false) (by omega)
    refine ⟨_, (hs.attach hg _).cross (by omega), h.cross hrow he, ?_⟩
    rw [tensorSum_eq L hL, mark_tmul he, hL]
  cases e with
  | id => exact Or.inr ⟨s, hs, h.id hrow, rfl, rfl⟩
  | crossPos =>
    obtain ⟨s', h1, h2, h3⟩ := hc rfl hs hψ
    exact Or.inr ⟨s', h1, h2, rfl, h3⟩
  | crossNeg =>
    obtain ⟨s', h1, h2, h3⟩ := hc rfl hs hψ
    exact Or.inr ⟨s', h1, h2, rfl, h3⟩
  | max =>
    have h1 := hs.cap hg (b := simpleEnds s₁ false) (by simp [Elementary.ends])
    refine Or.inr ⟨_, ?_, h.max hrow, rfl, rfl⟩
    convert h1 using 1
    simp only [Elementary.ends]
    omega
  | min =>
    rcases h.min hrow hst with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h2, if_pos h1⟩
    · refine Or.inr ⟨_, ?_, h3, h2, if_neg h1⟩
      refine Valid.cup hg ?_ (by simp [Elementary.ends]) h1
      convert hs using 1
      simp only [Elementary.ends]
      omega

/-- Reading a piece keeps the closed components found before. -/
theorem loops_pieceStep (i a b : ℕ) (e : Elementary) (h : st.2.1 ≠ []) :
    (pieceStep i a b e st).2.1 ≠ [] := by
  cases e
  case min =>
    change (joinStep b _ _ st).2.1 ≠ []
    unfold joinStep
    split
    · exact h
    · split_ifs
      · exact List.cons_ne_nil _ _
      · split
        · exact h
        · exact h
  all_goals exact h

/-- Reading a row keeps the closed components found before. -/
theorem loops_rowScan (i a b : ℕ) (t : List Elementary) (h : st.2.1 ≠ []) :
    (rowScan i t a b st).2.1 ≠ [] := by
  induction t generalizing a b st with
  | nil => exact h
  | cons e t ih => exact ih _ _ (loops_pieceStep i a b e h)

/-- Reading a word keeps the closed components found before. -/
theorem loops_scanFrom (i : ℕ) (w : List (List Elementary)) (h : st.2.1 ≠ []) :
    (scanFrom i w st).2.1 ≠ [] := by
  induction w generalizing i st with
  | nil => exact h
  | cons t w ih => exact ih _ (loops_rowScan i 0 0 t h)

/-- Reading a row keeps the state of the scan well formed. -/
theorem scanOK_rowScan (i a b : ℕ) (t : List Elementary) {r : ℕ}
    (hst : ScanOK st (b + simpleEnds t true + r)) :
    ScanOK (rowScan i t a b st) (b + simpleEnds t false + r) := by
  induction t generalizing a b st with
  | nil => exact hst
  | cons e t ih =>
    rw [simpleEnds_cons, ← Nat.add_assoc, Nat.add_assoc _ (simpleEnds t true)] at hst
    rw [simpleEnds_cons, ← Nat.add_assoc]
    refine ih _ _ ?_
    rw [Nat.add_assoc _ (simpleEnds t true)]
    exact scanOK_pieceStep i a b e st _ hst

/-- Reading the rest of a row: a component closes and the value read is `0`, or the arcs of the scan
are again those of a system of arcs, at which the value is taken. -/
theorem exists_tracesAll_rowScan (hg : IsPivotalElem k g) (t : List Elementary)
    {s₁ : List Elementary} (hrow : w[i]? = some (s₁ ++ t)) {r : ℕ}
    (hst : ScanOK st (simpleEnds s₁ false + simpleEnds t true + r))
    (hs : Valid k g (simpleEnds s₁ false + simpleEnds t true + r) s) (h : TracesAll k w g φ s st)
    {ψ : Arcs A → M} (hψ : IsLinear k g (simpleEnds s₁ false + simpleEnds t false + r) ψ) :
    ((rowScan i t (simpleEnds s₁ true) (simpleEnds s₁ false) st).2.1 ≠ [] ∧
      readRow g (simpleEnds s₁ false)
        (markRow (fun c => (φ c).1 ⊗ₜ[k] (φ c).2) i s₁.length t) ψ s = 0) ∨
    ∃ s', Valid k g (simpleEnds s₁ false + simpleEnds t false + r) s' ∧
      TracesAll k w g φ s' (rowScan i t (simpleEnds s₁ true) (simpleEnds s₁ false) st) ∧
      (rowScan i t (simpleEnds s₁ true) (simpleEnds s₁ false) st).2.1 = st.2.1 ∧
      readRow g (simpleEnds s₁ false)
        (markRow (fun c => (φ c).1 ⊗ₜ[k] (φ c).2) i s₁.length t) ψ s = ψ s' := by
  induction t generalizing s₁ st s with
  | nil => exact Or.inr ⟨s, hs, h, rfl, rfl⟩
  | cons e t ih =>
    rw [simpleEnds_cons, ← Nat.add_assoc, Nat.add_assoc _ (simpleEnds t true)] at hst hs
    rw [simpleEnds_cons, ← Nat.add_assoc] at hψ ⊢
    have h1 : IsLinear k g (simpleEnds s₁ false + e.ends false + (simpleEnds t true + r))
        (readRow g (simpleEnds s₁ false + e.ends false)
          (markRow (fun c => (φ c).1 ⊗ₜ[k] (φ c).2) i (s₁.length + 1) t) ψ) := by
      have h2 := IsLinear.readRow (b := simpleEnds s₁ false + e.ends false) (r := r) hg
        (markRow (fun c => (φ c).1 ⊗ₜ[k] (φ c).2) i (s₁.length + 1) t)
        (by rwa [map_fst_markRow])
      rwa [map_fst_markRow, Nat.add_assoc _ (simpleEnds t true)] at h2
    have h3 := scanOK_pieceStep i (simpleEnds s₁ true) (simpleEnds s₁ false) e st _ hst
    rcases exists_tracesAll_pieceStep hg hrow hst hs h h1 with ⟨h4, h5⟩ | ⟨s', h4, h5, h6, h7⟩
    · exact Or.inl ⟨loops_rowScan _ _ _ t h4, h5⟩
    · have h8 := ih (s₁ := s₁ ++ [e]) (by rw [hrow, List.append_assoc]; rfl)
        (st := pieceStep i (simpleEnds s₁ true) (simpleEnds s₁ false) e st) (s := s')
        (by rwa [simpleEnds_append_singleton, Nat.add_assoc _ (simpleEnds t true)])
        (by rwa [simpleEnds_append_singleton, Nat.add_assoc _ (simpleEnds t true)]) h5
        (by rwa [simpleEnds_append_singleton])
      rw [simpleEnds_append_singleton, simpleEnds_append_singleton, List.length_append,
        List.length_singleton, h6] at h8
      rcases h8 with ⟨h9, h10⟩ | ⟨s'', h9, h10, h11, h12⟩
      · exact Or.inl ⟨h9, h7.trans h10⟩
      · exact Or.inr ⟨s'', h9, h10, h11, h7.trans h12⟩

/-- **Reading a word and scanning it.**  A component closes and the value read is `0`, or the arcs
of the scan are again those of a system of arcs, at which the value is taken. -/
theorem exists_tracesAll_scanFrom (hg : IsPivotalElem k g) {v : List (List Elementary)} {i : ℕ}
    (hv : w.drop i = v) {n t : ℕ} (hsl : IsSliced v n t) (hst : ScanOK st t)
    (hs : Valid k g t s) (h : TracesAll k w g φ s st) {ψ : Arcs A → M} (hψ : IsLinear k g n ψ) :
    ((scanFrom i v st).2.1 ≠ [] ∧
      readWord g 0 (markWord (fun c => (φ c).1 ⊗ₜ[k] (φ c).2) i v) ψ s = 0) ∨
    ∃ s', Valid k g n s' ∧ TracesAll k w g φ s' (scanFrom i v st) ∧
      (scanFrom i v st).2.1 = st.2.1 ∧
      readWord g 0 (markWord (fun c => (φ c).1 ⊗ₜ[k] (φ c).2) i v) ψ s = ψ s' := by
  induction v generalizing i t st s with
  | nil =>
    obtain rfl : n = t := hsl
    exact Or.inr ⟨s, hs, h, rfl, rfl⟩
  | cons x v ih =>
    obtain ⟨rfl, hsl'⟩ := hsl
    have hrow : w[i]? = some ([] ++ x) := by
      rw [← List.head?_drop, hv]
      rfl
    have hdrop : w.drop (i + 1) = v := by
      rw [← List.drop_drop, hv]
      rfl
    have h0 : ∀ b, simpleEnds [] b = 0 := fun _ => rfl
    have h1 : IsLinear k g (simpleEnds x false)
        (readWord g 0 (markWord (fun c => (φ c).1 ⊗ₜ[k] (φ c).2) (i + 1) v) ψ) := by
      have h2 := IsLinear.readWord (l := 0) (r := 0) hg
        (markWord (fun c => (φ c).1 ⊗ₜ[k] (φ c).2) (i + 1) v)
        (by rwa [map_fst_markWord]) (by rwa [Nat.zero_add, Nat.add_zero])
      rwa [Nat.zero_add, Nat.add_zero] at h2
    have h3 := exists_tracesAll_rowScan hg x hrow (r := 0) (st := st) (s := s)
      (by rwa [h0, Nat.zero_add, Nat.add_zero]) (by rwa [h0, Nat.zero_add, Nat.add_zero]) h
      (by rwa [h0, Nat.zero_add, Nat.add_zero])
    rw [h0, h0, Nat.zero_add, Nat.add_zero] at h3
    have h4 := scanOK_rowScan i 0 0 x (r := 0) (st := st) (by rwa [Nat.zero_add, Nat.add_zero])
    rw [Nat.zero_add, Nat.add_zero] at h4
    rcases h3 with ⟨h5, h6⟩ | ⟨s', h5, h6, h7, h8⟩
    · exact Or.inl ⟨loops_scanFrom (i + 1) v h5, h6⟩
    · rcases ih hdrop hsl' h4 h5 h6 with ⟨h9, h10⟩ | ⟨s'', h9, h10, h11, h12⟩
      · exact Or.inl ⟨h9, h8.trans h10⟩
      · exact Or.inr ⟨s'', h9, h10, h11.trans h7, h8.trans h12⟩

end Supplements.FramedMoves
