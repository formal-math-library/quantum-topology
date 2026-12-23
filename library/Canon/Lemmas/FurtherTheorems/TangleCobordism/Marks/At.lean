/-
Marked diagrams on curves: reading near marks and arcs off the places of the marks.
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Marks.Arcs
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Marks.Run

/-!
# Marked diagrams on curves

An oriented diagram is placed on curves by the places of its darts, and a marking of it by the
places of its marks, which lie on the segments and closed components in their order.  What the
marking says, one reads off the curves: which mark is next to a crossing, and from which mark an
arc leads to which.

## Main definitions

* `FurtherTheorems.TangleCobordism.Placement`: an oriented diagram placed on curves.
* `FurtherTheorems.TangleCobordism.Placement.HasMarksAt`: a marking with its marks at given points.

## Main results

* `FurtherTheorems.TangleCobordism.Placement.HasMarksAt.runs_nearMark_of_out`,
  `FurtherTheorems.TangleCobordism.Placement.HasMarksAt.runs_nearMark_of_not_out`: from a crossing one
  comes first to the mark next to it.
* `FurtherTheorems.TangleCobordism.Placement.HasMarksAt.mem_arcs_iff`: an arc leads from a mark to the
  mark to which one comes first.
-/

open KhovanovRozansky

namespace FurtherTheorems.TangleCobordism

/-- The rotation of finitely many numbers adds one, or takes the last number to zero. -/
theorem finRotate_eq : ∀ {n : ℕ} (r : Fin n),
    (finRotate n r : ℕ) = r + 1 ∨ ((finRotate n r : ℕ) = 0 ∧ (r : ℕ) + 1 = n)
  | n + 1, r => by
    rcases eq_or_ne r (Fin.last n) with rfl | h
    · exact Or.inr (by simp)
    · exact Or.inl (coe_finRotate_of_ne_last h)

variable {a b : ℕ} {D : TangleB.PD a b}

/-- An oriented diagram placed on curves.  The set `Q` of the points of the curves may be larger
than the diagram; the real numbers act on it by running along the curves.  A dart is placed at its
crossing or end point, on the strand to which it belongs; running on from the start of an oriented
segment one comes first to its end.  A closed component without crossings is placed by one of its
points and by the time that a full turn takes. -/
structure Placement (o : D.Orientation) (Q : Type*) [AddAction ℝ Q] where
  /-- The place of a dart. -/
  dart : D.Dart → Q
  /-- The places at which segments start are different. -/
  dart_inj : ∀ d d', o.out d = true → o.out d' = true → dart d = dart d' → d = d'
  /-- The place of an end point of the diagram is not the place of another dart. -/
  dart_boundary : ∀ p d, dart d = dart (Sum.inr p) → d = Sum.inr p
  /-- From the start of a segment one comes to its end. -/
  runs : ∀ d, o.out d = true → Runs (Set.range dart) (dart d) (dart (D.edge d))
  /-- A point of a closed component without crossings. -/
  loop : Fin D.loops → Q
  /-- The time of a full turn on a closed component without crossings. -/
  period : Fin D.loops → ℝ
  /-- A full turn takes time. -/
  period_pos : ∀ l, 0 < period l
  /-- One comes back after full turns, and does not come to another component. -/
  vadd_loop_iff : ∀ l l' (θ : ℝ), θ +ᵥ loop l = loop l' ↔ l = l' ∧ ∃ n : ℤ, θ = n * period l
  /-- A closed component without crossings has no dart. -/
  vadd_loop_ne : ∀ l (θ : ℝ) d, θ +ᵥ loop l ≠ dart d

variable {o : D.Orientation} {Q : Type*} [AddAction ℝ Q]

namespace Placement

variable (P : Placement o Q)

/-- The point `x` is met at the time `θ` on the segment that starts at a dart, or on a closed
component without crossings. -/
def IsAt (x : Q) (θ : ℝ) : {d : D.Dart // o.out d = true} ⊕ Fin D.loops → Prop
  | .inl e => 0 < θ ∧ θ +ᵥ P.dart e.1 = x ∧ ∀ θ' ∈ Set.Ioo 0 θ, θ' +ᵥ P.dart e.1 ∉ Set.range P.dart
  | .inr l => θ ∈ Set.Ico 0 (P.period l) ∧ θ +ᵥ P.loop l = x

/-- A point is met at one time on one segment or closed component. -/
theorem IsAt.unique {P : Placement o Q} {x : Q} {θ θ' : ℝ}
    {u u' : {d : D.Dart // o.out d = true} ⊕ Fin D.loops} (h : P.IsAt x θ u)
    (h' : P.IsAt x θ' u') : u = u' ∧ θ = θ' := by
  have key : ∀ {e e' : {d : D.Dart // o.out d = true}} {θ θ' : ℝ}, P.IsAt x θ (.inl e) →
      P.IsAt x θ' (.inl e') → ¬ θ < θ' := by
    intro e e' θ θ' h h' hlt
    refine h'.2.2 (θ' - θ) ⟨by linarith, by linarith [h.1]⟩ ⟨e.1, ?_⟩
    rw [sub_eq_neg_add, ← vadd_vadd, h'.2.1, ← h.2.1, vadd_vadd, neg_add_cancel, zero_vadd]
  have key' : ∀ {e : {d : D.Dart // o.out d = true}} {l : Fin D.loops} {θ θ' : ℝ},
      P.IsAt x θ (.inl e) → ¬ P.IsAt x θ' (.inr l) := by
    intro e l θ θ' h h'
    refine P.vadd_loop_ne l (θ' - θ) e.1 ?_
    rw [sub_eq_neg_add, ← vadd_vadd, h'.2, ← h.2.1, vadd_vadd, neg_add_cancel, zero_vadd]
  rcases u with e | l <;> rcases u' with e' | l'
  · obtain rfl : θ = θ' := le_antisymm (not_lt.1 (key h' h)) (not_lt.1 (key h h'))
    have h1 : P.dart e.1 = P.dart e'.1 := by
      have h2 : θ +ᵥ P.dart e.1 = θ +ᵥ P.dart e'.1 := h.2.1.trans h'.2.1.symm
      simpa [vadd_vadd] using congrArg (fun x => -θ +ᵥ x) h2
    exact ⟨congrArg _ (Subtype.ext (P.dart_inj _ _ e.2 e'.2 h1)), rfl⟩
  · exact absurd h' (key' h)
  · exact absurd h (key' h')
  · have h1 : (θ - θ') +ᵥ P.loop l = P.loop l' := by
      rw [sub_eq_neg_add, ← vadd_vadd, h.2, ← h'.2, vadd_vadd, neg_add_cancel, zero_vadd]
    obtain ⟨rfl, n, hn⟩ := (P.vadd_loop_iff _ _ _).1 h1
    refine ⟨rfl, ?_⟩
    have h2 := P.period_pos l
    have h3 : (n : ℝ) * P.period l < 1 * P.period l := by linarith [h.1.2, h'.1.1]
    have h4 : (-1 : ℝ) * P.period l < n * P.period l := by linarith [h.1.1, h'.1.2]
    have h5 : (n : ℝ) < 1 := lt_of_mul_lt_mul_right h3 h2.le
    have h6 : (-1 : ℝ) < n := lt_of_mul_lt_mul_right h4 h2.le
    have h7 : n = 0 := by
      have h8 : n < 1 := by exact_mod_cast h5
      have h9 : -1 < n := by exact_mod_cast h6
      omega
    rw [h7] at hn
    push_cast at hn
    linarith

/-- Points that are met at the same time on the same segment or closed component are equal. -/
theorem IsAt.eq {P : Placement o Q} {x x' : Q} {θ θ' : ℝ}
    {u u' : {d : D.Dart // o.out d = true} ⊕ Fin D.loops} (h : P.IsAt x θ u)
    (h' : P.IsAt x' θ' u') (hu : u = u') (hθ : θ = θ') : x = x' := by
  subst hu hθ
  rcases u with e | l
  · exact h.2.1.symm.trans h'.2.1
  · exact h.2.symm.trans h'.2

/-- The marking `m` has its marks at the points `p`: the end points of the diagram at their places;
the marks on a segment, in their order, behind its start and before its end; the marks on a closed
component without crossings, in their order, on one turn. -/
structure HasMarksAt (m : Marking D) (p : m.Mark o → Q) : Prop where
  /-- An end point of the diagram is at its place. -/
  boundary : ∀ q, p (m.boundaryMark o q) = P.dart (Sum.inr q)
  /-- The marks on a segment are met one after the other. -/
  segment : ∀ e : {d : D.Dart // o.out d = true}, ∃ θ : Fin (m.marks e.1) → ℝ, StrictMono θ ∧
    ∀ r, P.IsAt (p (m.arcMark o e r)) (θ r) (.inl e) ∧ p (m.arcMark o e r) ∉ Set.range P.dart
  /-- The marks on a closed component are met one after the other on one turn. -/
  loop : ∀ l, ∃ θ : Fin (m.loopMarks l) → ℝ, StrictMono θ ∧ (∀ r r', θ r < θ r' + P.period l) ∧
    ∀ r, θ r +ᵥ P.loop l = p (m.loopMark o l r)

/-- The points at which a segment or an arc stops: the places of the darts and of the marks. -/
def stops {ι : Type*} (p : ι → Q) : Set Q := Set.range P.dart ∪ Set.range p

/-- The points between the two ends of a segment, and those of the closed components without
crossings. -/
def inside : Set Q := {x | x ∉ Set.range P.dart ∧
  ((∃ e θ, P.IsAt x θ (.inl e)) ∨ ∃ l, ∃ θ : ℝ, θ +ᵥ P.loop l = x)}

/-- The points of the diagram. -/
def points : Set Q := Set.range P.dart ∪ P.inside

/-- On the way along the diagram one stops at marks only. -/
theorem stops_inter_inside {ι : Type*} (p : ι → Q) : P.stops p ∩ P.inside ⊆ Set.range p :=
  fun _ hx => hx.1.resolve_left hx.2.1

/-- After full turns on a closed component one is back. -/
theorem vadd_turns (l : Fin D.loops) (θ : ℝ) (n : ℤ) :
    (θ + n * P.period l) +ᵥ P.loop l = θ +ᵥ P.loop l := by
  rw [← vadd_vadd, (P.vadd_loop_iff l l _).2 ⟨rfl, n, rfl⟩]

namespace HasMarksAt

variable {P} {m : Marking D} {p : m.Mark o → Q} (h : P.HasMarksAt m p)
include h

/-- The time at which a mark is met on a segment that starts at the dart `d` and takes the time
`δ`. -/
noncomputable def time (d : D.Dart) (δ : ℝ) : m.Mark o → ℝ
  | .inl q => open Classical in if d = Sum.inr q then 0 else δ
  | .inr (.inl x) => (h.segment x.1).choose x.2
  | .inr (.inr x) => (h.loop x.1).choose x.2

/-- A mark on a segment is met at its time, which lies between those of the ends. -/
theorem isAt_arcMark (e : {d : D.Dart // o.out d = true}) (r : Fin (m.marks e.1)) (δ : ℝ) :
    P.IsAt (p (m.arcMark o e r)) (h.time e.1 δ (m.arcMark o e r)) (.inl e) :=
  ((h.segment e).choose_spec.2 r).1

/-- The marks on a segment are met between its start and its end. -/
theorem time_mem_Ioo {e : {d : D.Dart // o.out d = true}} {δ : ℝ} (hδ : 0 < δ)
    (hd : δ +ᵥ P.dart e.1 = P.dart (D.edge e.1)) (r : Fin (m.marks e.1)) :
    h.time e.1 δ (m.arcMark o e r) ∈ Set.Ioo 0 δ := by
  have h1 := h.isAt_arcMark e r δ
  refine ⟨h1.1, lt_of_le_of_ne (not_lt.1 fun h2 => h1.2.2 δ ⟨hδ, h2⟩ ⟨_, hd.symm⟩) fun h2 => ?_⟩
  refine ((h.segment e).choose_spec.2 r).2 ⟨D.edge e.1, ?_⟩
  rw [← hd, ← h1.2.1, h2]

/-- The marks on a segment are met one after the other. -/
theorem pairwise_time {e : {d : D.Dart // o.out d = true}} {δ : ℝ} (hδ : 0 < δ)
    (hd : δ +ᵥ P.dart e.1 = P.dart (D.edge e.1)) :
    (m.arcMarks o e).Pairwise fun y z => h.time e.1 δ y < h.time e.1 δ z := by
  have h2 := h.time_mem_Ioo hδ hd
  have h3 : (List.ofFn (m.arcMark o e)).Pairwise
      fun y z => h.time e.1 δ y < h.time e.1 δ z := by
    rw [List.pairwise_ofFn]
    exact fun r r' hr => (h.segment e).choose_spec.1 hr
  have h4 : ∀ q, e.1 = Sum.inr q → h.time e.1 δ (m.boundaryMark o q) = 0 := fun q hq => if_pos hq
  have h5 : ∀ q, D.edge e.1 = Sum.inr q → h.time e.1 δ (m.boundaryMark o q) = δ :=
    fun q hq => if_neg fun hq' => D.edge_ne e.1 (hq.trans hq'.symm)
  unfold Marking.arcMarks
  rw [List.pairwise_append, List.pairwise_append]
  refine ⟨⟨?_, h3, ?_⟩, ?_, ?_⟩
  · split <;> simp
  · intro y hy z hz
    obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hz
    split at hy
    · next q hq =>
      rw [List.mem_singleton.1 hy, h4 q hq]
      exact (h2 r).1
    · simp at hy
  · split <;> simp
  · intro y hy z hz
    have hz' : h.time e.1 δ z = δ := by
      split at hz
      · next q hq => rw [List.mem_singleton.1 hz, h5 q hq]
      · simp at hz
    rw [hz']
    rcases List.mem_append.1 hy with hy | hy
    · split at hy
      · next q hq => rwa [List.mem_singleton.1 hy, h4 q hq]
      · simp at hy
    · obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hy
      exact (h2 r).2

/-- A mark on a segment is met at its time, which lies between those of the ends. -/
theorem time_vadd {e : {d : D.Dart // o.out d = true}} {δ : ℝ} (hδ : 0 < δ)
    (hd : δ +ᵥ P.dart e.1 = P.dart (D.edge e.1)) {y : m.Mark o} (hy : y ∈ m.arcMarks o e) :
    h.time e.1 δ y +ᵥ P.dart e.1 = p y ∧
      (0 ≤ h.time e.1 δ y ∧ (e.1.isLeft = true → 0 < h.time e.1 δ y)) ∧
      h.time e.1 δ y ≤ δ ∧ ((D.edge e.1).isLeft = true → h.time e.1 δ y < δ) := by
  rcases (mem_arcMarks_iff _ _ _ _).1 hy with ⟨q, hq, rfl⟩ | ⟨r, rfl⟩ | ⟨q, hq, rfl⟩
  · have h1 : h.time e.1 δ (m.boundaryMark o q) = 0 := if_pos hq
    rw [h1, zero_vadd, hq, h.boundary]
    exact ⟨rfl, ⟨le_rfl, fun h => by simp at h⟩, hδ.le, fun _ => hδ⟩
  · have h1 := h.time_mem_Ioo hδ hd r
    exact ⟨(h.isAt_arcMark e r δ).2.1, ⟨h1.1.le, fun _ => h1.1⟩, h1.2.le, fun _ => h1.2⟩
  · have h1 : h.time e.1 δ (m.boundaryMark o q) = δ :=
      if_neg fun hq' => D.edge_ne e.1 (hq.trans hq'.symm)
    rw [h1, hd, hq, h.boundary]
    exact ⟨rfl, ⟨hδ.le, fun _ => hδ⟩, le_rfl, fun h => by simp at h⟩

/-- Between two times on a segment there is a stop only if there is a mark. -/
theorem runs_segment {S : Set Q} (hS : S ∩ P.inside ⊆ Set.range p)
    {e : {d : D.Dart // o.out d = true}} {δ : ℝ}
    (hd : ∀ θ ∈ Set.Ioo 0 δ, θ +ᵥ P.dart e.1 ∉ Set.range P.dart) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s < t) (ht : t ≤ δ) (hm : ∀ y ∈ m.arcMarks o e, h.time e.1 δ y ∉ Set.Ioo s t) :
    Runs S (s +ᵥ P.dart e.1) (t +ᵥ P.dart e.1) := by
  refine runs_of_lt hst fun θ hθ h' => ?_
  have hθ' : θ ∈ Set.Ioo 0 δ := ⟨hs.trans_lt hθ.1, hθ.2.trans_le ht⟩
  have h1 : P.IsAt (θ +ᵥ P.dart e.1) θ (.inl e) :=
    ⟨hθ'.1, rfl, fun θ' hθ'' => hd θ' ⟨hθ''.1, hθ''.2.trans hθ'.2⟩⟩
  obtain ⟨q | ⟨e', r⟩ | ⟨l, r⟩, hy⟩ := hS ⟨h', hd θ hθ', Or.inl ⟨e, θ, h1⟩⟩
  · exact hd θ hθ' ⟨_, (h.boundary q).symm.trans hy⟩
  · rw [← hy] at h1
    obtain ⟨h2, h3⟩ := (h.isAt_arcMark e' r δ).unique h1
    obtain rfl : e' = e := Sum.inl.inj h2
    exact hm _ ((mem_arcMarks_iff _ _ _ _).2 (Or.inr (Or.inl ⟨r, rfl⟩))) (h3 ▸ hθ)
  · exact P.vadd_loop_ne l _ e.1 (sub_vadd_of_eq (((h.loop l).choose_spec.2.2 r).trans hy))

/-- From a dart at which a segment starts at a crossing one comes first to the mark next to it. -/
theorem runs_nearMark_of_out {S : Set Q} (hS : S ∩ P.inside ⊆ Set.range p)
    {x : D.Crossing × ZMod 4} (hx : o.out (Sum.inl x) = true) :
    Runs S (P.dart (Sum.inl x)) (p (m.nearMark o (Sum.inl x))) := by
  obtain ⟨δ, hδ, h1, h2⟩ := P.runs _ hx
  have h3 := h.time_vadd (e := ⟨_, hx⟩) hδ h1 (List.head_mem (m.arcMarks_ne_nil o ⟨_, hx⟩))
  have h4 := h.runs_segment hS (e := ⟨_, hx⟩) h2 le_rfl (h3.2.1.2 rfl) h3.2.2.1 fun y hy hy' =>
    hy'.2.not_ge (((h.pairwise_time (e := ⟨_, hx⟩) hδ h1).imp
      le_of_lt).rel_head_of_rel_head_head hy le_rfl)
  rw [zero_vadd, h3.1] at h4
  rwa [m.nearMark_start o ⟨_, hx⟩]

/-- From the mark next to a dart at which a segment ends at a crossing one comes first to that
crossing. -/
theorem runs_nearMark_of_not_out {S : Set Q} (hS : S ∩ P.inside ⊆ Set.range p)
    {x : D.Crossing × ZMod 4} (hx : o.out (Sum.inl x) = false) :
    Runs S (p (m.nearMark o (Sum.inl x))) (P.dart (Sum.inl x)) := by
  obtain ⟨e, he⟩ : ∃ e : {d : D.Dart // o.out d = true}, D.edge e.1 = Sum.inl x :=
    ⟨⟨D.edge (Sum.inl x), by rw [o.out_edge, hx]; rfl⟩, D.edge_edge _⟩
  obtain ⟨δ, hδ, h1, h2⟩ := P.runs _ e.2
  have h3 := h.time_vadd hδ h1 (List.getLast_mem (m.arcMarks_ne_nil o e))
  have h4 := h.runs_segment hS h2 h3.2.1.1 (h3.2.2.2 (by rw [he]; rfl)) le_rfl fun y hy hy' =>
    hy'.1.not_ge (((h.pairwise_time hδ h1).imp
      le_of_lt).rel_getLast_of_rel_getLast_getLast hy le_rfl)
  rw [h1, h3.1, he] at h4
  rwa [← he, m.nearMark_edge o e, he]

/-- From a mark on a closed component without crossings one comes first to the next one. -/
theorem runs_finRotate {S : Set Q} (hS : S ∩ P.inside ⊆ Set.range p) (l : Fin D.loops)
    (r : Fin (m.loopMarks l)) :
    Runs S (p (m.loopMark o l r)) (p (m.loopMark o l (finRotate _ r))) := by
  obtain ⟨f, hf, hf', h1⟩ := h.loop l
  set T := P.period l with hT
  have hT0 : 0 < T := P.period_pos l
  have h2 : ∀ θ : ℝ, θ +ᵥ P.loop l ∈ S → ∃ r, ∃ n : ℤ, θ = f r + n * T := by
    have key : ∀ {θ θ' : ℝ} {l'}, θ' +ᵥ P.loop l' = θ +ᵥ P.loop l → l = l' ∧
        ∃ n : ℤ, θ - θ' = n * T := fun hθ => (P.vadd_loop_iff _ _ _).1 (sub_vadd_of_eq hθ.symm)
    intro θ hθ
    obtain ⟨q | ⟨e, r⟩ | ⟨l', r⟩, hy⟩ := hS ⟨hθ, fun ⟨d, hd⟩ => P.vadd_loop_ne l θ d hd.symm,
      Or.inr ⟨l, θ, rfl⟩⟩
    · exact absurd (hy.symm.trans (h.boundary q)) (P.vadd_loop_ne l θ _)
    · exact absurd (sub_vadd_of_eq (hy.symm.trans (h.isAt_arcMark e r 0).2.1.symm))
        (P.vadd_loop_ne l _ e.1)
    · obtain ⟨g, -, -, h3⟩ := h.loop l'
      obtain ⟨rfl, -⟩ := key ((h3 r).trans hy)
      obtain ⟨-, n, hn⟩ := key ((h1 r).trans hy)
      exact ⟨r, n, by linarith⟩
  rcases finRotate_eq r with h3 | ⟨h3, h4⟩
  · have hlt : f r < f (finRotate _ r) := hf (Fin.lt_def.2 (by omega))
    have h5 := runs_of_lt (S := S) (x := P.loop l) hlt fun θ hθ h => by
      obtain ⟨r', n, rfl⟩ := h2 θ h
      have hn : n = 0 := by
        have h6 : (n : ℝ) * T < 1 * T := by linarith [hθ.2, hf' (finRotate _ r) r']
        have h7 : (-1 : ℝ) * T < n * T := by linarith [hθ.1, hf' r' r]
        have h8 : n < 1 := by exact_mod_cast lt_of_mul_lt_mul_right h6 hT0.le
        have h9 : -1 < n := by exact_mod_cast lt_of_mul_lt_mul_right h7 hT0.le
        omega
      rw [hn] at hθ
      simp only [Int.cast_zero, zero_mul, add_zero] at hθ
      have h6 := Fin.lt_def.1 (hf.lt_iff_lt.1 hθ.1)
      have h7 := Fin.lt_def.1 (hf.lt_iff_lt.1 hθ.2)
      omega
    rwa [h1, h1] at h5
  · have hlt : f r < f (finRotate _ r) + (1 : ℤ) * T := by
      push_cast
      linarith [hf' r (finRotate _ r)]
    have h5 := runs_of_lt (S := S) (x := P.loop l) hlt fun θ hθ h => by
      obtain ⟨r', n, rfl⟩ := h2 θ h
      have h6 : f (finRotate _ r) ≤ f r' := hf.monotone (Fin.le_def.2 (by omega))
      have h7 : f r' ≤ f r := hf.monotone (Fin.le_def.2 (by have := r'.2; omega))
      have h8 : (n : ℝ) * T < (1 : ℤ) * T := by linarith [hθ.2]
      have h9 : (0 : ℝ) * T < n * T := by linarith [hθ.1]
      have h10 : n < 1 := by exact_mod_cast lt_of_mul_lt_mul_right h8 hT0.le
      have h11 : 0 < n := by exact_mod_cast lt_of_mul_lt_mul_right h9 hT0.le
      omega
    rwa [P.vadd_turns, h1, h1] at h5

/-- An arc leads from a mark to the mark to which one comes first. -/
theorem runs_of_mem_arcs {S : Set Q} (hS : S ∩ P.inside ⊆ Set.range p) {y z : m.Mark o}
    (hyz : (y, z) ∈ m.arcs o) : Runs S (p y) (p z) := by
  rcases (TangleCobordism.mem_arcs_iff _ _).1 hyz with ⟨e, hyz⟩ | ⟨l, r, hyz⟩
  · obtain ⟨δ, hδ, h1, h2⟩ := P.runs _ e.2
    obtain ⟨hy, hz, hlt, h3⟩ := lt_of_mem_zip_tail _ (h.pairwise_time hδ h1) hyz
    have h4 := h.time_vadd hδ h1 hy
    have h5 := h.time_vadd hδ h1 hz
    have h6 := h.runs_segment hS h2 h4.2.1.1 hlt h5.2.2.1 h3
    rwa [h4.1, h5.1] at h6
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hyz
    exact h.runs_finRotate hS l r

/-- Different marks are at different points. -/
theorem injective : Function.Injective p := by
  have h1 : ∀ e r d, p (m.arcMark o e r) ≠ P.dart d := fun e r d hd =>
    ((h.segment e).choose_spec.2 r).2 ⟨d, hd.symm⟩
  have h2 : ∀ l r, ∃ θ : ℝ, θ +ᵥ P.loop l = p (m.loopMark o l r) := fun l r =>
    ⟨_, (h.loop l).choose_spec.2.2 r⟩
  have h3 : ∀ l r d, p (m.loopMark o l r) ≠ P.dart d := fun l r d hd =>
    (h2 l r).elim fun θ hθ => P.vadd_loop_ne l θ d (hθ.trans hd)
  have h4 : ∀ e r l r', p (m.arcMark o e r) ≠ p (m.loopMark o l r') := fun e r l r' he =>
    (h2 l r').elim fun θ hθ => P.vadd_loop_ne l _ e.1
      (sub_vadd_of_eq (hθ.trans (he.symm.trans (h.isAt_arcMark e r 0).2.1.symm)))
  rintro (q | ⟨e, r⟩ | ⟨l, r⟩) (q' | ⟨e', r'⟩ | ⟨l', r'⟩) hy
  · exact congrArg Sum.inl (Sum.inr.inj (P.dart_boundary q' _
      ((h.boundary q).symm.trans (hy.trans (h.boundary q')))))
  · exact absurd (hy.symm.trans (h.boundary q)) (h1 e' r' _)
  · exact absurd (hy.symm.trans (h.boundary q)) (h3 l' r' _)
  · exact absurd (hy.trans (h.boundary q')) (h1 e r _)
  · have h5 := h.isAt_arcMark e r 0
    rw [show p (m.arcMark o e r) = p (m.arcMark o e' r') from hy] at h5
    obtain ⟨h6, h7⟩ := h5.unique (h.isAt_arcMark e' r' 0)
    obtain rfl : e = e' := Sum.inl.inj h6
    obtain rfl : r = r' := (h.segment e).choose_spec.1.injective h7
    rfl
  · exact absurd hy (h4 e r l' r')
  · exact absurd (hy.trans (h.boundary q')) (h3 l r _)
  · exact absurd hy.symm (h4 e' r' l r)
  · obtain ⟨θ, hθ⟩ := h2 l' r'
    obtain ⟨f, hf, hf', h5⟩ := h.loop l
    obtain ⟨rfl, -⟩ := (P.vadd_loop_iff _ _ _).1 (sub_vadd_of_eq ((h5 r).trans (hy.trans hθ.symm)))
    obtain ⟨-, n, hn⟩ := (P.vadd_loop_iff _ _ _).1 (sub_vadd_of_eq ((h5 r).trans (hy.trans
      (h5 r').symm)))
    have hT := P.period_pos l
    have h6 : (n : ℝ) * P.period l < 1 * P.period l := by linarith [hf' r r']
    have h7 : (-1 : ℝ) * P.period l < n * P.period l := by linarith [hf' r' r]
    have h8 : n < 1 := by exact_mod_cast lt_of_mul_lt_mul_right h6 hT.le
    have h9 : -1 < n := by exact_mod_cast lt_of_mul_lt_mul_right h7 hT.le
    obtain rfl : n = 0 := by omega
    obtain rfl : r = r' := hf.injective (by simpa [sub_eq_zero] using hn)
    rfl

/-- A mark that is not an end point is between the ends of a segment, or on a closed component. -/
theorem mem_inside (z) : p (.inr z) ∈ P.inside := by
  rcases z with ⟨e, r⟩ | ⟨l, r⟩
  · exact ⟨((h.segment e).choose_spec.2 r).2, Or.inl ⟨e, _, h.isAt_arcMark e r 0⟩⟩
  · obtain ⟨f, -, -, h1⟩ := h.loop l
    exact ⟨fun ⟨d, hd⟩ => P.vadd_loop_ne l _ d ((h1 r).trans hd.symm), Or.inr ⟨l, _, h1 r⟩⟩

/-- The marks are points of the diagram. -/
theorem mem_points (y : m.Mark o) : p y ∈ P.points := by
  rcases y with q | z
  · exact Or.inl ⟨_, (h.boundary q).symm⟩
  · exact Or.inr (h.mem_inside z)

/-- Every point of the diagram is on the way from or to a mark or a crossing, if every closed
component without crossings has a mark. -/
theorem exists_vadd (hl : ∀ l, 0 < m.loopMarks l) {x : Q} (hx : x ∈ P.points) :
    ∃ θ : ℝ, (∃ y, θ +ᵥ x = p y) ∨ ∃ c, θ +ᵥ x = P.dart (Sum.inl c) := by
  have key : ∀ d, (∃ y, P.dart d = p y) ∨ ∃ c, P.dart d = P.dart (Sum.inl c) := by
    rintro (c | q)
    · exact Or.inr ⟨c, rfl⟩
    · exact Or.inl ⟨_, (h.boundary q).symm⟩
  rcases hx with ⟨d, rfl⟩ | ⟨-, ⟨e, θ, -, h1, -⟩ | ⟨l, θ, h1⟩⟩
  · exact ⟨0, by simpa only [zero_vadd] using key d⟩
  · exact ⟨0 - θ, by simpa only [sub_vadd_of_eq ((zero_vadd ℝ x).trans h1.symm)] using key e.1⟩
  · obtain ⟨f, -, -, h2⟩ := h.loop l
    exact ⟨f ⟨0, hl l⟩ - θ, Or.inl ⟨m.loopMark o l ⟨0, hl l⟩, by
      rw [← h1, vadd_vadd, sub_add_cancel, h2]⟩⟩

/-- No mark is at a crossing. -/
theorem ne_dart (y : m.Mark o) (x : D.Crossing × ZMod 4) : p y ≠ P.dart (Sum.inl x) := by
  rcases y with q | z
  · exact fun hy => by simpa using P.dart_boundary q _ (hy.symm.trans (h.boundary q))
  · exact fun hy => (h.mem_inside z).1 ⟨_, hy.symm⟩

/-- The mark next to a dart at which a segment starts at a crossing is the one to which one comes
first. -/
theorem nearMark_eq_iff_of_out {x : D.Crossing × ZMod 4} (hx : o.out (Sum.inl x) = true)
    {y : m.Mark o} : m.nearMark o (Sum.inl x) = y ↔
      Runs (P.stops p) (P.dart (Sum.inl x)) (p y) :=
  ⟨fun hy => hy ▸ h.runs_nearMark_of_out (P.stops_inter_inside p) hx, fun hy => h.injective
    ((h.runs_nearMark_of_out (P.stops_inter_inside p) hx).right_unique hy (Or.inr ⟨_, rfl⟩)
      (Or.inr ⟨_, rfl⟩))⟩

/-- The mark next to a dart at which a segment ends at a crossing is the one from which one comes
first to that crossing. -/
theorem nearMark_eq_iff_of_not_out {x : D.Crossing × ZMod 4} (hx : o.out (Sum.inl x) = false)
    {y : m.Mark o} : m.nearMark o (Sum.inl x) = y ↔
      Runs (P.stops p) (p y) (P.dart (Sum.inl x)) :=
  ⟨fun hy => hy ▸ h.runs_nearMark_of_not_out (P.stops_inter_inside p) hx, fun hy => h.injective
    ((h.runs_nearMark_of_not_out (P.stops_inter_inside p) hx).left_unique hy (Or.inr ⟨_, rfl⟩)
      (Or.inr ⟨_, rfl⟩))⟩

/-- The arcs lead from each mark to the one to which one comes first, if it is a mark and the
diagram does not end before. -/
theorem mem_arcs_iff {y z : m.Mark o} : (y, z) ∈ m.arcs o ↔ Runs (P.stops p) (p y) (p z) ∧
    ∀ q, y = m.boundaryMark o q → o.out (Sum.inr q) = true := by
  have hS := P.stops_inter_inside p
  refine ⟨fun hy => ⟨h.runs_of_mem_arcs hS hy, ?_⟩, ?_⟩
  · rintro q rfl
    exact out_of_mem_arcs m o hy
  · rintro ⟨h1, hy⟩
    rcases exists_mem_arcs m o y with ⟨z', h2⟩ | ⟨x, hx, h2⟩ | ⟨q, hq, rfl⟩
    · rwa [h.injective (h1.right_unique (h.runs_of_mem_arcs hS h2) (Or.inr ⟨_, rfl⟩)
        (Or.inr ⟨_, rfl⟩))]
    · have h3 := h.runs_nearMark_of_not_out hS hx
      rw [h2] at h3
      have h4 := h3.right_unique h1 (Or.inl ⟨_, rfl⟩) (Or.inr ⟨_, rfl⟩)
      rcases z with q | ⟨e, r⟩ | ⟨l, r⟩
      · exact absurd (P.dart_boundary q _ (h4.trans (h.boundary q))) (by simp)
      · exact absurd ⟨_, h4⟩ ((h.segment e).choose_spec.2 r).2
      · obtain ⟨f, -, -, h5⟩ := h.loop l
        exact absurd ((h5 r).trans h4.symm) (P.vadd_loop_ne l _ _)
    · rw [hy q rfl] at hq
      simp at hq

end HasMarksAt

end Placement

end FurtherTheorems.TangleCobordism
