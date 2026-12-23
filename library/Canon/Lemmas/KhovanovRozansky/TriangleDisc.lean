import Canon.Lemmas.KhovanovRozansky.ForgetBijective
import Canon.Lemmas.KhovanovRozansky.TriangleSlide

/-!
# The disc of a third Reidemeister move

For a step of a movie that is a Reidemeister move, the map on Khovanov-Rozansky homology is that of
an isomorphism inside the disc where the move takes place.  A third move that takes every dart of
the first diagram to a dart of the second determines this disc: any two matchings of marked
diagrams that it makes have the same crossings, edges and circles outside.

## Main definitions

* `KhovanovRozansky.FollowsDarts`: under a step every dart goes to one dart.
* `KhovanovRozansky.DiscMatching.HasTriangle`: what a matching has inside is a triangle.

## Main results

* `KhovanovRozansky.DiscMatching.HasTriangle.isSlide`: such a matching slides a strand across a
  crossing.
* `KhovanovRozansky.DiscMatching.hasDiscOf_of_numCrossings_eq`: a third move has one disc.
-/

namespace KhovanovRozansky

open Diagram TriangleSlide

variable {X Y : Σ P : PD, P.Orientation}

/-! ### Marks on a segment -/

/-- The start of the segment of a dart. -/
def segmentStart (X : Σ P : PD, P.Orientation) (d : X.1.Dart) : X.1.Dart :=
  if X.2.out d = true then d else X.1.edge d

/-- A segment has two darts, one at each end. -/
theorem eq_or_eq_edge_of_segmentStart_eq {d e : X.1.Dart}
    (h : segmentStart X d = segmentStart X e) : d = e ∨ d = X.1.edge e := by
  unfold segmentStart at h
  split_ifs at h
  · exact .inl h
  · exact .inr h
  · exact .inr (by rw [← h, X.1.edge_edge])
  · exact .inl (by rw [← X.1.edge_edge d, h, X.1.edge_edge])

/-- The two darts of a segment have one start. -/
theorem segmentStart_edge (d : X.1.Dart) : segmentStart X (X.1.edge d) = segmentStart X d := by
  unfold segmentStart
  rw [X.2.out_edge]
  cases h : X.2.out d <;> simp [X.1.edge_edge]

namespace LinkMarking

variable (m : LinkMarking X)

/-- The mark next to a dart lies on its segment. -/
theorem markLocation_markAt (d : X.1.Dart) :
    m.markLocation (m.markAt d) = .inl (segmentStart X d) := by
  unfold markAt Marking.nearMark segmentStart
  by_cases h : X.2.out d = true
  · have h' : (linkOrientation X.1 X.2).out (.inl d) = true := h
    rw [dif_pos h', if_pos h]
    obtain ⟨r, hr⟩ := exists_eq_arcMark m (List.head_mem (m.arcMarks_ne_nil _ ⟨.inl d, h'⟩))
    exact congrArg m.markLocation hr
  · have h' : ¬(linkOrientation X.1 X.2).out (.inl d) = true := h
    rw [dif_neg h', if_neg h]
    obtain ⟨r, hr⟩ := exists_eq_arcMark m (List.getLast_mem (m.arcMarks_ne_nil _ _))
    exact congrArg m.markLocation hr

/-- A mark is told by its segment or component and its place there. -/
theorem mark_ext {x y : m.MarkVar} (h : m.markLocation x = m.markLocation y)
    (h' : m.markPlace x = m.markPlace y) : x = y := by
  rcases x with p | ⟨⟨⟨d | p, hd⟩, r⟩ | ⟨l, r⟩⟩
  · exact (IsEmpty.false p).elim
  · rcases y with p | ⟨⟨⟨d' | p, hd'⟩, r'⟩ | ⟨l', r'⟩⟩
    · exact (IsEmpty.false p).elim
    · obtain rfl : d = d' := Sum.inl_injective h
      obtain rfl : r = r' := Fin.ext h'
      rfl
    · exact (IsEmpty.false p).elim
    · exact absurd h Sum.inl_ne_inr
  · exact (IsEmpty.false p).elim
  · rcases y with p | ⟨⟨⟨d' | p, hd'⟩, r'⟩ | ⟨l', r'⟩⟩
    · exact (IsEmpty.false p).elim
    · exact absurd h Sum.inr_ne_inl
    · exact (IsEmpty.false p).elim
    · obtain rfl : l = l' := Sum.inr_injective h
      obtain rfl : r = r' := Fin.ext h'
      rfl

/-- Darts with one mark next to them are on one segment. -/
theorem segmentStart_eq_of_markAt_eq {d e : X.1.Dart} (h : m.markAt d = m.markAt e) :
    segmentStart X d = segmentStart X e :=
  Sum.inl_injective (β := Fin X.1.loops) (by
    rw [← m.markLocation_markAt, ← m.markLocation_markAt, h])

/-- The two marks of an arc lie on one segment or component. -/
theorem markLocation_eq_of_mem {x y : m.MarkVar} (h : (x, y) ∈ m.linkArcs) :
    m.markLocation x = m.markLocation y := by
  rcases m.mem_linkArcs_iff.1 h with ⟨⟨d | p, hd⟩, r, r', -, e⟩ | ⟨l, r, e⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    rfl
  · exact (IsEmpty.false p).elim
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    rfl

/-- Between two marks of one segment there is a mark after the first one, and an arc to it. -/
theorem exists_mem_linkArcs {x y : m.MarkVar} {d : X.1.Dart} (hx : m.markLocation x = .inl d)
    (hy : m.markLocation y = .inl d) (h : m.markPlace x < m.markPlace y) :
    ∃ z, (x, z) ∈ m.linkArcs ∧ m.markLocation z = .inl d ∧ m.markPlace z = m.markPlace x + 1 := by
  rcases x with p | ⟨⟨⟨d' | p, hd⟩, r⟩ | ⟨l, r⟩⟩
  · exact (IsEmpty.false p).elim
  · obtain rfl : d' = d := Sum.inl_injective hx
    rcases y with p | ⟨⟨⟨d' | p, hd'⟩, r'⟩ | ⟨l', r'⟩⟩
    · exact (IsEmpty.false p).elim
    · obtain rfl : d' = _ := Sum.inl_injective hy
      have hr : (r : ℕ) + 1 < m.marks (.inl d') := lt_of_le_of_lt (Nat.succ_le_of_lt h) r'.2
      exact ⟨m.arcMark (linkOrientation X.1 X.2) ⟨.inl d', hd⟩ ⟨r + 1, hr⟩,
        m.mem_linkArcs_iff.2 (.inl ⟨_, r, ⟨r + 1, hr⟩, rfl, rfl⟩), rfl, rfl⟩
    · exact (IsEmpty.false p).elim
    · exact absurd hy Sum.inr_ne_inl
  · exact (IsEmpty.false p).elim
  · exact absurd hx Sum.inr_ne_inl

/-- The segments of the marks are named by the darts where they start. -/
theorem out_of_markLocation {x : m.MarkVar} {d : X.1.Dart} (h : m.markLocation x = .inl d) :
    X.2.out d = true := by
  rcases x with p | ⟨⟨⟨d' | p, hd⟩, r⟩ | ⟨l, r⟩⟩
  · exact (IsEmpty.false p).elim
  · obtain rfl : d' = d := Sum.inl_injective h
    exact hd
  · exact (IsEmpty.false p).elim
  · exact absurd h Sum.inr_ne_inl

end LinkMarking

namespace DiscMatching

variable {L : DiscMatching X Y}
  (hout : ∀ r r', r' ∈ L.positions r → L.marking.kind r = L.marking'.kind r' ∧
    List.Forall₂ (fun x x' => x' ∈ L.marks x) (L.marking.ends r) (L.marking'.ends r'))

include hout

/-- The marks of a matched arc go to two marks on one segment or component. -/
theorem exists_mem_marks_of_arc {x y : L.marking.MarkVar} (h : (x, y) ∈ L.marking.linkArcs)
    (harcs : ∀ a, L.positions (.inr (.inl a)) ≠ none) :
    ∃ x' y', x' ∈ L.marks x ∧ y' ∈ L.marks y ∧
      L.marking'.markLocation x' = L.marking'.markLocation y' := by
  obtain ⟨a, ha⟩ := List.mem_iff_get.1 h
  obtain ⟨r', hr⟩ := Option.ne_none_iff_exists'.1 (harcs a)
  obtain ⟨hk, he⟩ := hout _ _ hr
  rcases r' with c | b | q
  · cases hk
  · have he' : List.Forall₂ (fun x x' => x' ∈ L.marks x)
        [(L.marking.linkArcs.get a).1, (L.marking.linkArcs.get a).2]
        [(L.marking'.linkArcs.get b).1, (L.marking'.linkArcs.get b).2] := he
    rw [ha] at he'
    simp only [List.forall₂_cons, List.forall₂_nil_right_iff, and_true] at he'
    exact ⟨_, _, he'.1, he'.2, L.marking'.markLocation_eq_of_mem (List.get_mem _ b)⟩
  · cases hk

/-- When all arcs are matched, the marks of a segment go to one segment or component. -/
theorem exists_mem_marks_of_segment (harcs : ∀ a, L.positions (.inr (.inl a)) ≠ none)
    {d : X.1.Dart} {x y : L.marking.MarkVar} (hx : L.marking.markLocation x = .inl d)
    (hy : L.marking.markLocation y = .inl d) {x' : L.marking'.MarkVar} (hx' : x' ∈ L.marks x) :
    ∃ y' ∈ L.marks y, L.marking'.markLocation y' = L.marking'.markLocation x' := by
  have key : ∀ (k : ℕ) (x y : L.marking.MarkVar), L.marking.markLocation x = .inl d →
      L.marking.markLocation y = .inl d → L.marking.markPlace y = L.marking.markPlace x + k →
      (∀ x' ∈ L.marks x, ∃ y' ∈ L.marks y,
        L.marking'.markLocation y' = L.marking'.markLocation x') ∧
      ∀ y' ∈ L.marks y, ∃ x' ∈ L.marks x,
        L.marking'.markLocation x' = L.marking'.markLocation y' := by
    intro k
    induction k with
    | zero =>
      intro x y hx hy h
      obtain rfl := L.marking.mark_ext (hx.trans hy.symm) h.symm
      exact ⟨fun x' h => ⟨x', h, rfl⟩, fun x' h => ⟨x', h, rfl⟩⟩
    | succ k ih =>
      intro x y hx hy h
      obtain ⟨z, hz, hzd, hzp⟩ := L.marking.exists_mem_linkArcs hx hy (by omega)
      obtain ⟨x₁, z₁, hx₁, hz₁, e⟩ := exists_mem_marks_of_arc hout hz harcs
      obtain ⟨i₁, i₂⟩ := ih z y hzd hy (by omega)
      refine ⟨fun x' hx' => ?_, fun y' hy' => ?_⟩
      · obtain rfl := Option.mem_unique hx₁ hx'
        obtain ⟨y', hy', e'⟩ := i₁ z₁ hz₁
        exact ⟨y', hy', e'.trans e.symm⟩
      · obtain ⟨z', hz', e'⟩ := i₂ y' hy'
        obtain rfl := Option.mem_unique hz₁ hz'
        exact ⟨x₁, hx₁, e.trans e'⟩
  rcases le_total (L.marking.markPlace x) (L.marking.markPlace y) with h | h
  · exact (key _ x y hx hy (Nat.add_sub_cancel' h).symm).1 x' hx'
  · exact (key _ y x hy hx (Nat.add_sub_cancel' h).symm).2 x' hx'

end DiscMatching

/-! ### A triangle inside -/

namespace DiscMatching

/-- What the matching has inside is the triangle `a` of the first diagram: its corners and one mark
on each of its sides. -/
structure HasTriangle (L : DiscMatching X Y) (a : ZMod 3 → X.1.Dart) : Prop
    extends IsTriangle X.1 a where
  crossing_iff : ∀ c, L.positions (.inl c) = none ↔ ∃ i, (a i).1 = c
  arc : ∀ r, L.positions (.inr (.inl r)) ≠ none
  exists_eq_markAt : ∀ x, L.marks x = none → ∃ i, x = L.marking.markAt (a i)
  markAt_iff : ∀ d, L.marks (L.marking.markAt d) = none ↔ ∃ i, d = a i ∨ d = X.1.edge (a i)

variable {L : DiscMatching X Y}

/-- A matching that bounds a face with three corners has a triangle inside. -/
theorem BoundsFace.exists_hasTriangle (h : L.BoundsFace 3)
    (hout : ∀ r r', r' ∈ L.positions r → L.marking.kind r = L.marking'.kind r' ∧
      List.Forall₂ (fun x x' => x' ∈ L.marks x) (L.marking.ends r) (L.marking'.ends r')) :
    ∃ a, L.HasTriangle a := by
  obtain ⟨⟨hc, ha, hm⟩, d, hd, hin, hinj⟩ := h
  let f : X.1.Dart → X.1.Dart := fun x => X.1.rot (X.1.edge x)
  let a : ZMod 3 → X.1.Dart := fun i => f^[i.val] d
  have hT : IsTriangle X.1 a := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · change f (f^[i.val] d) = f^[(i + 1).val] d
      rw [← Function.iterate_succ_apply' f]
      rcases (by decide : ∀ i : ZMod 3, i.val.succ = (i + 1).val ∨ i.val.succ = 3 ∧
        (i + 1).val = 0) i with hi | ⟨hi, hi'⟩
      · rw [hi]
      · rw [hi, hi']
        exact hd
    · exact ZMod.val_injective 3 (hinj (ZMod.val_lt i) (ZMod.val_lt j) hij)
  have harcs : ∀ r, L.positions (.inr (.inl r)) ≠ none := fun r hr =>
    (Finite.card_eq_zero_iff.1 ha).false ⟨r, hr⟩
  have hseg : ∀ i j, segmentStart X (a i) = segmentStart X (a j) → i = j := fun i j hij => by
    rcases eq_or_eq_edge_of_segmentStart_eq hij with e | e
    · exact hT.injective (congrArg Prod.fst e)
    · have h0 := hT.injective ((congrArg Prod.fst e).trans (hT.edge_fst j))
      have h1 := hT.rot_edge j
      rw [← e, h0] at h1
      exact absurd h1 (X.1.rot_ne _)
  have hcr : ∀ c, L.positions (.inl c) = none ↔ ∃ i, (a i).1 = c := fun c => by
    have hb := Function.Injective.bijective_of_nat_card_le
      (f := fun i => (⟨(a i).1, (hin _ (ZMod.val_lt i)).1⟩ :
        {c : X.1.Crossing // L.positions (.inl c) = none}))
      (fun i j hij => hT.injective (congrArg Subtype.val hij)) (by rw [hc, Nat.card_zmod])
    refine ⟨fun hc => ?_, ?_⟩
    · obtain ⟨i, hi⟩ := hb.2 ⟨c, hc⟩
      exact ⟨i, congrArg Subtype.val hi⟩
    · rintro ⟨i, rfl⟩
      exact (hin _ (ZMod.val_lt i)).1
  have hmk : ∀ x, L.marks x = none → ∃ i, x = L.marking.markAt (a i) := fun x hx => by
    have : Finite {x // L.marks x = none} := Nat.finite_of_card_ne_zero (by rw [hm]; decide)
    have hb := Function.Injective.bijective_of_nat_card_le
      (f := fun i => (⟨L.marking.markAt (a i), (hin _ (ZMod.val_lt i)).2⟩ :
        {x // L.marks x = none}))
      (fun i j hij => hseg i j (L.marking.segmentStart_eq_of_markAt_eq (congrArg Subtype.val hij)))
      (by rw [hm, Nat.card_zmod])
    obtain ⟨i, hi⟩ := hb.2 ⟨x, hx⟩
    exact ⟨i, (congrArg Subtype.val hi).symm⟩
  refine ⟨a, hT, hcr, harcs, hmk, fun e => ⟨fun he => ?_, ?_⟩⟩
  · obtain ⟨i, hi⟩ := hmk _ he
    exact ⟨i, eq_or_eq_edge_of_segmentStart_eq (L.marking.segmentStart_eq_of_markAt_eq hi)⟩
  · rintro ⟨i, rfl | rfl⟩
    · exact (hin _ (ZMod.val_lt i)).2
    · by_contra hne
      obtain ⟨x', hx'⟩ := Option.ne_none_iff_exists'.1 hne
      obtain ⟨y', hy', -⟩ := exists_mem_marks_of_segment hout harcs
        (L.marking.markLocation_markAt _) ((L.marking.markLocation_markAt (a i)).trans
          (congrArg Sum.inl (segmentStart_edge _).symm)) hx'
      rw [(hin _ (ZMod.val_lt i)).2] at hy'
      cases hy'

end DiscMatching

/-- Under the step `s` every dart goes to one dart, `σ` being an embedding of oriented crossings. -/
structure FollowsDarts (s : Knot.MovieStep X Y) (σ : X.1.Dart → Y.1.Dart) : Prop where
  dart_iff : ∀ d d', s.dart d d' ↔ d' = σ d
  rot : ∀ d, σ (X.1.rot d) = Y.1.rot (σ d)
  injective : Function.Injective σ
  out : ∀ d, Y.2.out (σ d) = X.2.out d

namespace FollowsDarts

variable {s : Knot.MovieStep X Y} {σ : X.1.Dart → Y.1.Dart} (hσ : FollowsDarts s σ)

include hσ

/-- The darts of a crossing keep their order. -/
theorem apply_add (d : X.1.Dart) (k : ZMod 4) : σ (d.1, d.2 + k) = ((σ d).1, (σ d).2 + k) := by
  have h : ∀ d : X.1.Dart, σ (d.1, d.2 + 1) = ((σ d).1, (σ d).2 + 1) := hσ.rot
  have h2 : ∀ (d : X.1.Dart) (k : ZMod 4), σ (d.1, d.2 + k) = ((σ d).1, (σ d).2 + k) →
      σ (d.1, d.2 + (k + 1)) = ((σ d).1, (σ d).2 + (k + 1)) := fun d k hk => by
    rw [← add_assoc, ← add_assoc, h (d.1, d.2 + k), hk]
  have h0 : σ (d.1, d.2 + 0) = ((σ d).1, (σ d).2 + 0) := by rw [add_zero, add_zero]
  rcases (by decide : ∀ k : ZMod 4, k = 0 ∨ k = 0 + 1 ∨ k = 0 + 1 + 1 ∨ k = 0 + 1 + 1 + 1) k with
    rfl | rfl | rfl | rfl
  · exact h0
  · exact h2 _ _ h0
  · exact h2 _ _ (h2 _ _ h0)
  · exact h2 _ _ (h2 _ _ (h2 _ _ h0))

/-- A strand through a crossing stays one. -/
theorem apply_opp (d : X.1.Dart) : σ (X.1.opp d) = Y.1.opp (σ d) :=
  hσ.apply_add d 2

/-- Darts that go to one crossing are at one crossing. -/
theorem eq_of_fst_eq {d e : X.1.Dart} (h : (σ d).1 = (σ e).1) : d.1 = e.1 := by
  have h1 := hσ.apply_add e ((σ d).2 - (σ e).2)
  rw [add_sub_cancel, ← h] at h1
  exact (congrArg Prod.fst (hσ.injective h1)).symm

/-- Ends outside the triangle keep their direction. -/
theorem out_farDart (a : ZMod 3 → X.1.Dart) (d : X.1.Dart) :
    Y.2.out (farDart σ a d) = X.2.out d := by
  unfold farDart
  split
  · rw [hσ.out, X.2.out_edge, X.2.out_opp, Bool.not_not]
  · exact hσ.out d

end FollowsDarts

namespace DiscMatching

variable {L : DiscMatching X Y} {s : Knot.MovieStep X Y} {σ : X.1.Dart → Y.1.Dart}

/-- Outside the disc crossings and the marks at them go along the step. -/
theorem markAt_mem_of_outside (hL : L.IsMadeBy s) (hσ : FollowsDarts s σ) {c : X.1.Crossing}
    (hc : L.positions (.inl c) ≠ none) (i : ZMod 4) :
    Sum.inl (σ (c, i)).1 ∈ L.positions (.inl c) ∧
      L.marking'.markAt (σ (c, i)) ∈ L.marks (L.marking.markAt (c, i)) := by
  obtain ⟨r', hr⟩ := Option.ne_none_iff_exists'.1 hc
  obtain ⟨hk, he, hd⟩ := hL.2.2.1 _ _ hr
  rcases r' with c' | r' | r'
  · have key := (hσ.dart_iff _ _).1 (hd c c' rfl rfl)
    set o := outIndex (linkOrientation X.1 X.2) c
    set o' := outIndex (linkOrientation Y.1 Y.2) c'
    have hk : ∀ k, σ (c, o + k) = (c', o' + k) := fun k => by
      have := hσ.apply_add (c, o) k
      rwa [← key] at this
    have he' : List.Forall₂ (fun x x' => x' ∈ L.marks x)
        [L.marking.markAt (c, o + 1), L.marking.markAt (c, o), L.marking.markAt (c, o + 3),
          L.marking.markAt (c, o + 2)]
        [L.marking'.markAt (c', o' + 1), L.marking'.markAt (c', o'), L.marking'.markAt (c', o' + 3),
          L.marking'.markAt (c', o' + 2)] := he
    simp only [List.forall₂_cons, List.forall₂_nil_right_iff, and_true] at he'
    obtain ⟨h1, h0, h3, h2⟩ := he'
    rcases (by decide : ∀ i o : ZMod 4, i = o + 0 ∨ i = o + 1 ∨ i = o + 2 ∨ i = o + 3) i o with
      rfl | rfl | rfl | rfl <;> rw [hk] <;> refine ⟨hr, ?_⟩
    · rwa [add_zero, add_zero]
    · exact h1
    · exact h2
    · exact h3
  · cases hk
  · cases hk

/-- The crossings outside are renamed by the step. -/
theorem mem_positions_iff (hL : L.IsMadeBy s) (hσ : FollowsDarts s σ) {c : X.1.Crossing}
    {c' : Y.1.Crossing} :
    Sum.inl c' ∈ L.positions (.inl c) ↔ L.positions (.inl c) ≠ none ∧ (σ (c, 0)).1 = c' := by
  constructor
  · intro h
    have hc : L.positions (.inl c) ≠ none := Option.ne_none_iff_exists'.2 ⟨_, h⟩
    exact ⟨hc, Sum.inl_injective (Option.mem_unique (markAt_mem_of_outside hL hσ hc 0).1 h)⟩
  · rintro ⟨hc, rfl⟩
    exact (markAt_mem_of_outside hL hσ hc 0).1

/-- A matching made by a step matches the outside. -/
theorem IsMadeBy.outside (hL : L.IsMadeBy s) :
    ∀ r r', r' ∈ L.positions r → L.marking.kind r = L.marking'.kind r' ∧
      List.Forall₂ (fun x x' => x' ∈ L.marks x) (L.marking.ends r) (L.marking'.ends r') :=
  fun r r' hr => ⟨(hL.2.2.1 r r' hr).1, (hL.2.2.1 r r' hr).2.1⟩

/-- The matching read backwards matches the outside too. -/
theorem outside_symm (hout : ∀ r r', r' ∈ L.positions r → L.marking.kind r = L.marking'.kind r' ∧
      List.Forall₂ (fun x x' => x' ∈ L.marks x) (L.marking.ends r) (L.marking'.ends r')) :
    ∀ r r', r' ∈ L.symm.positions r → L.symm.marking.kind r = L.symm.marking'.kind r' ∧
      List.Forall₂ (fun x x' => x' ∈ L.symm.marks x) (L.symm.marking.ends r)
        (L.symm.marking'.ends r') := fun r r' h => by
  obtain ⟨hk, he⟩ := hout r' r (L.positions.mem_iff_mem.1 h)
  exact ⟨hk.symm, he.flip.imp fun x x' hx => L.marks.mem_iff_mem.2 hx⟩

namespace HasTriangle

variable {a : ZMod 3 → X.1.Dart}

/-- A dart with a mark outside is on no side of the triangle. -/
theorem ne_of_markAt (ha : L.HasTriangle a) {d : X.1.Dart}
    (hd : L.marks (L.marking.markAt d) ≠ none) (i : ZMod 3) : d ≠ a i ∧ d ≠ X.1.edge (a i) :=
  ⟨fun e => hd ((ha.markAt_iff d).2 ⟨i, .inl e⟩), fun e => hd ((ha.markAt_iff d).2 ⟨i, .inr e⟩)⟩

/-- At a corner of the triangle the mark of an outer end goes to that of the dart to which the step
takes the inner dart of its strand. -/
theorem markAt_mem_of_corner (ha : L.HasTriangle a) (hL : L.IsMadeBy s) (hσ : FollowsDarts s σ)
    {d : X.1.Dart} (hd : ∃ i, (a i).1 = d.1) (hd' : ∀ i, d ≠ a i ∧ d ≠ X.1.edge (a i)) :
    L.marking'.markAt (σ (X.1.edge (X.1.opp d))) ∈ L.marks (L.marking.markAt d) := by
  obtain ⟨i, hi⟩ := hd
  have hopp : ∃ j, X.1.opp d = a j ∨ X.1.opp d = X.1.edge (a j) := by
    rw [← sub_add_cancel i 1] at hi
    rcases ha.eq_of_fst_eq hi with h | h | h | h
    · exact absurd h (hd' _).1
    · exact absurd h (hd' _).2
    · exact ⟨i - 1 + 1, .inl (by rw [h, X.1.opp_opp])⟩
    · exact ⟨i - 1, .inr (by rw [h, X.1.opp_opp])⟩
  refine hL.2.2.2.2.2.2.1 d ((ha.crossing_iff _).2 ⟨i, hi⟩) (fun h => ?_)
    ((ha.crossing_iff _).2 ?_) ((ha.markAt_iff _).2 hopp) _ ((hσ.dart_iff _ _).2 rfl)
  · obtain ⟨j, h | h⟩ := (ha.markAt_iff _).1 h
    · exact (hd' j).1 h
    · exact (hd' j).2 h
  · obtain ⟨j, h | h⟩ := hopp <;> rw [h]
    · exact ⟨j + 1, (ha.edge_fst j).symm⟩
    · exact ⟨j, by rw [X.1.edge_edge]⟩

/-- The marks at the ends outside the triangle go to those where these ends are after the move. -/
theorem markAt_farDart_mem (ha : L.HasTriangle a) (hL : L.IsMadeBy s) (hσ : FollowsDarts s σ)
    {d : X.1.Dart} (hd : ∀ i, d ≠ a i ∧ d ≠ X.1.edge (a i)) :
    L.marking'.markAt (farDart σ a d) ∈ L.marks (L.marking.markAt d) := by
  by_cases h : ∃ i, (a i).1 = d.1
  · rw [farDart_of_corner h]
    exact ha.markAt_mem_of_corner hL hσ h hd
  · rw [farDart_of_not_corner h]
    exact (markAt_mem_of_outside hL hσ (mt (ha.crossing_iff d.1).1 h) d.2).2

/-- **A third move slides a strand across a crossing.** -/
theorem isSlide (ha : L.HasTriangle a) (hL : L.IsMadeBy s) (hσ : FollowsDarts s σ)
    (h : L.symm.BoundsFace 3) : IsSlide σ a := by
  have hout := hL.outside
  obtain ⟨y, hy⟩ := h.exists_hasTriangle (outside_symm hout)
  refine ⟨ha.toIsTriangle, ⟨y, hy.toIsTriangle, ?_⟩, fun d hd => ?_⟩
  · -- the inner darts become outer ones
    have hcor : ∀ i, ∃ j, (y j).1 = (σ (a i)).1 := fun i => by
      refine (hy.crossing_iff _).1 (by_contra fun hne => ?_)
      obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 hne
      have hr' : Sum.inl (σ (a i)).1 ∈ L.positions r := L.positions.mem_iff_mem.1 hr
      rcases r with c | r | r
      · have hcn : L.positions (.inl c) ≠ none := Option.ne_none_iff_exists'.2 ⟨_, hr'⟩
        have e := Sum.inl_injective
          (Option.mem_unique hr' (markAt_mem_of_outside hL hσ hcn 0).1)
        exact hcn ((ha.crossing_iff c).2 ⟨i, hσ.eq_of_fst_eq e⟩)
      · cases (hout _ _ hr').1
      · cases (hout _ _ hr').1
    have hside : ∀ {d d' : X.1.Dart}, L.marking'.markAt (σ d') ∈ L.marks (L.marking.markAt d) →
        ∀ j, σ d' ≠ y j ∧ σ d' ≠ Y.1.edge (y j) := fun {d d'} hd j => by
      have hn : L.symm.marks (L.symm.marking.markAt (σ d')) ≠ none := fun h0 => by
        have := L.marks.mem_iff_mem.2 hd
        rw [show L.marks.symm (L.marking'.markAt (σ d')) = none from h0] at this
        cases this
      exact hy.ne_of_markAt hn j
    have h1 : ∀ i j, σ (a i) ≠ y j ∧ σ (a i) ≠ Y.1.edge (y j) := fun i => by
      have key := ha.markAt_mem_of_corner hL hσ (d := X.1.opp (X.1.edge (a i)))
        ⟨i + 1, (ha.edge_fst i).symm⟩ fun j => ha.opp_edge_ne i j
      rw [X.1.opp_opp, X.1.edge_edge] at key
      exact hside key
    have h2 : ∀ i j, σ (X.1.edge (a i)) ≠ y j ∧ σ (X.1.edge (a i)) ≠ Y.1.edge (y j) := fun i => by
      have key := ha.markAt_mem_of_corner hL hσ (d := X.1.opp (a i)) ⟨i, rfl⟩
        fun j => ha.opp_ne i j
      rw [X.1.opp_opp] at key
      exact hside key
    intro i
    obtain ⟨j, hj⟩ := hcor i
    rw [← sub_add_cancel j 1] at hj
    rcases hy.eq_of_fst_eq hj with e | e | e | e
    · exact absurd e (h1 i _).1
    · exact absurd e (h1 i _).2
    · exact ⟨j - 1 + 1, by rw [hσ.apply_opp, e, Y.1.opp_opp]⟩
    · refine absurd ?_ (h2 (i - 1) (j - 1 + 1)).1
      apply Y.1.rotPerm.injective
      change Y.1.rot _ = Y.1.rot _
      rw [← hσ.rot, ha.rot_edge, sub_add_cancel, e, ← hy.rot_edge, Y.1.rot_rot]
  · have hd' : ∀ i, X.1.edge d ≠ a i ∧ X.1.edge d ≠ X.1.edge (a i) := fun i =>
      ⟨fun e => (hd i).2 (by rw [← e, X.1.edge_edge]), fun e => (hd i).1 (by
        rw [← X.1.edge_edge d, e, X.1.edge_edge])⟩
    obtain ⟨z, hz, e⟩ := exists_mem_marks_of_segment hout ha.arc (L.marking.markLocation_markAt d)
      ((L.marking.markLocation_markAt (X.1.edge d)).trans (congrArg Sum.inl (segmentStart_edge d)))
      (ha.markAt_farDart_mem hL hσ hd)
    obtain rfl := Option.mem_unique hz (ha.markAt_farDart_mem hL hσ hd')
    rw [L.marking'.markLocation_markAt, L.marking'.markLocation_markAt] at e
    rcases eq_or_eq_edge_of_segmentStart_eq (Sum.inl_injective e) with e | e
    · have := congrArg Y.2.out e
      rw [hσ.out_farDart, hσ.out_farDart, X.2.out_edge] at this
      simp at this
    · exact e.symm

end HasTriangle

/-- The two diagrams have as many crossings outside. -/
theorem card_inside_add_numCrossings (hk : ∀ r r', r' ∈ L.positions r →
      L.marking.kind r = L.marking'.kind r') :
    Nat.card {c : X.1.Crossing // L.positions (.inl c) = none} + Y.1.numCrossings =
      Nat.card {c : Y.1.Crossing // L.symm.positions (.inl c) = none} + X.1.numCrossings := by
  classical
  have key : ∀ c : {c : X.1.Crossing // ¬ L.positions (.inl c) = none},
      ∃ c' : {c' : Y.1.Crossing // ¬ L.symm.positions (.inl c') = none},
        Sum.inl c'.1 ∈ L.positions (.inl c.1) := fun ⟨c, hc⟩ => by
    obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 hc
    rcases r with c' | r | r
    · exact ⟨⟨c', Option.ne_none_iff_exists'.2 ⟨_, L.positions.mem_iff_mem.2 hr⟩⟩, hr⟩
    · cases hk _ _ hr
    · cases hk _ _ hr
  choose f hf using key
  have hb : Function.Bijective f := by
    refine ⟨fun c d h => Subtype.ext (Sum.inl_injective (L.positions.inj (hf c) (h ▸ hf d))),
      fun ⟨c', hc'⟩ => ?_⟩
    obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 hc'
    have hr' : Sum.inl c' ∈ L.positions r := L.positions.mem_iff_mem.1 hr
    rcases r with c | r | r
    · exact ⟨⟨c, Option.ne_none_iff_exists'.2 ⟨_, hr'⟩⟩,
        Subtype.ext (Sum.inl_injective (Option.mem_unique (hf _) hr'))⟩
    · cases hk _ _ hr'
    · cases hk _ _ hr'
  have h₀ := Nat.card_eq_of_bijective f hb
  have h₁ := Fintype.card_subtype_compl fun c : X.1.Crossing => L.positions (.inl c) = none
  have h₂ := Fintype.card_subtype_compl fun c : Y.1.Crossing => L.symm.positions (.inl c) = none
  have h₃ := Fintype.card_subtype_le fun c : X.1.Crossing => L.positions (.inl c) = none
  have h₄ := Fintype.card_subtype_le fun c : Y.1.Crossing => L.symm.positions (.inl c) = none
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at h₀ h₁ h₂ h₃ h₄ ⊢
  omega

/-- A Reidemeister move that keeps the number of crossings takes place at a triangle. -/
theorem boundsFace_of_numCrossings_eq (hL : L.IsMadeBy s) (hk : s.kind = .reidemeister)
    (hn : X.1.numCrossings = Y.1.numCrossings) : L.BoundsFace 3 ∧ L.symm.BoundsFace 3 := by
  have key := card_inside_add_numCrossings fun r r' h => (hL.2.2.1 r r' h).1
  have h := hL.2.2.2.2.2.2.2
  rw [hk] at h
  rcases h with h | ⟨k, hk, ⟨h, h'⟩ | ⟨h, h'⟩⟩
  · exact h
  · rw [h.1, h'.1.1] at key
    rcases hk with rfl | rfl <;> omega
  · rw [h.1.1, h'.1] at key
    rcases hk with rfl | rfl <;> omega

/-- A free loop follows the step. -/
theorem exists_loop_of_mem (hL : L.IsMadeBy s) (hk : s.kind ≠ .saddle)
    (hdart : ∀ j d, ¬ s.loopDart j d) {x : L.marking.MarkVar} {x' : L.marking'.MarkVar}
    (h : x' ∈ L.marks x) {l : Fin X.1.loops} (hl : L.marking.markLocation x = .inr l) :
    ∃ l', L.marking'.markLocation x' = .inr l' ∧ s.loop l l' := by
  have key := hL.2.2.2.2.2.1 x x' h
  rw [hl] at key
  rcases hl' : L.marking'.markLocation x' with d | l' <;> rw [hl'] at key
  · exact absurd key (not_or_intro (hdart _ _) (hdart _ _))
  · exact ⟨l', rfl, key.resolve_right fun h => hk h.1⟩

/-- **The disc of a third move.**  Two matchings made by one Reidemeister move that keeps the number
of crossings, and under which every dart goes to one dart and every free loop to one free loop at
most, have one disc. -/
theorem hasDiscOf_of_numCrossings_eq {L' : DiscMatching X Y} (hL : L.IsMadeBy s)
    (hL' : L'.IsMadeBy s) (hk : s.kind = .reidemeister) (hn : X.1.numCrossings = Y.1.numCrossings)
    (hσ : FollowsDarts s σ) (hloop : ∀ j k k', s.loop j k → s.loop j k' → k = k')
    (hdart : ∀ j d, ¬ s.loopDart j d) : L'.HasDiscOf L := by
  have hks : s.kind ≠ .saddle := fun h => Knot.MoveKind.noConfusion (hk.symm.trans h)
  obtain ⟨h, hs⟩ := boundsFace_of_numCrossings_eq hL hk hn
  obtain ⟨h', hs'⟩ := boundsFace_of_numCrossings_eq hL' hk hn
  obtain ⟨a, ha⟩ := h.exists_hasTriangle hL.outside
  obtain ⟨a', ha'⟩ := h'.exists_hasTriangle hL'.outside
  obtain ⟨k, hk'⟩ := (ha.isSlide hL hσ hs).exists_eq_add hσ.rot hσ.injective
    (ha'.isSlide hL' hσ hs')
  have hrange : ∀ P : X.1.Dart → Prop, (∃ i, P (a' i)) ↔ ∃ i, P (a i) := fun P =>
    ⟨fun ⟨i, hi⟩ => ⟨i + k, hk' i ▸ hi⟩, fun ⟨i, hi⟩ => ⟨i - k, by rwa [hk', sub_add_cancel]⟩⟩
  have hfar : farDart σ a' = farDart σ a := funext fun d => by
    unfold farDart
    simp only [hrange fun e => e.1 = d.1]
  have hsame : ∀ d, L'.marks (L'.marking.markAt d) = none ↔ L.marks (L.marking.markAt d) = none :=
    fun d => by rw [ha.markAt_iff, ha'.markAt_iff, hrange fun e => d = e ∨ d = X.1.edge e]
  have hmem : ∀ {d}, L.marks (L.marking.markAt d) ≠ none →
      L.marking'.markAt (farDart σ a d) ∈ L.marks (L.marking.markAt d) ∧
        L'.marking'.markAt (farDart σ a d) ∈ L'.marks (L'.marking.markAt d) := fun hd =>
    ⟨ha.markAt_farDart_mem hL hσ (ha.ne_of_markAt hd),
      hfar ▸ ha'.markAt_farDart_mem hL' hσ (ha'.ne_of_markAt ((hsame _).not.2 hd))⟩
  refine ⟨fun c c' => ?_, fun d d' hdd hd => ?_, fun x x' hxx => ?_⟩
  · rw [mem_positions_iff hL hσ, mem_positions_iff hL' hσ, ne_eq, ne_eq, ha.crossing_iff,
      ha'.crossing_iff, hrange fun e => e.1 = c]
  · have hd0 : L.marks (L.marking.markAt d) ≠ none := Option.ne_none_iff_exists'.2 ⟨_, hd⟩
    rcases eq_or_eq_edge_of_segmentStart_eq (L.marking'.segmentStart_eq_of_markAt_eq
      (Option.mem_unique hd (hmem hd0).1)) with rfl | rfl
    · exact (hmem hd0).2
    · rw [Y.2.out_edge, hσ.out_farDart] at hdd
      simp at hdd
  · rcases hl : L'.marking.markLocation x with d | l
    · have hs : segmentStart X d = d := if_pos (L'.marking.out_of_markLocation hl)
      obtain ⟨z, hz, e⟩ := exists_mem_marks_of_segment hL'.outside ha'.arc hl
        ((L'.marking.markLocation_markAt d).trans (congrArg Sum.inl hs)) hxx
      have hd0 := (hsame d).not.1 (Option.ne_none_iff_exists'.2 ⟨_, hz⟩)
      obtain rfl := Option.mem_unique hz (hmem hd0).2
      refine ⟨_, _, (hmem hd0).1, ?_, ?_⟩
      · rw [L.marking.markLocation_markAt, hs]
      · rw [← e, L.marking'.markLocation_markAt, L'.marking'.markLocation_markAt]
    · obtain ⟨l', hl', hll⟩ := exists_loop_of_mem hL' hks hdart hxx hl
      let y : L.marking.MarkVar := .inr (.inr ⟨l, ⟨0, hL.1 l⟩⟩)
      have hy : L.marking.markLocation y = .inr l := rfl
      have hy0 : L.marks y ≠ none := fun h0 => by
        obtain ⟨i, hi⟩ := ha.exists_eq_markAt y h0
        rw [hi, L.marking.markLocation_markAt] at hy
        exact absurd hy Sum.inl_ne_inr
      obtain ⟨y', hy'⟩ := Option.ne_none_iff_exists'.1 hy0
      obtain ⟨l'', hl'', hll'⟩ := exists_loop_of_mem hL hks hdart hy' hy
      exact ⟨y, y', hy', hy, by rw [hl'', hl', hloop _ _ _ hll hll']⟩

end DiscMatching

end KhovanovRozansky
