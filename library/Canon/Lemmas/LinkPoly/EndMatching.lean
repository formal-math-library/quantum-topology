/-
The Jones state sum of a link diagram by joining ends.
-/
import Canon.LinkPoly.Jones
import Canon.Lemmas.Diagram.CircleCount
import Canon.Lemmas.LinkPoly.StateSweep

/-!
# The Jones state sum by joining ends

The crossings of a diagram are smoothed one after the other.  What is smoothed so far is a set of
paths and circles; of the paths only the matching of their ends matters, and a circle gives a
factor `δ`.  The coefficients of the two smoothings of a crossing are arbitrary, so that a choice
of the upper strands enters only through them.  One arc of the diagram is cut open, which takes
one circle away.

## Main definitions and results

* `RefinedNotions.EndMatching.total`: the weighted sum over all choices at a list of crossings.
* `RefinedNotions.EndMatching.jonesAt_eq_total`: the Jones state sum of a diagram is such a sum.
-/

namespace RefinedNotions.EndMatching

open StateSweep

section Glue

variable {X : Type*} [DecidableEq X]

/-- The matching of the free ends after `x` and `y` are joined: their partners are partners. -/
def glue (M : X → X) (x y z : X) : X := if z = M x then M y else if z = M y then M x else M z

/-- The matching after a list of pairs of ends is joined. -/
def glueAll : (X → X) → List (X × X) → X → X
  | M, [] => M
  | M, p :: r => glueAll (glue M p.1 p.2) r

/-- The number of circles that close when a list of pairs of ends is joined. -/
def closed : (X → X) → List (X × X) → ℕ
  | _, [] => 0
  | M, p :: r => (if M p.1 = p.2 then 1 else 0) + closed (glue M p.1 p.2) r

/-- The ends that a list of pairs uses. -/
def endsOf (ps : List (X × X)) : List X := ps.flatMap fun p => [p.1, p.2]

/-- The free ends `A` are matched among themselves. -/
structure IsFree (A : Set X) (M : X → X) : Prop where
  /-- Partners of free ends are free. -/
  mem : ∀ z ∈ A, M z ∈ A
  /-- No free end is its own partner. -/
  ne : ∀ z ∈ A, M z ≠ z
  /-- The partner of the partner is the end itself. -/
  inv : ∀ z ∈ A, M (M z) = z

/-- The classes of `E` meet the free ends `A` in the pairs of the matching `M`. -/
structure IsMatching (E : Setoid X) (A : Set X) (M : X → X) : Prop extends IsFree A M where
  /-- Two free ends belong to one path exactly when they are partners. -/
  rel : ∀ z ∈ A, ∀ w ∈ A, E z w ↔ w = z ∨ w = M z

variable {E : Setoid X} {A : Set X} {M : X → X}

omit [DecidableEq X] in
/-- Only the partners of free ends matter. -/
theorem IsFree.congr {M' : X → X} (h : IsFree A M) (he : ∀ z ∈ A, M' z = M z) : IsFree A M' :=
  ⟨fun z hz => he z hz ▸ h.mem z hz, fun z hz => he z hz ▸ h.ne z hz, fun z hz => by
    rw [he z hz, he _ (h.mem z hz), h.inv z hz]⟩

/-- Joining two free ends leaves the others matched. -/
theorem IsFree.glue (h : IsFree A M) {x y : X} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) :
    IsFree (A \ {x, y}) (EndMatching.glue M x y) := by
  have hx' := h.inv x hx
  have hy' := h.inv y hy
  refine ⟨?_, ?_, ?_⟩ <;> rintro z ⟨hz, hzn⟩ <;>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hzn <;>
    have hz' := h.inv z hz
  · have := h.mem x hx
    have := h.mem y hy
    have := h.mem z hz
    have := h.ne x hx
    have := h.ne y hy
    simp only [EndMatching.glue, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    split_ifs <;> grind
  · have := h.ne z hz
    simp only [EndMatching.glue]
    split_ifs <;> grind
  · simp only [EndMatching.glue]
    split_ifs <;> grind

/-- Joining two free ends. -/
theorem IsMatching.glue (h : IsMatching E A M) {x y : X} (hx : x ∈ A) (hy : y ∈ A)
    (hxy : x ≠ y) :
    IsMatching (E ⊔ Setoid.ofPair x y) (A \ {x, y}) (EndMatching.glue M x y) := by
  refine ⟨h.toIsFree.glue hx hy hxy, ?_⟩
  rintro z ⟨hz, hzn⟩ w ⟨hw, hwn⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hzn hwn
  rw [Setoid.sup_ofPair_rel, h.rel z hz w hw, h.rel z hz x hx, h.rel y hy w hw, h.rel z hz y hy,
    h.rel x hx w hw]
  have := h.inv x hx
  have := h.inv y hy
  have := h.inv z hz
  have := h.inv w hw
  simp only [EndMatching.glue]
  split_ifs <;> grind

/-- Joining a list of pairs of free ends: the matching that is left, and the number of classes. -/
theorem IsMatching.glueAll [Finite X] (ps : List (X × X)) (h : IsMatching E A M)
    (hnd : (endsOf ps).Nodup) (hps : ∀ x ∈ endsOf ps, x ∈ A) :
    IsMatching (join E ps) (A \ {x | x ∈ endsOf ps}) (EndMatching.glueAll M ps) ∧
      Nat.card (Quotient (join E ps)) + ps.length = Nat.card (Quotient E) + closed M ps := by
  induction ps generalizing E A M with
  | nil => simpa [endsOf, join, EndMatching.glueAll, closed] using h
  | cons p r ih =>
    have hends : endsOf (p :: r) = p.1 :: p.2 :: endsOf r := rfl
    rw [hends] at hnd hps
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    obtain ⟨⟨hxy, hx'⟩, hy', hr⟩ := hnd
    have hx := hps p.1 (by simp)
    have hy := hps p.2 (by simp)
    obtain ⟨h1, h2⟩ := ih (h.glue hx hy hxy) hr fun z hz =>
      ⟨hps z (by simp [hz]), by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fun e => hx' (e ▸ hz), fun e => hy' (e ▸ hz)⟩⟩
    refine ⟨?_, ?_⟩
    · rw [join, EndMatching.glueAll]
      convert h1 using 1
      ext z
      simp only [hends, Set.mem_sdiff, Set.mem_ofPred_eq, List.mem_cons, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      tauto
    · rw [join, closed, List.length_cons]
      by_cases hc : M p.1 = p.2
      · have : E p.1 p.2 := (h.rel _ hx _ hy).2 (Or.inr hc.symm)
        rw [Setoid.card_quotient_sup_ofPair_of_rel _ this] at h2
        rw [if_pos hc]
        omega
      · have : ¬ E p.1 p.2 := fun he =>
          ((h.rel _ hx _ hy).1 he).elim (fun e => hxy e.symm) fun e => hc e.symm
        have := Setoid.card_quotient_sup_ofPair_of_not_rel _ this
        rw [if_neg hc]
        omega

/-- Joining free ends leaves the others matched. -/
theorem IsFree.glueAll (ps : List (X × X)) (h : IsFree A M) (hnd : (endsOf ps).Nodup)
    (hps : ∀ x ∈ endsOf ps, x ∈ A) :
    IsFree (A \ {x | x ∈ endsOf ps}) (EndMatching.glueAll M ps) := by
  induction ps generalizing A M with
  | nil => simpa [endsOf, EndMatching.glueAll] using h
  | cons p r ih =>
    have hends : endsOf (p :: r) = p.1 :: p.2 :: endsOf r := rfl
    rw [hends] at hnd hps
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    obtain ⟨⟨hxy, hx'⟩, hy', hr⟩ := hnd
    rw [EndMatching.glueAll]
    convert ih (h.glue (hps p.1 (by simp)) (hps p.2 (by simp)) hxy) hr fun z hz =>
      ⟨hps z (by simp [hz]), by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fun e => hx' (e ▸ hz), fun e => hy' (e ▸ hz)⟩⟩ using 1
    ext z
    simp only [hends, Set.mem_sdiff, Set.mem_ofPred_eq, List.mem_cons, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    tauto

/-- The matching of the other ends depends on the matching of the free ends only. -/
theorem glueAll_congr_of_free {M' : X → X} (ps : List (X × X)) (h : ∀ z ∈ A, M' z = M z)
    (hnd : (endsOf ps).Nodup) (hps : ∀ x ∈ endsOf ps, x ∈ A) :
    (∀ z ∈ A \ {x | x ∈ endsOf ps}, glueAll M' ps z = glueAll M ps z) ∧
      closed M' ps = closed M ps := by
  induction ps generalizing A M M' with
  | nil => simpa [endsOf, glueAll, closed] using h
  | cons p r ih =>
    have hends : endsOf (p :: r) = p.1 :: p.2 :: endsOf r := rfl
    rw [hends] at hnd hps
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    obtain ⟨⟨hxy, hx'⟩, hy', hr⟩ := hnd
    have h1 := h p.1 (hps _ (by simp))
    have h2 := h p.2 (hps _ (by simp))
    obtain ⟨h3, h4⟩ := ih (A := A \ {p.1, p.2}) (M := glue M p.1 p.2) (M' := glue M' p.1 p.2)
      (fun z hz => by simp only [glue, h1, h2, h z hz.1]) hr fun z hz =>
      ⟨hps z (by simp [hz]), by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fun e => hx' (e ▸ hz), fun e => hy' (e ▸ hz)⟩⟩
    refine ⟨fun z hz => h3 z ⟨⟨hz.1, fun h => hz.2 ?_⟩, fun h => hz.2 ?_⟩, ?_⟩
    · rcases h with rfl | rfl <;> simp [hends]
    · simp only [hends, Set.mem_ofPred_eq, List.mem_cons] at h ⊢
      exact .inr (.inr h)
    · rw [closed, closed, h1, h4]

/-- The pairs of an involution without fixed points, as an equivalence relation. -/
def pairsOf (M : X → X) (hM : ∀ z, M (M z) = z) : Setoid X where
  r z w := w = z ∨ w = M z
  iseqv := ⟨fun _ => Or.inl rfl, by grind, by grind⟩

omit [DecidableEq X] in
/-- All ends are free at the beginning. -/
theorem isMatching_pairsOf (hM : ∀ z, M (M z) = z) (hne : ∀ z, M z ≠ z) :
    IsMatching (pairsOf M hM) Set.univ M :=
  ⟨⟨fun _ _ => trivial, fun z _ => hne z, fun z _ => hM z⟩, fun _ _ _ _ => Iff.rfl⟩

/-- An involution without fixed points has half as many pairs as there are points. -/
theorem two_mul_card_pairsOf [Fintype X] (hM : ∀ z, M (M z) = z) (hne : ∀ z, M z ≠ z) :
    2 * Nat.card (Quotient (pairsOf M hM)) = Fintype.card X := by
  classical
  have : Fintype (Quotient (pairsOf M hM)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.card_univ (α := X),
    Finset.card_eq_sum_card_fiberwise (f := Quotient.mk (pairsOf M hM)) (t := Finset.univ)
      (fun _ _ => by simp), Finset.sum_const_nat (m := 2), mul_comm]
  intro q _
  induction q using Quotient.inductionOn with
  | h z =>
    rw [Finset.card_eq_two]
    refine ⟨z, M z, (hne z).symm, ?_⟩
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rw [Quotient.eq]
    exact ⟨fun h => (pairsOf M hM).symm' h, fun h => (pairsOf M hM).symm' h⟩

end Glue

section Diagram

open Diagram

variable {D : PD}

/-- Arcs, given by their two ends, one of them cut open at its end `x₀`: there are two more ends. -/
def cut {X : Type*} [DecidableEq X] (edge : X → X) (x₀ : X) : X ⊕ Bool → X ⊕ Bool
  | .inl x => if x = x₀ then .inr false else if x = edge x₀ then .inr true else .inl (edge x)
  | .inr b => .inl (cond b (edge x₀) x₀)

/-- The partner of the partner is the end itself. -/
theorem cut_cut (d₀ : D.Dart) (z : D.Dart ⊕ Bool) : cut D.edge d₀ (cut D.edge d₀ z) = z := by
  have := D.edge_edge
  have := D.edge_ne d₀
  rcases z with d | b
  · simp only [cut]
    split_ifs <;> grind [cut]
  · cases b <;> simp [cut, D.edge_ne d₀]

/-- No end is its own partner. -/
theorem cut_ne (d₀ : D.Dart) (z : D.Dart ⊕ Bool) : cut D.edge d₀ z ≠ z := by
  rcases z with d | b
  · simp only [cut]
    split_ifs
    · simp
    · simp
    · exact fun h => D.edge_ne d (Sum.inl_injective h)
  · simp [cut]

/-- The pairs of darts that the two smoothings of each crossing join, in any order. -/
structure IsPick (pick : D.Crossing → Bool → List (D.Dart × D.Dart)) : Prop where
  /-- The pairs are joined by the smoothing. -/
  smooth : ∀ c b, ∀ p ∈ pick c b, D.smooth (fun _ => b) p.1 = p.2
  /-- The pairs are made of the four darts of the crossing. -/
  perm : ∀ c b, (endsOf (pick c b)).Perm [(c, 0), (c, 1), (c, 2), (c, 3)]

variable {pick : D.Crossing → Bool → List (D.Dart × D.Dart)}

/-- The pairs at a list of crossings, for a state. -/
def pairsAt (pick : D.Crossing → Bool → List (D.Dart × D.Dart)) (s : D.State)
    (cs : List D.Crossing) : List ((D.Dart ⊕ Bool) × (D.Dart ⊕ Bool)) :=
  cs.flatMap fun c => (pick c (s c)).map fun p => (.inl p.1, .inl p.2)

/-- The ends of the pairs of a crossing are its four darts. -/
theorem IsPick.mem_endsOf (hp : IsPick pick) {c : D.Crossing} {b : Bool} {d : D.Dart} :
    d ∈ endsOf (pick c b) ↔ d.1 = c := by
  rw [(hp.perm c b).mem_iff]
  obtain ⟨c', i⟩ := d
  have : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
  constructor
  · rintro (h | h | h | h) <;> exact h.1
  · rintro rfl
    simpa using this i

/-- The ends of the pairs at a list of crossings. -/
theorem endsOf_pairsAt (s : D.State) (cs : List D.Crossing) :
    endsOf (pairsAt pick s cs) = (cs.flatMap fun c => endsOf (pick c (s c))).map Sum.inl := by
  simp [endsOf, pairsAt, List.flatMap_map, List.map_flatMap, List.flatMap_assoc]

/-- The number of pairs at a list of crossings. -/
theorem IsPick.length_pairsAt (hp : IsPick pick) (s : D.State) (cs : List D.Crossing) :
    (pairsAt pick s cs).length = 2 * cs.length := by
  have h2 : ∀ ps : List (D.Dart × D.Dart), (endsOf ps).length = 2 * ps.length := fun ps => by
    simp [endsOf, List.length_flatMap, mul_comm]
  have h1 : ∀ c, (pick c (s c)).length = 2 := fun c => by
    have := (hp.perm c (s c)).length_eq
    rw [h2, List.length_cons, List.length_cons, List.length_cons, List.length_cons,
      List.length_nil] at this
    omega
  simp [pairsAt, List.length_flatMap, h1, mul_comm]

/-- **The circles of a state** are those that close when the ends are joined, and the one that is
cut open. -/
theorem numCircles_eq_closed_add_one (hl : D.loops = 0) (hp : IsPick pick) (d₀ : D.Dart)
    {cs : List D.Crossing} (hcs : ∀ c, c ∈ cs) (hnd : cs.Nodup) (s : D.State) :
    D.numCircles s = closed (cut D.edge d₀) (pairsAt pick s cs) + 1 := by
  set ps := pairsAt pick s cs
  have hsm : ∀ (c : D.Crossing) (i : ZMod 4),
      D.smooth (fun _ => s c) (c, i) = D.smooth s (c, i) := fun c i => by
    rw [PD.smooth_apply, PD.smooth_apply]
  have hpick : ∀ {c : D.Crossing} {p : D.Dart × D.Dart}, p ∈ pick c (s c) →
      D.smooth s p.1 = p.2 ∧ p.1.1 = c := fun {c p} h => by
    have hc : p.1.1 = c := (hp.mem_endsOf (b := s c)).1 (List.mem_flatMap.2 ⟨p, h, by simp⟩)
    refine ⟨?_, hc⟩
    rw [← hp.smooth c (s c) p h]
    subst hc
    exact (hsm _ _).symm
  have hmem : ∀ z, z ∈ endsOf ps ↔ ∃ d, z = Sum.inl d := fun z => by
    simp only [ps, endsOf_pairsAt, List.mem_map, List.mem_flatMap, hp.mem_endsOf]
    constructor
    · rintro ⟨d, -, rfl⟩
      exact ⟨d, rfl⟩
    · rintro ⟨d, rfl⟩
      exact ⟨d, ⟨d.1, hcs _, rfl⟩, rfl⟩
  have hnodup : (endsOf ps).Nodup := by
    rw [endsOf_pairsAt]
    refine List.Nodup.map Sum.inl_injective (List.nodup_flatMap.2 ⟨fun c _ => ?_, ?_⟩)
    · rw [(hp.perm c _).nodup_iff]
      simp
      decide
    · refine hnd.imp fun {c c'} hne d h h' => hne ?_
      rw [hp.mem_endsOf] at h h'
      exact h.symm.trans h'
  obtain ⟨hfin, hcard⟩ := (isMatching_pairsOf (cut_cut d₀) (cut_ne d₀)).glueAll ps hnodup
    fun _ _ => trivial
  set J := join (pairsOf (cut D.edge d₀) (cut_cut d₀)) ps
  obtain ⟨hE, hps⟩ := (join_le_iff (T := J) ps).1 le_rfl
  have hn : cs.length = D.numCrossings := by
    have : cs.toFinset = Finset.univ := Finset.eq_univ_iff_forall.2 fun c => by simpa using hcs c
    rw [← List.toFinset_card_of_nodup hnd, this, Finset.card_univ, Fintype.card_fin]
  have h2 := two_mul_card_pairsOf (cut_cut d₀) (cut_ne d₀)
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card, Fintype.card_bool] at h2
  rw [hp.length_pairsAt, hn] at hcard
  have hends : J (Sum.inr false) (Sum.inr true) := by
    have hA : ∀ b, Sum.inr b ∈ Set.univ \ {x | x ∈ endsOf ps} := fun b =>
      ⟨trivial, fun h => by obtain ⟨d, hd⟩ := (hmem _).1 h; cases hd⟩
    refine (hfin.rel _ (hA false) _ (hA true)).2 (Or.inr ?_)
    have h1 := hfin.mem _ (hA false)
    have h3 := hfin.ne _ (hA false)
    rcases hz : glueAll (cut D.edge d₀) ps (Sum.inr false) with d | b
    · exact absurd ((hmem _).2 ⟨d, hz⟩) h1.2
    · cases b
      · exact absurd hz h3
      · rfl
  have hkey : D.numCircles s = Nat.card (Quotient J) := by
    rw [D.numCircles_eq, hl, add_zero]
    let g : D.Dart ⊕ Bool → D.Dart := Sum.elim id fun b => cond b (D.edge d₀) d₀
    set C := StateCircles.circleSetoid D.edge (D.smooth s)
    have hC : ∀ d, C d (D.edge d) := StateCircles.circleSetoid_apply_left _ _
    have hJC : J ≤ Setoid.comap g C := by
      refine (join_le_iff ps).2 ⟨?_, fun p hp' => ?_⟩
      · rintro z w (rfl | rfl)
        · exact C.refl' _
        · rcases z with d | b
          · show C d (g (cut D.edge d₀ (Sum.inl d)))
            simp only [cut]
            split_ifs with h h'
            · rw [h]
              exact C.refl' _
            · rw [h']
              exact C.refl' _
            · exact hC d
          · exact C.refl' _
      · obtain ⟨c, -, hp'⟩ := List.mem_flatMap.1 hp'
        obtain ⟨p, hpp, rfl⟩ := List.mem_map.1 hp'
        show C p.1 p.2
        rw [← (hpick hpp).1]
        exact StateCircles.circleSetoid_apply_right _ _ _
    have hCJ : ∀ d d', C d d' → J (Sum.inl d) (Sum.inl d') := by
      have hcut : ∀ z, J z (cut D.edge d₀ z) := fun z => hE (Or.inr rfl)
      refine fun d d' h => (Setoid.eqvGen_le (s := Setoid.comap Sum.inl J) ?_) h
      rintro d d' (rfl | rfl)
      · show J _ _
        have := hcut (Sum.inl d)
        simp only [cut] at this
        split_ifs at this with h h'
        · subst h
          exact J.trans' this (J.trans' hends (hcut (Sum.inr true)))
        · subst h'
          rw [D.edge_edge]
          exact J.trans' this (J.trans' (J.symm' hends) (hcut (Sum.inr false)))
        · exact this
      · show J _ _
        obtain ⟨p, hp', hd⟩ := List.mem_flatMap.1
          ((hp.mem_endsOf (c := d.1) (b := s d.1) (d := d)).2 rfl)
        have hJ : J (Sum.inl p.1) (Sum.inl p.2) := hps (Sum.inl p.1, Sum.inl p.2)
          (List.mem_flatMap.2 ⟨d.1, hcs _, List.mem_map.2 ⟨p, hp', rfl⟩⟩)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        · rw [(hpick hp').1]
          exact hJ
        · rw [← (hpick hp').1, D.smooth_involutive s]
          exact J.symm' ((hpick hp').1 ▸ hJ)
    refine Nat.card_eq_of_bijective (Quotient.map' Sum.inl fun d d' h => hCJ d d' h) ⟨?_, ?_⟩
    · intro q q' h
      induction q using Quotient.inductionOn'
      induction q' using Quotient.inductionOn'
      exact Quotient.sound' (hJC (Quotient.exact' h))
    · intro q
      induction q using Quotient.inductionOn' with
      | h z =>
        rcases z with d | b
        · exact ⟨Quotient.mk'' d, rfl⟩
        · exact ⟨Quotient.mk'' (cond b (D.edge d₀) d₀),
            Quotient.sound' (J.symm' (hE (Or.inr rfl)))⟩
  omega

end Diagram

section Total

variable {X C R : Type*} [DecidableEq X] [DecidableEq C] [CommSemiring R]

/-- The weighted sum over the two choices at each crossing of a list: a choice has a coefficient
and joins pairs of ends, and each circle gives the factor `δ`. -/
def total (δ : R) : (X → X) → List ((R × List (X × X)) × (R × List (X × X))) → R
  | _, [] => 1
  | M, c :: r =>
    c.1.1 * δ ^ closed M c.1.2 * total δ (glueAll M c.1.2) r +
      c.2.1 * δ ^ closed M c.2.2 * total δ (glueAll M c.2.2) r

/-- The crossings use free ends, the two choices at a crossing the same ones. -/
def Fits : Set X → List ((R × List (X × X)) × (R × List (X × X))) → Prop
  | _, [] => True
  | A, c :: r => (endsOf c.1.2).Nodup ∧ (endsOf c.2.2).Perm (endsOf c.1.2) ∧
      (∀ x ∈ endsOf c.1.2, x ∈ A) ∧ Fits (A \ {x | x ∈ endsOf c.1.2}) r

omit [DecidableEq X] [CommSemiring R] in
/-- Crossings with different free ends fit. -/
theorem fits_of_pairwise {A : Set X} {r : List ((R × List (X × X)) × (R × List (X × X)))}
    (h : ∀ c ∈ r, (endsOf c.1.2).Nodup ∧ (endsOf c.2.2).Perm (endsOf c.1.2) ∧
      ∀ x ∈ endsOf c.1.2, x ∈ A)
    (hd : r.Pairwise fun c c' => ∀ x ∈ endsOf c'.1.2, x ∉ endsOf c.1.2) : Fits A r := by
  induction r generalizing A with
  | nil => trivial
  | cons c r ih =>
    obtain ⟨h1, h2, h3⟩ := h c List.mem_cons_self
    obtain ⟨hc, hd⟩ := List.pairwise_cons.1 hd
    refine ⟨h1, h2, h3, ih (fun c' hc' => ?_) hd⟩
    obtain ⟨h4, h5, h6⟩ := h c' (List.mem_cons_of_mem _ hc')
    exact ⟨h4, h5, fun x hx => ⟨h6 x hx, hc c' hc' x hx⟩⟩

/-- The sum depends on the matching of the free ends only. -/
theorem total_congr_of_fits (δ : R) (cs : List ((R × List (X × X)) × (R × List (X × X))))
    {A : Set X} {M M' : X → X} (h : ∀ z ∈ A, M' z = M z) (hf : Fits A cs) :
    total δ M' cs = total δ M cs := by
  induction cs generalizing A M M' with
  | nil => rfl
  | cons c r ih =>
    obtain ⟨hnd, hperm, hA, hr⟩ := hf
    have hset : {x | x ∈ endsOf c.2.2} = {x | x ∈ endsOf c.1.2} := by
      ext x
      exact hperm.mem_iff
    obtain ⟨h1, h2⟩ := glueAll_congr_of_free c.1.2 h hnd hA
    obtain ⟨h3, h4⟩ := glueAll_congr_of_free c.2.2 h (hperm.nodup_iff.2 hnd) fun x hx =>
      hA x (hperm.mem_iff.1 hx)
    rw [hset] at h3
    have e1 := ih h1 hr
    have e2 := ih h3 hr
    rw [total, total, h2, h4, e1, e2]

/-- The order of the two choices at a crossing does not matter. -/
theorem total_swap {C : Type*} (δ : R) (f g : C → (R × List (X × X)) × (R × List (X × X)))
    (cs : List C) (h : ∀ c, f c = g c ∨ f c = (g c).swap) (M : X → X) :
    total δ M (cs.map f) = total δ M (cs.map g) := by
  induction cs generalizing M with
  | nil => rfl
  | cons c r ih =>
    rw [List.map_cons, List.map_cons, total, total, ih, ih]
    rcases h c with h | h <;> rw [h]
    exact add_comm _ _

/-- The circles that close when two lists are joined one after the other. -/
theorem closed_append (ps qs : List (X × X)) (M : X → X) :
    closed M (ps ++ qs) = closed M ps + closed (glueAll M ps) qs := by
  induction ps generalizing M with
  | nil => simp [closed, glueAll]
  | cons p r ih => rw [List.cons_append, closed, ih, closed, glueAll, add_assoc]

/-- Renaming the ends of a pair. -/
def renamed {Y : Type*} (ν : X → Y) (ps : List (X × X)) : List (Y × Y) :=
  ps.map fun p => (ν p.1, ν p.2)

/-- Joining ends respects a renaming. -/
theorem glueAll_renamed {Y : Type*} [DecidableEq Y] {ν : X → Y} (hν : Function.Injective ν)
    {M : X → X} {N : Y → Y} (h : ∀ z, N (ν z) = ν (M z)) (ps : List (X × X)) :
    (∀ z, glueAll N (renamed ν ps) (ν z) = ν (glueAll M ps z)) ∧
      closed N (renamed ν ps) = closed M ps := by
  induction ps generalizing M N with
  | nil => exact ⟨h, rfl⟩
  | cons p r ih =>
    obtain ⟨h1, h2⟩ := ih (M := glue M p.1 p.2) (N := glue N (ν p.1) (ν p.2)) fun z => by
      simp only [glue, h, hν.eq_iff]
      split_ifs <;> rfl
    refine ⟨h1, ?_⟩
    show (if N (ν p.1) = ν p.2 then 1 else 0) + closed _ (renamed ν r) = _
    rw [h2, closed, h]
    simp only [hν.eq_iff]

/-- Joining ends respects a renaming of the ends in a set that the matching keeps; the other ends
keep their partners. -/
theorem glueAll_renamed_on {Y : Type*} [DecidableEq Y] {ν : X → Y} {S : Set X} (hν : S.InjOn ν)
    {M : X → X} {N : Y → Y} (hM : ∀ z ∈ S, M z ∈ S) (h : ∀ z ∈ S, N (ν z) = ν (M z))
    (ps : List (X × X)) (hps : ∀ x ∈ endsOf ps, x ∈ S) :
    (∀ z ∈ S, glueAll M ps z ∈ S ∧ glueAll N (renamed ν ps) (ν z) = ν (glueAll M ps z)) ∧
      closed N (renamed ν ps) = closed M ps ∧
      ∀ y, y ∉ ν '' S → glueAll N (renamed ν ps) y = N y := by
  induction ps generalizing M N with
  | nil => exact ⟨fun z hz => ⟨hM z hz, h z hz⟩, rfl, fun _ _ => rfl⟩
  | cons p r ih =>
    have hends : endsOf (p :: r) = p.1 :: p.2 :: endsOf r := rfl
    rw [hends] at hps
    have h1 := hps p.1 (by simp)
    have h2 := hps p.2 (by simp)
    obtain ⟨i1, i2, i3⟩ := ih (M := glue M p.1 p.2) (N := glue N (ν p.1) (ν p.2))
      (fun z hz => by
        simp only [glue]
        split_ifs
        exacts [hM _ h2, hM _ h1, hM _ hz])
      (fun z hz => by
        simp only [glue, h _ h1, h _ h2, h _ hz, hν.eq_iff hz (hM _ h1), hν.eq_iff hz (hM _ h2)]
        split_ifs <;> rfl) fun x hx => hps x (by simp [hx])
    refine ⟨i1, ?_, fun y hy => (i3 y hy).trans ?_⟩
    · show (if N (ν p.1) = ν p.2 then 1 else 0) + closed _ (renamed ν r) = _
      rw [i2, closed, h _ h1]
      simp only [hν.eq_iff (hM _ h1) h2]
    · simp only [glue]
      rw [if_neg, if_neg]
      · exact fun e => hy ⟨_, hM _ h2, by rw [e, h _ h2]⟩
      · exact fun e => hy ⟨_, hM _ h1, by rw [e, h _ h1]⟩

/-- The weighted sum does not depend on the names of the ends. -/
theorem total_renamed {Y : Type*} [DecidableEq Y] {ν : X → Y} (hν : Function.Injective ν) (δ : R)
    (cs : List ((R × List (X × X)) × (R × List (X × X)))) {M : X → X} {N : Y → Y}
    (h : ∀ z, N (ν z) = ν (M z)) :
    total δ N (cs.map fun c => ((c.1.1, renamed ν c.1.2), (c.2.1, renamed ν c.2.2))) =
      total δ M cs := by
  induction cs generalizing M N with
  | nil => rfl
  | cons c r ih =>
    obtain ⟨h1, h2⟩ := glueAll_renamed hν h c.1.2
    obtain ⟨h3, h4⟩ := glueAll_renamed hν h c.2.2
    rw [List.map_cons, total, total, h2, h4, ih h1, ih h3]

/-- The sum over all choices, at once. -/
theorem total_eq_sum (δ : R) (w : C → Bool → R) (pairs : C → Bool → List (X × X)) (cs : List C)
    (hcs : cs.Nodup) (M : X → X) :
    total δ M (cs.map fun c => ((w c false, pairs c false), (w c true, pairs c true))) =
      ∑ T ∈ cs.toFinset.powerset, (∏ c ∈ cs.toFinset, w c (decide (c ∈ T))) *
        δ ^ closed M (cs.flatMap fun c => pairs c (decide (c ∈ T))) := by
  induction cs generalizing M with
  | nil => simp [total, closed]
  | cons c cs ih =>
    obtain ⟨hc, hnd⟩ := List.nodup_cons.1 hcs
    have hc' : c ∉ cs.toFinset := by simpa using hc
    have hne : ∀ a ∈ cs, a ≠ c := fun a ha h => hc (h ▸ ha)
    rw [List.toFinset_cons, Finset.sum_powerset_insert hc', List.map_cons, total, ih hnd, ih hnd,
      Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun T hT => ?_
    · have hT' : c ∉ T := fun h => hc' (Finset.mem_powerset.1 hT h)
      rw [Finset.prod_insert hc', List.flatMap_cons, closed_append, pow_add]
      simp only [hT', decide_false]
      ring
    · have e1 : cs.flatMap (fun a => pairs a (decide (a ∈ insert c T))) =
          cs.flatMap fun a => pairs a (decide (a ∈ T)) := by
        simp only [List.flatMap]
        congr 1
        exact List.map_congr_left fun a ha => by simp [hne a ha]
      have e2 : ∏ a ∈ cs.toFinset, w a (decide (a ∈ insert c T)) =
          ∏ a ∈ cs.toFinset, w a (decide (a ∈ T)) :=
        Finset.prod_congr rfl fun a ha => by simp [hne a (by simpa using ha)]
      rw [Finset.prod_insert hc', List.flatMap_cons, closed_append, pow_add, e1, e2]
      simp only [Finset.mem_insert_self, decide_true]
      ring

end Total

section Jones

open Diagram LinkPoly

/-- The coefficient of a smoothing in the Jones state sum, by the sign of the crossing. -/
def jonesWeight {R : Type*} [CommRing R] (x : Rˣ) (positive b : Bool) : R :=
  -(if positive then (x : R) else ((x⁻¹ : Rˣ) : R) ^ 2) * if b then (x : R) else 1

/-- **The Jones state sum of a diagram by joining ends.** -/
theorem jonesAt_eq_total {R : Type*} [CommRing R] (x : Rˣ) {D : PD} (o : D.Orientation)
    (hl : D.loops = 0) {pick : D.Crossing → Bool → List (D.Dart × D.Dart)} (hp : IsPick pick)
    (d₀ : D.Dart) {cs : List D.Crossing} (hcs : ∀ c, c ∈ cs) (hnd : cs.Nodup) :
    jonesAt x D o = total (-(x : R) - ((x⁻¹ : Rˣ) : R)) (cut D.edge d₀) (cs.map fun c =>
      ((jonesWeight x (decide (D.sign o c = 1)) false,
          (pick c false).map fun p => (Sum.inl p.1, Sum.inl p.2)),
        (jonesWeight x (decide (D.sign o c = 1)) true,
          (pick c true).map fun p => (Sum.inl p.1, Sum.inl p.2)))) := by
  classical
  have huniv : cs.toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.2 fun c => by simpa using hcs c
  have hneg : (Finset.univ.filter fun c => D.sign o c = -1) =
      Finset.univ.filter fun c => ¬ D.sign o c = 1 :=
    Finset.filter_congr fun c _ => by
      rcases D.sign_eq_one_or o c with h | h <;> simp [h]
  have hprod : ∀ T : Finset D.Crossing,
      ∏ c, jonesWeight x (decide (D.sign o c = 1)) (decide (c ∈ T)) =
        (-1) ^ D.numCrossings * (x : R) ^ (Finset.univ.filter fun c => D.sign o c = 1).card *
          ((x⁻¹ : Rˣ) : R) ^ (2 * (Finset.univ.filter fun c => D.sign o c = -1).card) *
          (x : R) ^ T.card := fun T => by
    simp only [jonesWeight, neg_eq_neg_one_mul (ite _ _ _), Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, decide_eq_true_eq, Finset.prod_ite,
      one_pow, mul_one, hneg, pow_mul, mul_assoc]
    simp
  rw [total_eq_sum _ _ (fun c b => (pick c b).map fun p => (Sum.inl p.1, Sum.inl p.2)) cs hnd,
    huniv, Finset.powerset_univ, jonesAt, Finset.mul_sum]
  refine (Fintype.sum_equiv
    { toFun := fun T c => decide (c ∈ T)
      invFun := fun s => Finset.univ.filter fun c => s c = true
      left_inv := fun T => by ext; simp
      right_inv := fun s => by funext c; simp } _ _ fun T => ?_).symm
  rw [hprod, numCircles_eq_closed_add_one hl hp d₀ hcs hnd, Nat.add_sub_cancel, mul_assoc]
  simp [pairsAt]

end Jones

end RefinedNotions.EndMatching
