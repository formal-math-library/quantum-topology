/-
Lemma file: the smoothings 100 and 010 of the two diagrams of a third Reidemeister move.
-/
import Canon.Lemmas.Diagram.ConjPlanar
import Canon.Lemmas.Diagram.TriangleSmoothings
import Canon.Lemmas.Diagram.TriangleOriented
import Canon.Lemmas.KhovanovR3.LeePosition

/-!
# The third Reidemeister move: the smoothings `100` and `010` are the same diagram

In Lee's position of the third Reidemeister move (`KhovanovR3.IsLeePosition`) the diagram `D`
with its last three crossings `a`, `b`, `c` smoothed by `1`, `0`, `0` and the diagram `D'` with
its last three crossings smoothed by `0`, `1`, `0` are planar isotopic inside the disc of the
move.  For the codes this is an equality: `KhovanovR3.IsLeePosition.resolve_last_three_eq`.

The arcs of a diagram with crossings smoothed are the arcs of the diagram with the arcs of the
smoothings cut out (`Diagram.detach`, `StateCircles.cutAll`).  The first part of the file is
about lists of cuts of an arbitrary pairing: the order of the cuts and the direction of each arc
do not matter (`StateCircles.cutAll_congr`), and two arcs that the pairing joins end to end can
be replaced by the arc between their other ends (`StateCircles.cutAll_fuse`), as far as the
points away from the arcs are concerned.  No assumption is made on the partners of the outer
ends of the arcs, so arcs of the diagram that leave the disc of the move and come back to it
need no separate treatment.  In the model of the triangle the two lists of six arcs of the
statement both fuse to the same three arcs between the outer darts
(`KhovanovR3.cutAll_triangle_of_first`, `KhovanovR3.cutAll_triangle_of_second`).

The numbers of components without crossings agree because one state has as many circles in
both smoothed diagrams (`KhovanovR3.IsLeePosition.numCircles_eq`).
-/

namespace StateCircles

open Diagram

variable {α : Type*} [DecidableEq α] {e : α → α}

/-- Cutting out the arcs of two lists one after the other. -/
theorem cutAll_append (e : α → α) (l l' : List (α × α)) :
    cutAll e (l ++ l') = cutAll (cutAll e l) l' := by
  induction l generalizing e with
  | nil => rfl
  | cons p l ih => exact ih _

/-- Cutting arcs out of an involution gives an involution. -/
theorem cutAll_involutive (l : List (α × α)) :
    ∀ {e : α → α}, Function.Involutive e → Function.Involutive (cutAll e l) := by
  induction l with
  | nil => exact fun he => he
  | cons p l ih => exact fun he => ih (detach_involutive he _ _)

/-- Cutting arcs out of a map without fixed points gives a map without fixed points. -/
theorem cutAll_ne (l : List (α × α)) :
    ∀ {e : α → α}, (∀ x, e x ≠ x) → ∀ x, cutAll e l x ≠ x := by
  induction l with
  | nil => exact fun hne => hne
  | cons p l ih => exact fun hne => ih (detach_ne hne _ _)

/-- Two partners that are not ends of the arcs cut out stay partners. -/
theorem cutAll_apply_of_pair (l : List (α × α)) :
    ∀ {e : α → α}, Function.Involutive e → ∀ {a b : α}, e a = b →
      (∀ p ∈ l, a ≠ p.1 ∧ b ≠ p.1 ∧ a ≠ p.2 ∧ b ≠ p.2) → cutAll e l a = b := by
  induction l with
  | nil => exact fun _ _ _ h _ => h
  | cons p l ih =>
    intro e he a b h hl
    obtain ⟨h1, h2, h3, h4⟩ := hl p List.mem_cons_self
    exact ih (detach_involutive he _ _) (detach_of_pair he h h1 h2 h3 h4)
      fun q hq => hl q (List.mem_cons_of_mem _ hq)

/-- An arc of the list that does not meet the arcs before it can be cut out first. -/
theorem cutAll_move (l₁ l₂ : List (α × α)) (q : α × α) (hq : q.1 ≠ q.2) :
    ∀ {e : α → α}, Function.Involutive e → (∀ x, e x ≠ x) →
      (∀ p ∈ l₁, p.1 ≠ p.2 ∧ p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) →
      cutAll e (l₁ ++ q :: l₂) = cutAll e (q :: (l₁ ++ l₂)) := by
  induction l₁ with
  | nil => exact fun _ _ _ => rfl
  | cons p l₁ ih =>
    intro e he hne hl
    obtain ⟨h0, h1, h2, h3, h4⟩ := hl p List.mem_cons_self
    show cutAll (detach e p.1 p.2) (l₁ ++ q :: l₂) =
      cutAll (detach (detach e q.1 q.2) p.1 p.2) (l₁ ++ l₂)
    rw [ih (detach_involutive he _ _) (detach_ne hne _ _)
      fun r hr => hl r (List.mem_cons_of_mem _ hr),
      ← detach_detach_comm he hne h0 hq h1 h2 h3 h4]
    rfl

/-- The ends of the arcs of a list: the first ends, then the second ends. -/
def ends (l : List (α × α)) : List α :=
  l.map Prod.fst ++ l.map Prod.snd

omit [DecidableEq α] in
/-- The ends of the arcs of a list with one more arc are pairwise different exactly when the
two ends of the new arc are different, neither is an end of the list, and the ends of the list
are pairwise different. -/
theorem nodup_ends_cons {p : α × α} {l : List (α × α)} :
    (ends (p :: l)).Nodup ↔ p.1 ≠ p.2 ∧ p.1 ∉ ends l ∧ p.2 ∉ ends l ∧ (ends l).Nodup := by
  simp only [ends, List.map_cons, List.cons_append, List.nodup_cons, List.nodup_middle,
    List.mem_append, List.mem_cons, not_or]
  tauto

omit [DecidableEq α] in
/-- An arc with the same two ends as an arc of the list has its ends among the ends of the
list. -/
theorem mem_ends_of_mem {l : List (α × α)} {r : α × α}
    (h : s(r.1, r.2) ∈ l.map fun p => s(p.1, p.2)) : r.1 ∈ ends l ∧ r.2 ∈ ends l := by
  obtain ⟨r', hr', h'⟩ := List.mem_map.1 h
  have h1 : r'.1 ∈ ends l := List.mem_append_left _ (List.mem_map.2 ⟨r', hr', rfl⟩)
  have h2 : r'.2 ∈ ends l := List.mem_append_right _ (List.mem_map.2 ⟨r', hr', rfl⟩)
  rcases Sym2.eq_iff.1 h' with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact ⟨e1 ▸ h1, e2 ▸ h2⟩
  · exact ⟨e2 ▸ h2, e1 ▸ h1⟩

omit [DecidableEq α] in
/-- An arc with the same two ends as an arc of a list with different ends has different ends. -/
theorem ne_of_mem_of_nodup {l : List (α × α)} (hl : (ends l).Nodup) {r : α × α}
    (h : s(r.1, r.2) ∈ l.map fun p => s(p.1, p.2)) : r.1 ≠ r.2 := by
  obtain ⟨r', hr', h'⟩ := List.mem_map.1 h
  have hne : r'.1 ≠ r'.2 := by
    induction l with
    | nil => exact absurd hr' List.not_mem_nil
    | cons p l ih =>
      obtain ⟨h1, h2, h3, h4⟩ := nodup_ends_cons.1 hl
      rcases List.mem_cons.1 hr' with rfl | hr''
      · exact h1
      · exact ih h4 (List.mem_map.2 ⟨r', hr'', h'⟩) hr''
  rcases Sym2.eq_iff.1 h' with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [← e1, ← e2]; exact hne
  · rw [← e1, ← e2]; exact hne.symm

/-- **The order and the direction of the cuts do not matter.**  Two lists of arcs with pairwise
different ends that consist of the same arcs, up to the order of the arcs and the order of the
two ends of each arc, give the same pairing when they are cut out. -/
theorem cutAll_congr (l : List (α × α)) :
    ∀ {e : α → α} (l' : List (α × α)), Function.Involutive e → (∀ x, e x ≠ x) →
      (ends l).Nodup → (l.map fun p => s(p.1, p.2)).Perm (l'.map fun p => s(p.1, p.2)) →
      cutAll e l = cutAll e l' := by
  induction l with
  | nil =>
    intro e l' _ _ _ h
    rw [List.map_nil] at h
    rw [List.map_eq_nil_iff.1 (List.nil_perm.1 h)]
  | cons p l ih =>
    intro e l' he hne hnd h
    obtain ⟨hp12, hp1, hp2, hnd'⟩ := nodup_ends_cons.1 hnd
    have hp : s(p.1, p.2) ∈ l'.map fun p => s(p.1, p.2) := h.subset List.mem_cons_self
    obtain ⟨q, hq, hqp⟩ := List.mem_map.1 hp
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hq
    have h2 : (l.map fun p => s(p.1, p.2)).Perm ((l₁ ++ l₂).map fun p => s(p.1, p.2)) := by
      simp only [List.map_append, List.map_cons] at h
      rw [hqp] at h
      rw [List.map_append]
      exact (h.trans List.perm_middle).cons_inv
    have hqe : (q.1 = p.1 ∧ q.2 = p.2) ∨ (q.1 = p.2 ∧ q.2 = p.1) := Sym2.eq_iff.1 hqp
    have hq12 : q.1 ≠ q.2 := by
      rcases hqe with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2]; exact hp12
      · rw [e1, e2]; exact hp12.symm
    have hq' : detach e q.1 q.2 = detach e p.1 p.2 := by
      rcases hqe with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2]
      · rw [e1, e2]; exact detach_comm he hne hp12.symm
    have hdisj : ∀ r ∈ l₁, r.1 ≠ r.2 ∧ r.1 ≠ q.1 ∧ r.1 ≠ q.2 ∧ r.2 ≠ q.1 ∧ r.2 ≠ q.2 := by
      intro r hr
      have hr' : s(r.1, r.2) ∈ l.map fun p => s(p.1, p.2) :=
        h2.symm.subset (List.mem_map.2 ⟨r, List.mem_append_left _ hr, rfl⟩)
      obtain ⟨m1, m2⟩ := mem_ends_of_mem hr'
      have n1 : r.1 ≠ p.1 := fun h' => hp1 (h' ▸ m1)
      have n2 : r.1 ≠ p.2 := fun h' => hp2 (h' ▸ m1)
      have n3 : r.2 ≠ p.1 := fun h' => hp1 (h' ▸ m2)
      have n4 : r.2 ≠ p.2 := fun h' => hp2 (h' ▸ m2)
      refine ⟨ne_of_mem_of_nodup hnd' hr', ?_⟩
      rcases hqe with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2]; exact ⟨n1, n2, n3, n4⟩
      · rw [e1, e2]; exact ⟨n2, n1, n4, n3⟩
    rw [cutAll_move l₁ l₂ q hq12 he hne hdisj]
    show cutAll (detach e p.1 p.2) l = cutAll (detach e q.1 q.2) (l₁ ++ l₂)
    rw [hq']
    exact ih _ (detach_involutive he _ _) (detach_ne hne _ _) hnd' h2

/-- Cutting arcs out of a pairing carried along by a permutation: the pairing with the
corresponding arcs cut out, carried along. -/
theorem cutAll_conj_perm (ρ : Equiv.Perm α) (l : List (α × α)) :
    ∀ e : α → α, cutAll (fun d => ρ (e (ρ.symm d))) (l.map (Prod.map ρ ρ)) =
      fun d => ρ (cutAll e l (ρ.symm d)) := by
  induction l with
  | nil => exact fun _ => rfl
  | cons p l ih =>
    intro e
    show cutAll (detach (fun d => ρ (e (ρ.symm d))) (ρ p.1) (ρ p.2)) (l.map (Prod.map ρ ρ)) = _
    rw [detach_conj_perm]
    exact ih _

/-- Cutting arcs whose ends are fixed by a permutation commutes with carrying the pairing along
by the permutation. -/
theorem cutAll_conj (ρ : Equiv.Perm α) (l : List (α × α)) (hl : ∀ t ∈ ends l, ρ t = t)
    (e : α → α) :
    cutAll (fun d => ρ (e (ρ.symm d))) l = fun d => ρ (cutAll e l (ρ.symm d)) := by
  have h : l.map (Prod.map ρ ρ) = l := by
    conv_rhs => rw [← List.map_id l]
    refine List.map_congr_left fun p hp => Prod.ext ?_ ?_
    · exact hl _ (List.mem_append_left _ (List.mem_map.2 ⟨p, hp, rfl⟩))
    · exact hl _ (List.mem_append_right _ (List.mem_map.2 ⟨p, hp, rfl⟩))
  rw [← cutAll_conj_perm, h]

omit [DecidableEq α] in
/-- A property of all ends of the arcs of a list holds for the two ends of each arc. -/
theorem ne_of_mem_ends {l : List (α × α)} {P : α → Prop} (hl : ∀ t ∈ ends l, P t) {p : α × α}
    (hp : p ∈ l) : P p.1 ∧ P p.2 :=
  ⟨hl _ (List.mem_append_left _ (List.mem_map.2 ⟨p, hp, rfl⟩)),
    hl _ (List.mem_append_right _ (List.mem_map.2 ⟨p, hp, rfl⟩))⟩

/-- **Fusion of two cuts in a list.**  If `x` and `z` are partners, cutting out the arcs from
`y` to `x` and from `z` to `w` and then further arcs away from these four points gives, away
from the four points, the same pairing as cutting out the arc from `y` to `w` and then the
further arcs. -/
theorem cutAll_fuse (he : Function.Involutive e) (hne : ∀ x, e x ≠ x) {x y z w : α}
    (hxy : x ≠ y) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) (h : e x = z)
    (l : List (α × α)) (hl : ∀ t ∈ ends l, t ≠ x ∧ t ≠ y ∧ t ≠ z ∧ t ≠ w)
    {d : α} (hdx : d ≠ x) (hdy : d ≠ y) (hdz : d ≠ z) (hdw : d ≠ w) :
    cutAll e ((y, x) :: (z, w) :: l) d = cutAll e ((y, w) :: l) d := by
  show cutAll (detach (detach e y x) z w) l d = cutAll (detach e y w) l d
  rw [detach_comm he hne hxy.symm, detach_detach_fuse he hne hxy hxw hyz hyw hzw h,
    cutAll_conj (Equiv.swap x w) l
      (fun t ht => Equiv.swap_apply_of_ne_of_ne (hl t ht).1 (hl t ht).2.2.2) (detach e y w)]
  show Equiv.swap x w (cutAll (detach e y w) l ((Equiv.swap x w).symm d)) = _
  rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hdx hdw]
  have hi := detach_involutive he y w
  have hF := cutAll_involutive l hi
  have hFw : cutAll (detach e y w) l w = y :=
    cutAll_apply_of_pair l hi (detach_right hne hyw) fun p hp =>
      ⟨(ne_of_mem_ends hl hp).1.2.2.2.symm, (ne_of_mem_ends hl hp).1.2.1.symm,
        (ne_of_mem_ends hl hp).2.2.2.2.symm, (ne_of_mem_ends hl hp).2.2.1.symm⟩
  have hFx : cutAll (detach e y w) l x = z :=
    cutAll_apply_of_pair l hi (detach_of_pair he h hxy hyz.symm hxw hzw) fun p hp =>
      ⟨(ne_of_mem_ends hl hp).1.1.symm, (ne_of_mem_ends hl hp).1.2.2.1.symm,
        (ne_of_mem_ends hl hp).2.1.symm, (ne_of_mem_ends hl hp).2.2.2.1.symm⟩
  apply Equiv.swap_apply_of_ne_of_ne
  · intro h'
    have h2 := hF d
    rw [h', hFx] at h2
    exact hdz h2.symm
  · intro h'
    have h2 := hF d
    rw [h', hFw] at h2
    exact hdy h2.symm

/-- Fusion of two cuts after the arcs of a first list, which do not end at the two partners. -/
theorem cutAll_fuse_append (he : Function.Involutive e) (hne : ∀ x, e x ≠ x) {x y z w : α}
    (hxy : x ≠ y) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) (h : e x = z)
    (l₀ : List (α × α)) (hl₀ : ∀ t ∈ ends l₀, t ≠ x ∧ t ≠ z)
    (l : List (α × α)) (hl : ∀ t ∈ ends l, t ≠ x ∧ t ≠ y ∧ t ≠ z ∧ t ≠ w)
    {d : α} (hdx : d ≠ x) (hdy : d ≠ y) (hdz : d ≠ z) (hdw : d ≠ w) :
    cutAll e (l₀ ++ (y, x) :: (z, w) :: l) d = cutAll e (l₀ ++ (y, w) :: l) d := by
  rw [cutAll_append, cutAll_append]
  refine cutAll_fuse (cutAll_involutive l₀ he) (cutAll_ne l₀ hne) hxy hxw hyz hyw hzw ?_ l hl
    hdx hdy hdz hdw
  exact cutAll_apply_of_pair l₀ he h fun p hp =>
    ⟨(ne_of_mem_ends hl₀ hp).1.1.symm, (ne_of_mem_ends hl₀ hp).1.2.symm,
      (ne_of_mem_ends hl₀ hp).2.1.symm, (ne_of_mem_ends hl₀ hp).2.2.symm⟩

/-- **Three chains of cuts.**  Let twelve different points `pt 0`, …, `pt 11` be given, and let
`pt 1` and `pt 2`, `pt 3` and `pt 4`, `pt 7` and `pt 8` be partners.  Cutting out the six arcs
from `pt 0` to `pt 1`, from `pt 2` to `pt 3`, …, from `pt 10` to `pt 11` gives, away from the
twelve points, the same pairing as cutting out the three arcs from `pt 0` to `pt 5`, from `pt 6`
to `pt 9` and from `pt 10` to `pt 11`: the arcs joined end to end by the pairing fuse. -/
theorem cutAll_chains (he : Function.Involutive e) (hne : ∀ x, e x ≠ x) {pt : Fin 12 → α}
    (hpt : Function.Injective pt) (h12 : e (pt 1) = pt 2) (h34 : e (pt 3) = pt 4)
    (h78 : e (pt 7) = pt 8) {d : α} (hd : d ∉ Set.range pt) :
    cutAll e [(pt 0, pt 1), (pt 2, pt 3), (pt 4, pt 5), (pt 6, pt 7), (pt 8, pt 9),
        (pt 10, pt 11)] d =
      cutAll e [(pt 0, pt 5), (pt 6, pt 9), (pt 10, pt 11)] d := by
  have n : ∀ {i j : Fin 12}, i ≠ j → pt i ≠ pt j := fun h => hpt.ne h
  have hd' : ∀ i, d ≠ pt i := fun i h => hd ⟨i, h.symm⟩
  have key : ∀ (is : List (Fin 12 × Fin 12)) (js : List (Fin 12)),
      (∀ i ∈ is.map Prod.fst ++ is.map Prod.snd, ∀ j ∈ js, i ≠ j) →
      ∀ t ∈ ends (is.map fun p => (pt p.1, pt p.2)), ∀ j ∈ js, t ≠ pt j := by
    intro is js h t ht j hj
    rw [ends, List.map_map, List.map_map] at ht
    rcases List.mem_append.1 ht with ht | ht
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
      exact n (h _ (List.mem_append_left _ (List.mem_map.2 ⟨p, hp, rfl⟩)) j hj)
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
      exact n (h _ (List.mem_append_right _ (List.mem_map.2 ⟨p, hp, rfl⟩)) j hj)
  have s1 := cutAll_fuse he hne (x := pt 1) (y := pt 0) (z := pt 2) (w := pt 3)
    (n (by decide)) (n (by decide)) (n (by decide)) (n (by decide)) (n (by decide)) h12
    [(pt 4, pt 5), (pt 6, pt 7), (pt 8, pt 9), (pt 10, pt 11)]
    (fun t ht => by
      have k := key [(4, 5), (6, 7), (8, 9), (10, 11)] [1, 0, 2, 3] (by decide) t ht
      exact ⟨k 1 (by decide), k 0 (by decide), k 2 (by decide), k 3 (by decide)⟩)
    (hd' 1) (hd' 0) (hd' 2) (hd' 3)
  have s2 := cutAll_fuse he hne (x := pt 3) (y := pt 0) (z := pt 4) (w := pt 5)
    (n (by decide)) (n (by decide)) (n (by decide)) (n (by decide)) (n (by decide)) h34
    [(pt 6, pt 7), (pt 8, pt 9), (pt 10, pt 11)]
    (fun t ht => by
      have k := key [(6, 7), (8, 9), (10, 11)] [3, 0, 4, 5] (by decide) t ht
      exact ⟨k 3 (by decide), k 0 (by decide), k 4 (by decide), k 5 (by decide)⟩)
    (hd' 3) (hd' 0) (hd' 4) (hd' 5)
  have s3 := cutAll_fuse_append he hne (x := pt 7) (y := pt 6) (z := pt 8) (w := pt 9)
    (n (by decide)) (n (by decide)) (n (by decide)) (n (by decide)) (n (by decide)) h78
    [(pt 0, pt 5)]
    (fun t ht => by
      have k := key [(0, 5)] [7, 8] (by decide) t ht
      exact ⟨k 7 (by decide), k 8 (by decide)⟩)
    [(pt 10, pt 11)]
    (fun t ht => by
      have k := key [(10, 11)] [7, 6, 8, 9] (by decide) t ht
      exact ⟨k 7 (by decide), k 6 (by decide), k 8 (by decide), k 9 (by decide)⟩)
    (hd' 7) (hd' 6) (hd' 8) (hd' 9)
  exact s1.trans (s2.trans s3)

section Local

variable {L : Type*}

omit [DecidableEq α] in
/-- The ends of the images of the arcs of a list are the images of the ends. -/
theorem ends_map (j : L → α) (l : List (L × L)) :
    ends (l.map (Prod.map j j)) = (ends l).map j := by
  simp only [ends, List.map_append, List.map_map]
  rfl

omit [DecidableEq α] in
/-- The unordered pairs of ends of the images of the arcs of a list are the images of the
unordered pairs of ends. -/
theorem map_sym_map (j : L → α) (l : List (L × L)) :
    ((l.map (Prod.map j j)).map fun p => s(p.1, p.2)) =
      (l.map fun p => s(p.1, p.2)).map (Sym2.map j) := by
  simp only [List.map_map]
  rfl

/-- The order and the direction of cuts named in a local picture do not matter. -/
theorem cutAll_map_congr (he : Function.Involutive e) (hne : ∀ x, e x ≠ x) {j : L → α}
    (hj : Function.Injective j) {l l' : List (L × L)} (hnd : (ends l).Nodup)
    (h : (l.map fun p => s(p.1, p.2)).Perm (l'.map fun p => s(p.1, p.2))) :
    cutAll e (l.map (Prod.map j j)) = cutAll e (l'.map (Prod.map j j)) := by
  refine cutAll_congr _ _ he hne ?_ ?_
  · rw [ends_map]
    exact hnd.map hj
  · rw [map_sym_map, map_sym_map]
    exact h.map _

/-- The six arcs of three chains named by `π`: a chain of three arcs, a chain of two arcs and
a single arc. -/
def chainArcs (π : Fin 12 → L) : List (L × L) :=
  [(π 0, π 1), (π 2, π 3), (π 4, π 5), (π 6, π 7), (π 8, π 9), (π 10, π 11)]

/-- The three arcs that join the ends of the three chains named by `π`. -/
def chainEnds (π : Fin 12 → L) : List (L × L) :=
  [(π 0, π 5), (π 6, π 9), (π 10, π 11)]

/-- **Two lists of cuts with the same fused arcs.**  Let `j` name twelve different points by a
local picture, in which the pairing joins the inner points as `σ` says.  Let `l` and `l'` be
lists of six arcs of the local picture, each consisting, up to order and direction, of a chain
of three arcs, a chain of two arcs and a single arc, consecutive arcs of a chain being joined by
the pairing, as named by `π` and `π'`.  If the two triples of chains have the same pairs of
ends, then cutting out `l` and cutting out `l'` give the same pairing away from the twelve
points. -/
theorem cutAll_eq_of_chains (he : Function.Involutive e) (hne : ∀ x, e x ≠ x) {j : L → α}
    (hj : Function.Injective j) {inner : L → Prop} {σ : L → L}
    (hσ : ∀ p, inner p → e (j p) = j (σ p)) (π π' : Fin 12 → L)
    (hπ : Function.Injective π) (hπ' : Function.Injective π')
    (hc : (inner (π 1) ∧ σ (π 1) = π 2) ∧ (inner (π 3) ∧ σ (π 3) = π 4) ∧
      inner (π 7) ∧ σ (π 7) = π 8)
    (hc' : (inner (π' 1) ∧ σ (π' 1) = π' 2) ∧ (inner (π' 3) ∧ σ (π' 3) = π' 4) ∧
      inner (π' 7) ∧ σ (π' 7) = π' 8)
    {l l' : List (L × L)} (hnd : (ends l).Nodup) (hnd' : (ends l').Nodup)
    (hl : (l.map fun p => s(p.1, p.2)).Perm ((chainArcs π).map fun p => s(p.1, p.2)))
    (hl' : (l'.map fun p => s(p.1, p.2)).Perm ((chainArcs π').map fun p => s(p.1, p.2)))
    (hout : ((chainEnds π).map fun p => s(p.1, p.2)).Perm
      ((chainEnds π').map fun p => s(p.1, p.2)))
    {d : α} (hd : d ∉ Set.range j) :
    cutAll e (l.map (Prod.map j j)) d = cutAll e (l'.map (Prod.map j j)) d := by
  have key : ∀ (ρ : Fin 12 → L), Function.Injective ρ →
      ((inner (ρ 1) ∧ σ (ρ 1) = ρ 2) ∧ (inner (ρ 3) ∧ σ (ρ 3) = ρ 4) ∧
        inner (ρ 7) ∧ σ (ρ 7) = ρ 8) →
      cutAll e ((chainArcs ρ).map (Prod.map j j)) d =
        cutAll e ((chainEnds ρ).map (Prod.map j j)) d := by
    intro ρ hρ ⟨⟨i1, e1⟩, ⟨i3, e3⟩, i7, e7⟩
    refine cutAll_chains he hne (pt := j ∘ ρ) (hj.comp hρ) ?_ ?_ ?_ ?_
    · exact (hσ _ i1).trans (congrArg j e1)
    · exact (hσ _ i3).trans (congrArg j e3)
    · exact (hσ _ i7).trans (congrArg j e7)
    · rintro ⟨i, rfl⟩
      exact hd ⟨ρ i, rfl⟩
  have hndE : (ends (chainEnds π)).Nodup :=
    (List.Nodup.map hπ (by decide : ([0, 6, 10, 5, 9, 11] : List (Fin 12)).Nodup) : _)
  rw [cutAll_map_congr he hne hj hnd hl, key π hπ hc, cutAll_map_congr he hne hj hndE hout,
    ← key π' hπ' hc', ← cutAll_map_congr he hne hj hnd' hl']

end Local

end StateCircles

namespace KhovanovR3

open Diagram StateCircles LDart

/-- The two arcs of the smoothing with corner-cutting bits `κ` at the crossing of the dart `u`
of the model. -/
def locArcs (κ : Fin 3 → Bool) (u : LDart) : List (LDart × LDart) :=
  [(u, sig κ u), (sh u, sig κ (sh u))]

/-- The three chains of the arcs of the smoothings `0`, `0` and the corner-cutting smoothing
at the corners `0`, `1`, `2` of the model, in the order of `StateCircles.chainArcs`. -/
def chainA : Fin 12 → LDart :=
  ![(0, 3), (0, 0), (2, 1), (2, 0), (1, 1), (1, 2), (0, 2), (0, 1), (1, 0), (1, 3), (2, 2), (2, 3)]

/-- The three chains of the images of the arcs of `KhovanovR3.chainA` under the exchange of
passages. -/
def chainA' : Fin 12 → LDart :=
  ![(0, 3), (2, 0), (1, 1), (0, 0), (2, 1), (1, 2), (2, 3), (1, 0), (0, 1), (2, 2), (0, 2), (1, 3)]

/-- The three chains of the arcs of the smoothings when the corner `1` is the one cut off, in
the order of `StateCircles.chainArcs`. -/
def chainB : Fin 12 → LDart :=
  ![(0, 2), (0, 1), (1, 0), (1, 1), (2, 0), (2, 3), (0, 3), (0, 0), (2, 1), (2, 2), (1, 2), (1, 3)]

/-- The three chains of the images of the arcs of `KhovanovR3.chainB` under the exchange of
passages. -/
def chainB' : Fin 12 → LDart :=
  ![(2, 3), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2), (1, 2), (2, 1), (0, 0), (1, 3), (0, 3), (2, 2)]

variable {α : Type*} [DecidableEq α] {e : α → α}

/-- **The two lists of cuts at a triangle, third corner cut off.**  Let `j` name twelve
different points by the model of a triangle whose sides are arcs of the pairing `e`.  Cutting
out the arcs of the smoothing that cuts off the corner `2` only, crossing by crossing in the
order `2`, `0`, `1`, gives away from the twelve points the same pairing as cutting out the
images under the exchange of passages of the same arcs, in the order `2`, `1`, `0`; the darts
`t` used to name the arcs of each crossing are arbitrary. -/
theorem cutAll_triangle_of_first (he : Function.Involutive e) (hne : ∀ x, e x ≠ x) {j : LDart → α}
    (hj : Function.Injective j) (hσ : ∀ u, inner u = true → e (j u) = j (ehat u))
    (t₀ t₁ t₂ t₀' t₁' t₂' : ZMod 4) {d : α} (hd : d ∉ Set.range j) :
    cutAll e ((locArcs ![false, false, true] (2, t₂) ++ (locArcs ![false, false, true] (0, t₀) ++
        locArcs ![false, false, true] (1, t₁))).map (Prod.map j j)) d =
      cutAll e (((locArcs ![false, false, true] (2, t₂') ++
        (locArcs ![false, false, true] (1, t₁') ++
          locArcs ![false, false, true] (0, t₀'))).map (Prod.map tauL tauL)).map
            (Prod.map j j)) d := by
  refine cutAll_eq_of_chains he hne hj hσ chainA chainA' (by decide) (by decide) (by decide)
    (by decide) ?_ ?_ ?_ ?_ (by decide) hd
  · revert t₀ t₁ t₂
    decide
  · revert t₀' t₁' t₂'
    decide
  · revert t₀ t₁ t₂
    decide
  · revert t₀' t₁' t₂'
    decide

/-- **The two lists of cuts at a triangle, second corner cut off.**  The same as
`KhovanovR3.cutAll_triangle_of_first` for the smoothing that cuts off the corner `1` only, the
crossings being taken in the order `1`, `0`, `2` and, for the images under the exchange of
passages, `1`, `2`, `0`. -/
theorem cutAll_triangle_of_second (he : Function.Involutive e) (hne : ∀ x, e x ≠ x) {j : LDart → α}
    (hj : Function.Injective j) (hσ : ∀ u, inner u = true → e (j u) = j (ehat u))
    (t₀ t₁ t₂ t₀' t₁' t₂' : ZMod 4) {d : α} (hd : d ∉ Set.range j) :
    cutAll e ((locArcs ![false, true, false] (1, t₁) ++ (locArcs ![false, true, false] (0, t₀) ++
        locArcs ![false, true, false] (2, t₂))).map (Prod.map j j)) d =
      cutAll e (((locArcs ![false, true, false] (1, t₁') ++
        (locArcs ![false, true, false] (2, t₂') ++
          locArcs ![false, true, false] (0, t₀'))).map (Prod.map tauL tauL)).map
            (Prod.map j j)) d := by
  refine cutAll_eq_of_chains he hne hj hσ chainB chainB' (by decide) (by decide) (by decide)
    (by decide) ?_ ?_ ?_ ?_ (by decide) hd
  · revert t₀ t₁ t₂
    decide
  · revert t₀' t₁' t₂'
    decide
  · revert t₀ t₁ t₂
    decide
  · revert t₀' t₁' t₂'
    decide

end KhovanovR3

namespace Diagram

namespace PD

open StateCircles

variable (D : PD)

/-- The two arcs of the smoothing of the state `s` at the crossing of the dart `u`. -/
def smoothArcs (s : D.State) (u : D.Dart) : List (D.Dart × D.Dart) :=
  [(u, D.smooth s u), (D.opp u, D.smooth s (D.opp u))]

variable {D} in
/-- The arcs of the smoothing of a state at a crossing only depend on the value of the state at
that crossing. -/
theorem smoothArcs_congr {s s' : D.State} {u : D.Dart} (h : s u.1 = s' u.1) :
    D.smoothArcs s u = D.smoothArcs s' u := by
  unfold smoothArcs
  rw [KhovanovR3.smooth_congr h, KhovanovR3.smooth_congr (d := D.opp u) h]

/-- The arcs of a smoothing of a crossing, as the arcs of the diagram with the two arcs of the
smoothing cut out. -/
theorem resolveEdge_eq_cutAll (c : D.Crossing) (b : Bool) :
    D.resolveEdge c b = cutAll D.edge (D.smoothArcs (fun _ => b) (c, 0)) :=
  D.resolveEdge_eq_detach c b

/-- Cuts of the arcs of a smoothed diagram, in terms of the darts of the diagram. -/
theorem resolveDart_cutAll (c : D.Crossing) (b : Bool)
    (es : List ((D.resolve c b).Dart × (D.resolve c b).Dart)) (v : (D.resolve c b).Dart) :
    D.resolveDart c b (cutAll (D.resolve c b).edge es v) =
      cutAll D.edge (D.smoothArcs (fun _ => b) (c, 0) ++
        es.map (Prod.map (D.resolveDart c b) (D.resolveDart c b))) (D.resolveDart c b v) := by
  rw [cutAll_append, ← resolveEdge_eq_cutAll]
  exact ((cutAll_map (D.resolveDart_injective c b) es (D.resolve c b).edge (D.resolveEdge c b)
    (D.resolveEdge_involutive c b) fun l => (D.resolveDart_edge c b l).symm).1 v).symm

/-- The arcs of a smoothing of a crossing of a smoothed diagram are arcs of a smoothing of the
diagram. -/
theorem map_smoothArcs_resolveDart (c : D.Crossing) (b t : Bool) (w : (D.resolve c b).Dart) :
    ((D.resolve c b).smoothArcs (fun _ => t) w).map
        (Prod.map (D.resolveDart c b) (D.resolveDart c b)) =
      D.smoothArcs (fun _ => t) (D.resolveDart c b w) := by
  show [(D.resolveDart c b w, D.resolveDart c b ((D.resolve c b).smooth (fun _ => t) w)),
    (D.resolveDart c b ((D.resolve c b).opp w),
      D.resolveDart c b ((D.resolve c b).smooth (fun _ => t) ((D.resolve c b).opp w)))] = _
  rw [D.resolveDart_smooth c b (fun _ => t) w,
    D.resolveDart_smooth c b (fun _ => t) ((D.resolve c b).opp w)]
  rfl

/-- **Three smoothings as cuts.**  The arcs of a diagram with three crossings smoothed one after
the other are, in terms of the darts of the diagram, its arcs with the two arcs of each of the
three smoothings cut out. -/
theorem resolveDart_resolveDart_resolveDart_edge (c : D.Crossing) (s₃ : Bool)
    (b₁ : (D.resolve c s₃).Crossing) (s₂ : Bool)
    (a₂ : ((D.resolve c s₃).resolve b₁ s₂).Crossing) (s₁ : Bool)
    (u : (((D.resolve c s₃).resolve b₁ s₂).resolve a₂ s₁).Dart) :
    D.resolveDart c s₃ ((D.resolve c s₃).resolveDart b₁ s₂
        (((D.resolve c s₃).resolve b₁ s₂).resolveDart a₂ s₁
          ((((D.resolve c s₃).resolve b₁ s₂).resolve a₂ s₁).edge u))) =
      cutAll D.edge (D.smoothArcs (fun _ => s₃) (c, 0) ++
        (D.smoothArcs (fun _ => s₂) (skip c b₁, 0) ++
          D.smoothArcs (fun _ => s₁) (skip c (skip b₁ a₂), 0)))
        (D.resolveDart c s₃ ((D.resolve c s₃).resolveDart b₁ s₂
          (((D.resolve c s₃).resolve b₁ s₂).resolveDart a₂ s₁ u))) := by
  rw [((D.resolve c s₃).resolve b₁ s₂).resolveDart_edge a₂ s₁ u,
    ((D.resolve c s₃).resolve b₁ s₂).resolveEdge_eq_cutAll a₂ s₁,
    (D.resolve c s₃).resolveDart_cutAll b₁ s₂, D.resolveDart_cutAll c s₃, List.map_append,
    (D.resolve c s₃).map_smoothArcs_resolveDart b₁ s₂ s₁, D.map_smoothArcs_resolveDart c s₃ s₂,
    D.map_smoothArcs_resolveDart c s₃ s₁]
  rfl

/-- Below the crossing `c`, the crossings other than `c` keep their places. -/
theorem skip_val_of_lt {n : ℕ} (c : Fin n) (i : Fin (n - 1)) (h : i.1 < c.1) :
    (skip c i).1 = i.1 := by
  rw [skip_val, if_pos h]

/-- The dart of the diagram from which a dart of the diagram with three crossings smoothed one
after the other comes. -/
def resolveDart₃ (c : D.Crossing) (s₃ : Bool) (b₁ : (D.resolve c s₃).Crossing) (s₂ : Bool)
    (a₂ : ((D.resolve c s₃).resolve b₁ s₂).Crossing) (s₁ : Bool)
    (u : (((D.resolve c s₃).resolve b₁ s₂).resolve a₂ s₁).Dart) : D.Dart :=
  D.resolveDart c s₃ ((D.resolve c s₃).resolveDart b₁ s₂
    (((D.resolve c s₃).resolve b₁ s₂).resolveDart a₂ s₁ u))

/-- Different darts of the diagram with three crossings smoothed come from different darts. -/
theorem resolveDart₃_injective (c : D.Crossing) (s₃ : Bool) (b₁ : (D.resolve c s₃).Crossing)
    (s₂ : Bool) (a₂ : ((D.resolve c s₃).resolve b₁ s₂).Crossing) (s₁ : Bool) :
    Function.Injective (D.resolveDart₃ c s₃ b₁ s₂ a₂ s₁) :=
  (D.resolveDart_injective c s₃).comp (((D.resolve c s₃).resolveDart_injective b₁ s₂).comp
    (((D.resolve c s₃).resolve b₁ s₂).resolveDart_injective a₂ s₁))

/-- If the three smoothed crossings come after all the others, in decreasing order, every other
crossing keeps its place. -/
theorem resolveDart₃_fst_val (c : D.Crossing) (s₃ : Bool) (b₁ : (D.resolve c s₃).Crossing)
    (s₂ : Bool) (a₂ : ((D.resolve c s₃).resolve b₁ s₂).Crossing) (s₁ : Bool)
    (hb : (b₁ : ℕ) < c) (ha : (a₂ : ℕ) < b₁)
    (u : (((D.resolve c s₃).resolve b₁ s₂).resolve a₂ s₁).Dart) (hu : (u.1 : ℕ) < a₂) :
    ((D.resolveDart₃ c s₃ b₁ s₂ a₂ s₁ u).1 : ℕ) = u.1 :=
  have h1 : (skip a₂ u.1).1 = u.1.1 := skip_val_of_lt a₂ u.1 hu
  have h2 : (skip b₁ (skip a₂ u.1)).1 = (skip a₂ u.1).1 :=
    skip_val_of_lt b₁ _ (lt_of_eq_of_lt h1 (hu.trans ha))
  have h3 : (skip c (skip b₁ (skip a₂ u.1))).1 = (skip b₁ (skip a₂ u.1)).1 :=
    skip_val_of_lt c _ (lt_of_eq_of_lt (h2.trans h1) ((hu.trans ha).trans hb))
  h3.trans (h2.trans h1)

/-- The number of circles of a state of a diagram with three crossings smoothed is the number
of circles of the state of the diagram that smooths the three crossings in the same way. -/
theorem numCircles_resolve₃ (c : D.Crossing) (s₃ : Bool) (b₁ : (D.resolve c s₃).Crossing)
    (s₂ : Bool) (a₂ : ((D.resolve c s₃).resolve b₁ s₂).Crossing) (s₁ : Bool) (s : D.State)
    (h₃ : s c = s₃) (h₂ : s (skip c b₁) = s₂) (h₁ : s (skip c (skip b₁ a₂)) = s₁) :
    (((D.resolve c s₃).resolve b₁ s₂).resolve a₂ s₁).numCircles
        (fun k => s (skip c (skip b₁ (skip a₂ k)))) = D.numCircles s :=
  (((D.resolve c s₃).resolve b₁ s₂).numCircles_resolve_of_eq a₂ s₁
    (fun k => s (skip c (skip b₁ k))) h₁).trans
    (((D.resolve c s₃).numCircles_resolve_of_eq b₁ s₂ (fun k => s (skip c k)) h₂).trans
      (D.numCircles_resolve_of_eq c s₃ s h₃))

/-- Two codes are equal when the identification of their crossings in their order carries the
arcs of one to the arcs of the other and over strands to over strands, and some state has the
same number of circles in both. -/
theorem eq_of_cast {D₁ D₂ : PD} (hn : D₁.numCrossings = D₂.numCrossings)
    (hedge : ∀ u : D₁.Dart,
      D₂.edge (Fin.cast hn u.1, u.2) = (Fin.cast hn (D₁.edge u).1, (D₁.edge u).2))
    (hover : ∀ u : D₁.Dart, D₂.isOver (Fin.cast hn u.1, u.2) = D₁.isOver u) (s : D₂.State)
    (hs : D₁.numCircles (fun k => s (Fin.cast hn k)) = D₂.numCircles s) : D₁ = D₂ := by
  obtain ⟨n₁, e₁, h1, h2, io₁, h3, l₁⟩ := D₁
  obtain ⟨n₂, e₂, h1', h2', io₂, h3', l₂⟩ := D₂
  obtain rfl : n₁ = n₂ := hn
  have he : e₁ = e₂ := funext fun u => (hedge u).symm
  have hio : io₁ = io₂ := funext fun u => (hover u).symm
  have hiso : IsIsoVia ⟨n₁, e₁, h1, h2, io₁, h3, l₁⟩ ⟨n₁, e₂, h1', h2', io₂, h3', l₂⟩
      (Equiv.refl _) fun _ => 0 := by
    refine IsIsoVia.of_numCircles_eq (fun k i => ?_) (fun k i => ?_) s hs
    · rw [add_zero, add_zero]
      exact hedge (k, i)
    · rw [add_zero]
      exact hover (k, i)
  exact mk_eq_mk he hio hiso.loops_eq _ _ _ _ _ _

end PD

end Diagram

namespace KhovanovR3

open Diagram PD StateCircles LDart

variable {D D' : PD} {x y z : D.Dart}

/-- The passage across a crossing of the triangle, in the model. -/
theorem opp_chart (u : LDart) : D.opp (chart x y z u) = chart x y z (sh u) :=
  Prod.ext rfl (add_assoc _ _ _)

/-- The arcs of a smoothing at a crossing of the triangle, in the model. -/
theorem smoothArcs_chart (s : D.State) (u : LDart) :
    D.smoothArcs s (chart x y z u) =
      (locArcs (cutBits D x y z s) u).map (Prod.map (chart x y z) (chart x y z)) := by
  show [(chart x y z u, D.smooth s (chart x y z u)),
    (D.opp (chart x y z u), D.smooth s (D.opp (chart x y z u)))] = _
  rw [opp_chart, smooth_chart, smooth_chart]
  rfl

/-- A dart at a crossing of the triangle, in the model. -/
theorem dart_eq_chart (m : Fin 3) (i : ZMod 4) :
    (((corner x y z m).1, i) : D.Dart) = chart x y z (m, i - (corner x y z m).2) :=
  Prod.ext rfl (add_sub_cancel _ _).symm

/-- The exchange of passages on arcs named in the model. -/
theorem map_trianglePerm_chart (h : IsTriangle D x y z) (l : List (LDart × LDart)) :
    (l.map (Prod.map (chart x y z) (chart x y z))).map
        (Prod.map (D.trianglePerm x y z) (D.trianglePerm x y z)) =
      (l.map (Prod.map tauL tauL)).map (Prod.map (chart x y z) (chart x y z)) := by
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun p _ => ?_
  exact Prod.ext (trianglePerm_chart h p.1) (trianglePerm_chart h p.2)

variable {a b c : D.Crossing} {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4}

/-- **The smoothings `100` before and `010` after the move, as cuts.**  In Lee's position, let
the state smooth `a` by `1` and `b`, `c` by `0`.  Away from the triangle, cutting the arcs of
its smoothings at `c`, `b`, `a` out of the arcs of `D` gives the same pairing as cutting out the
images under the exchange of passages of the arcs of its smoothings at `c`, `a`, `b`, whichever
darts at the crossings are used to name the arcs. -/
theorem IsLeePosition.cutAll_smoothArcs_eq (hL : IsLeePosition D D' a b c x y z e r)
    (i₀ i₁ i₂ i₀' i₁' i₂' : ZMod 4) {d : D.Dart} (hd : ¬ IsTri x y z d) :
    cutAll D.edge (D.smoothArcs (fun k => decide (k = a)) (c, i₂) ++
        (D.smoothArcs (fun k => decide (k = a)) (b, i₀) ++
          D.smoothArcs (fun k => decide (k = a)) (a, i₁))) d =
      cutAll D.edge ((D.smoothArcs (fun k => decide (k = a)) (c, i₂') ++
        (D.smoothArcs (fun k => decide (k = a)) (a, i₁') ++
          D.smoothArcs (fun k => decide (k = a)) (b, i₀'))).map
            (Prod.map (D.trianglePerm x y z) (D.trianglePerm x y z))) d := by
  have hT := hL.isTriangle
  have hd' : d ∉ Set.range (chart x y z) := fun ⟨u, hu⟩ => hd ⟨u, hu.symm⟩
  have hb : ∀ i : ZMod 4, ((b, i) : D.Dart) = chart x y z (0, i - x.2) := fun i => by
    rw [← hL.fst_x]
    exact dart_eq_chart 0 i
  have hab := hL.ne_ab
  have hac := hL.ne_ac
  have hbc := hL.ne_bc
  rcases hL.fst_yz with ⟨hy, hz⟩ | ⟨hy, hz⟩
  · have ha : ∀ i : ZMod 4, ((a, i) : D.Dart) = chart x y z (1, i - y.2) := fun i => by
      rw [← hy]
      exact dart_eq_chart 1 i
    have hc : ∀ i : ZMod 4, ((c, i) : D.Dart) = chart x y z (2, i - z.2) := fun i => by
      rw [← hz]
      exact dart_eq_chart 2 i
    have hκ : cutBits D x y z (fun k => decide (k = a)) = ![false, false, true] := by
      funext i
      fin_cases i
      · show (D.isOver x == decide (x.1 = a)) = false
        rw [hL.over_x, hL.fst_x, decide_eq_false hab.symm]
        rfl
      · show (D.isOver y == decide (y.1 = a)) = false
        rw [hL.over_y, hy, decide_eq_true rfl]
        rfl
      · show (D.isOver z == decide (z.1 = a)) = true
        rw [hL.over_z, hz, decide_eq_false hac.symm]
        rfl
    rw [hc, hb, ha, hc, ha, hb]
    simp only [smoothArcs_chart, hκ]
    rw [← List.map_append, ← List.map_append, ← List.map_append, ← List.map_append,
      map_trianglePerm_chart hT]
    exact cutAll_triangle_of_first D.edge_edge D.edge_ne (chart_injective hT)
      (fun u hu => edge_chart hT hu) _ _ _ _ _ _ hd'
  · have ha : ∀ i : ZMod 4, ((a, i) : D.Dart) = chart x y z (2, i - z.2) := fun i => by
      rw [← hz]
      exact dart_eq_chart 2 i
    have hc : ∀ i : ZMod 4, ((c, i) : D.Dart) = chart x y z (1, i - y.2) := fun i => by
      rw [← hy]
      exact dart_eq_chart 1 i
    have hκ : cutBits D x y z (fun k => decide (k = a)) = ![false, true, false] := by
      funext i
      fin_cases i
      · show (D.isOver x == decide (x.1 = a)) = false
        rw [hL.over_x, hL.fst_x, decide_eq_false hab.symm]
        rfl
      · show (D.isOver y == decide (y.1 = a)) = true
        rw [hL.over_y, hy, decide_eq_false hac.symm]
        rfl
      · show (D.isOver z == decide (z.1 = a)) = false
        rw [hL.over_z, hz, decide_eq_true rfl]
        rfl
    rw [hc, hb, ha, hc, ha, hb]
    simp only [smoothArcs_chart, hκ]
    rw [← List.map_append, ← List.map_append, ← List.map_append, ← List.map_append,
      map_trianglePerm_chart hT]
    exact cutAll_triangle_of_second D.edge_edge D.edge_ne (chart_injective hT)
      (fun u hu => edge_chart hT hu) _ _ _ _ _ _ hd'

/-- The last three places of `n` places are in increasing order. -/
theorem lt_of_last_three {n a b c : ℕ} (ha : a + 3 = n) (hb : b + 2 = n) (hc : c + 1 = n) :
    a < b ∧ b < c := by
  omega

/-- A place among all but the last three of `n` places lies before the third place from the
end. -/
theorem lt_of_lt_sub_three {n a u : ℕ} (ha : a + 3 = n) (hu : u < n - 1 - 1 - 1) : u < a := by
  omega

/-- The bijection of the darts of a flip carries the arcs of a smoothing to the arcs of the
smoothing. -/
theorem IsFlipVia.smoothArcs {Φ : D.Dart ≃ D'.Dart} (hF : IsFlipVia D D' x y z e Φ)
    (s' : D'.State) (w : D.Dart) :
    D'.smoothArcs s' (Φ w) = (D.smoothArcs (s' ∘ e) w).map (Prod.map Φ Φ) := by
  show [(Φ w, D'.smooth s' (Φ w)), (D'.opp (Φ w), D'.smooth s' (D'.opp (Φ w)))] =
    [(Φ w, Φ (D.smooth (s' ∘ e) w)), (Φ (D.opp w), Φ (D.smooth (s' ∘ e) (D.opp w)))]
  rw [hF.opp, hF.smooth, hF.smooth]

/-- The second diagram is the first with its arcs carried along by the exchange of passages,
relabelled. -/
theorem IsLeePosition.isIsoVia_conjEdge (hL : IsLeePosition D D' a b c x y z e r)
    {ρ : Equiv.Perm D.Dart} (hρ : ρ = D.trianglePerm x y z) : (D.conjEdge ρ).IsIsoVia D' e r := by
  have hT := hL.isTriangle
  have hp : D.ConjPlanar ρ := by
    rw [hρ]
    exact PD.conjPlanar_trianglePerm hT.ne_ab hT.ne_bc hT.ne_ac hT.edge_a hT.edge_b hT.edge_c
  refine ⟨hL.loops.symm, fun k i => ?_, fun k i => hL.isOver (k, i)⟩
  have h := hL.edge (k, i)
  rw [← trianglePerm_symm_apply hL.isTriangle (k, i), ← hρ] at h
  rw [D.conjEdge_edge hp]
  exact h

/-- In Lee's position, the state that smooths `a` by `1` and all other crossings by `0` has as
many circles in the second diagram as in the first. -/
theorem IsLeePosition.numCircles_eq (hL : IsLeePosition D D' a b c x y z e r) :
    D'.numCircles (fun k => decide (e.symm k = a)) = D.numCircles fun k => decide (k = a) := by
  have hT := hL.isTriangle
  have hab := hL.ne_ab
  have hac := hL.ne_ac
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Equiv.Perm D.Dart, ρ = D.trianglePerm x y z := ⟨_, rfl⟩
  obtain ⟨st, hst⟩ : ∃ st : D.State, st = fun k => decide (k = a) := ⟨_, rfl⟩
  have hp : D.ConjPlanar ρ := by
    rw [hρ]
    exact PD.conjPlanar_trianglePerm hT.ne_ab hT.ne_bc hT.ne_ac hT.edge_a hT.edge_b hT.edge_c
  have h4 := (hL.isIsoVia_conjEdge hρ).numCircles_eq fun k => decide (e.symm k = a)
  have h5 : (fun k => decide (e.symm (e k) = a)) = st := by
    rw [hst]
    exact funext fun k => by rw [e.symm_apply_apply]
  have h6 : (D.conjEdge ρ).numCircles st = D.numCircles st := by
    rcases hL.fst_yz with ⟨hy, hz⟩ | ⟨hy, hz⟩
    · have hrot : ρ = D.trianglePerm z x y := hρ.trans
        (D.trianglePerm_rotate (a := z) (b := x) (c := y) hT.ne_ac.symm hT.ne_ab hT.ne_bc.symm)
      exact numCircles_conj_trianglePerm (a := z) (b := x) (c := y) hT.ne_ac.symm hT.ne_ab
        hT.ne_bc.symm hT.edge_c hT.edge_a hT.edge_b (D.conjEdge ρ).edge
        (D.conjEdge ρ).edge_edge (D.conjEdge ρ).edge_ne (D.conjEdge ρ).planar
        (fun d => (D.conjEdge_edge hp d).trans (by rw [hrot])) st
        (by rw [hst, hz, hL.over_z]; exact decide_eq_false hac.symm)
        (by rw [hst, hL.fst_x, hL.over_x]; exact decide_eq_false hab.symm)
        (by rw [hst, hy, hL.over_y]; exact decide_eq_true rfl)
    · have hrot : ρ = D.trianglePerm y z x := hρ.trans
        (D.trianglePerm_rotate hT.ne_ab hT.ne_bc hT.ne_ac).symm
      exact numCircles_conj_trianglePerm (a := y) (b := z) (c := x) hT.ne_bc hT.ne_ac.symm
        hT.ne_ab.symm hT.edge_b hT.edge_c hT.edge_a (D.conjEdge ρ).edge
        (D.conjEdge ρ).edge_edge (D.conjEdge ρ).edge_ne (D.conjEdge ρ).planar
        (fun d => (D.conjEdge_edge hp d).trans (by rw [hrot])) st
        (by rw [hst, hy, hL.over_y]; exact decide_eq_false hac.symm)
        (by rw [hst, hz, hL.over_z]; exact decide_eq_true rfl)
        (by rw [hst, hL.fst_x, hL.over_x]; exact decide_eq_false hab.symm)
  rw [← hst]
  exact h4.symm.trans ((congrArg (fun s : D.State => (D.conjEdge ρ).numCircles s) h5).trans h6)

/-- **The smoothings `100` of `D` and `010` of `D'` are the same code.**  In Lee's position, if
the darts of the crossings other than `a`, `b`, `c` keep their labels, smoothing the last three
crossings `c`, `b`, `a` of `D` by `0`, `0`, `1` and smoothing the last three crossings of `D'`,
the images of `c`, `a`, `b`, by `0`, `1`, `0` give the same code. -/
theorem IsLeePosition.resolve_last_three_eq (hL : IsLeePosition D D' a b c x y z e r)
    (hr : ∀ k, k ≠ a → k ≠ b → k ≠ c → r k = 0)
    (b₁ : Fin (D.resolve c false).numCrossings) (hb₁ : (b₁ : ℕ) = b)
    (a₂ : Fin ((D.resolve c false).resolve b₁ false).numCrossings) (ha₂ : (a₂ : ℕ) = a)
    (b₁' : Fin (D'.resolve (e c) false).numCrossings) (hb₁' : (b₁' : ℕ) = e a)
    (a₂' : Fin ((D'.resolve (e c) false).resolve b₁' true).numCrossings)
    (ha₂' : (a₂' : ℕ) = e b) :
    ((D.resolve c false).resolve b₁ false).resolve a₂ true =
      ((D'.resolve (e c) false).resolve b₁' true).resolve a₂' false := by
  have hT := hL.isTriangle
  have hF := hL.isFlipVia
  have pa := hL.pos_a
  have pb := hL.pos_b
  have pc := hL.pos_c
  have pa' := hL.pos_e_b
  have pb' := hL.pos_e_a
  have pc' := hL.pos_e_c
  have hnn := hL.numCrossings_eq
  have hab := hL.ne_ab
  have hac := hL.ne_ac
  have hbc := hL.ne_bc
  -- the places of the smoothed crossings
  obtain ⟨lab, lbc⟩ := lt_of_last_three pa pb pc
  obtain ⟨lab', lbc'⟩ := lt_of_last_three pa' pb' pc'
  have l1 : (b₁ : ℕ) < c := lt_of_eq_of_lt hb₁ lbc
  have l2 : (a₂ : ℕ) < b₁ := lt_of_eq_of_lt ha₂ (lt_of_lt_of_eq lab hb₁.symm)
  have l1' : (b₁' : ℕ) < e c := lt_of_eq_of_lt hb₁' lbc'
  have l2' : (a₂' : ℕ) < b₁' := lt_of_eq_of_lt ha₂' (lt_of_lt_of_eq lab' hb₁'.symm)
  have hsb : skip c b₁ = b := Fin.ext ((skip_val_of_lt c b₁ l1).trans hb₁)
  have hsa1 : (skip b₁ a₂).1 = a₂.1 := skip_val_of_lt b₁ a₂ l2
  have hsa : skip c (skip b₁ a₂) = a :=
    Fin.ext ((skip_val_of_lt c (skip b₁ a₂) (lt_of_eq_of_lt hsa1 (l2.trans l1))).trans
      (hsa1.trans ha₂))
  have hsb' : skip (e c) b₁' = e a := Fin.ext ((skip_val_of_lt (e c) b₁' l1').trans hb₁')
  have hsa1' : (skip b₁' a₂').1 = a₂'.1 := skip_val_of_lt b₁' a₂' l2'
  have hsa' : skip (e c) (skip b₁' a₂') = e b :=
    Fin.ext ((skip_val_of_lt (e c) (skip b₁' a₂') (lt_of_eq_of_lt hsa1' (l2'.trans l1'))).trans
      (hsa1'.trans ha₂'))
  -- the darts of the smoothed diagrams, as darts of the diagrams
  set G := D.resolveDart₃ c false b₁ false a₂ true with hG
  set G' := D'.resolveDart₃ (e c) false b₁' true a₂' false with hG'
  have hlt : ∀ u : (((D.resolve c false).resolve b₁ false).resolve a₂ true).Dart,
      (u.1 : ℕ) < a := fun u => lt_of_lt_sub_three pa u.1.isLt
  have hlt' : ∀ u : (((D'.resolve (e c) false).resolve b₁' true).resolve a₂' false).Dart,
      (u.1 : ℕ) < e b := fun u => lt_of_lt_sub_three pa' u.1.isLt
  have hGval : ∀ u, ((G u).1 : ℕ) = u.1 := fun u =>
    D.resolveDart₃_fst_val c false b₁ false a₂ true l1 l2 u (lt_of_lt_of_eq (hlt u) ha₂.symm)
  have hGval' : ∀ u, ((G' u).1 : ℕ) = u.1 := fun u =>
    D'.resolveDart₃_fst_val (e c) false b₁' true a₂' false l1' l2' u
      (lt_of_lt_of_eq (hlt' u) ha₂'.symm)
  have hxyz : ∀ k : D.Crossing, k = x.1 ∨ k = y.1 ∨ k = z.1 → k = a ∨ k = b ∨ k = c := by
    intro k hk
    rcases hL.fst_yz with ⟨hy, hz⟩ | ⟨hy, hz⟩
    · rw [hL.fst_x, hy, hz] at hk
      tauto
    · rw [hL.fst_x, hy, hz] at hk
      tauto
  have hGabc : ∀ u, (G u).1 ≠ a ∧ (G u).1 ≠ b ∧ (G u).1 ≠ c := fun u => by
    have hv : ((G u).1 : ℕ) < a := lt_of_eq_of_lt (hGval u) (hlt u)
    exact ⟨fun h => ne_of_lt hv (congrArg Fin.val h),
      fun h => ne_of_lt (hv.trans lab) (congrArg Fin.val h),
      fun h => ne_of_lt ((hv.trans lab).trans lbc) (congrArg Fin.val h)⟩
  have hGtri : ∀ u, ¬ IsTri x y z (G u) := fun u h => by
    rcases hxyz _ ((isTri_iff_fst (G u)).1 h) with h | h | h
    exacts [(hGabc u).1 h, (hGabc u).2.1 h, (hGabc u).2.2 h]
  have hn : (((D.resolve c false).resolve b₁ false).resolve a₂ true).numCrossings =
      (((D'.resolve (e c) false).resolve b₁' true).resolve a₂' false).numCrossings := by
    show D.numCrossings - 1 - 1 - 1 = D'.numCrossings - 1 - 1 - 1
    rw [hnn]
  have hGG' : ∀ u, G' (Fin.cast hn u.1, u.2) = dartEquiv e r (G u) := fun u => by
    obtain ⟨n1, n2, n3⟩ := hGabc u
    refine Prod.ext (Fin.ext ?_) ?_
    · show ((G' (Fin.cast hn u.1, u.2)).1 : ℕ) = (e (G u).1 : ℕ)
      rw [hGval', hL.order, if_neg n1, if_neg n2, hGval u]
      rfl
    · show u.2 = u.2 + r (G u).1
      rw [hr _ n1 n2 n3, add_zero]
  -- the arcs of the smoothed diagrams, as cuts
  set st : D.State := fun k => decide (k = a) with hst
  have hED : ∀ u, G ((((D.resolve c false).resolve b₁ false).resolve a₂ true).edge u) =
      cutAll D.edge (D.smoothArcs st (c, 0) ++ (D.smoothArcs st (b, 0) ++
        D.smoothArcs st (a, 0))) (G u) := fun u => by
    have h := D.resolveDart_resolveDart_resolveDart_edge c false b₁ false a₂ true u
    rw [hsb, hsa,
      smoothArcs_congr (s := fun _ => false) (s' := st) (u := ((c, 0) : D.Dart))
        (decide_eq_false hac.symm).symm,
      smoothArcs_congr (s := fun _ => false) (s' := st) (u := ((b, 0) : D.Dart))
        (decide_eq_false hab.symm).symm,
      smoothArcs_congr (s := fun _ => true) (s' := st) (u := ((a, 0) : D.Dart))
        (decide_eq_true rfl).symm] at h
    exact h
  have hED' : ∀ u, G' ((((D'.resolve (e c) false).resolve b₁' true).resolve a₂' false).edge u) =
      cutAll D'.edge ((D.smoothArcs st (c, -r c) ++ (D.smoothArcs st (a, -r a) ++
        D.smoothArcs st (b, -r b))).map (Prod.map (dartEquiv e r) (dartEquiv e r)))
        (G' u) := fun u => by
    have h := D'.resolveDart_resolveDart_resolveDart_edge (e c) false b₁' true a₂' false u
    rw [hsb', hsa'] at h
    have hΦ : ∀ k : D.Crossing, ((e k, 0) : D'.Dart) = dartEquiv e r (k, -r k) := fun k =>
      Prod.ext rfl (neg_add_cancel (r k)).symm
    have hA : ∀ (t : Bool) (k : D.Crossing), st k = t → D'.smoothArcs (fun _ => t) (e k, 0) =
        (D.smoothArcs st (k, -r k)).map (Prod.map (dartEquiv e r) (dartEquiv e r)) :=
      fun t k hk => by
        rw [hΦ k, hF.smoothArcs (fun _ => t) (k, -r k)]
        exact congrArg _ (smoothArcs_congr hk.symm)
    rw [hA false c (decide_eq_false hac.symm), hA true a (decide_eq_true rfl),
      hA false b (decide_eq_false hab.symm), ← List.map_append, ← List.map_append] at h
    exact h
  -- the arcs of the second diagram, in terms of the arcs of the first
  set τ := D.trianglePerm x y z with hτ
  have hflip : flipEdge D x y z = fun d => τ (D.edge (τ.symm d)) := funext fun d => by
    show τ (D.edge (τ d)) = τ (D.edge (τ.symm d))
    rw [trianglePerm_symm_apply hT]
  have hpull : ∀ (l : List (D.Dart × D.Dart)) (v : D.Dart), ¬ IsTri x y z v →
      cutAll D'.edge (l.map (Prod.map (dartEquiv e r) (dartEquiv e r))) (dartEquiv e r v) =
        dartEquiv e r (τ (cutAll D.edge (l.map (Prod.map τ τ)) v)) := fun l v hv => by
    have hl : (l.map (Prod.map τ τ)).map (Prod.map τ τ) = l := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id l]
      exact List.map_congr_left fun p _ =>
        Prod.ext (trianglePerm_trianglePerm hT p.1) (trianglePerm_trianglePerm hT p.2)
    rw [(cutAll_map (dartEquiv e r).injective l (flipEdge D x y z) D'.edge D'.edge_edge
      hF.edge).1 v, hflip]
    conv_lhs => rw [← hl]
    rw [cutAll_conj_perm τ (l.map (Prod.map τ τ)) D.edge]
    show dartEquiv e r (τ (cutAll D.edge (l.map (Prod.map τ τ)) (τ.symm v))) = _
    rw [trianglePerm_symm_apply hT, trianglePerm_of_not_isTri hv]
  have hedge : ∀ u, (((D'.resolve (e c) false).resolve b₁' true).resolve a₂' false).edge
      (Fin.cast hn u.1, u.2) =
        (Fin.cast hn ((((D.resolve c false).resolve b₁ false).resolve a₂ true).edge u).1,
          ((((D.resolve c false).resolve b₁ false).resolve a₂ true).edge u).2) := fun u => by
    apply D'.resolveDart₃_injective (e c) false b₁' true a₂' false
    show G' _ = G' _
    rw [hED', hGG' u, hpull _ _ (hGtri u),
      ← hL.cutAll_smoothArcs_eq 0 0 0 (-r b) (-r a) (-r c) (hGtri u), ← hED u,
      trianglePerm_of_not_isTri (hGtri _)]
    exact (hGG' _).symm
  have hover : ∀ u, (((D'.resolve (e c) false).resolve b₁' true).resolve a₂' false).isOver
      (Fin.cast hn u.1, u.2) =
        (((D.resolve c false).resolve b₁ false).resolve a₂ true).isOver u := fun u => by
    show D'.isOver (G' (Fin.cast hn u.1, u.2)) = D.isOver (G u)
    rw [hGG', hL.isOver]
  -- the circles of one state
  set st' : D'.State := fun k => st (e.symm k) with hst'
  have hc : (((D.resolve c false).resolve b₁ false).resolve a₂ true).numCircles
      (fun k => st (skip c (skip b₁ (skip a₂ k)))) = D.numCircles st :=
    D.numCircles_resolve₃ c false b₁ false a₂ true st (decide_eq_false hac.symm)
      (by rw [hsb]; exact decide_eq_false hab.symm) (by rw [hsa]; exact decide_eq_true rfl)
  have hc' : (((D'.resolve (e c) false).resolve b₁' true).resolve a₂' false).numCircles
      (fun k => st' (skip (e c) (skip b₁' (skip a₂' k)))) = D'.numCircles st' :=
    D'.numCircles_resolve₃ (e c) false b₁' true a₂' false st'
      (by
        show decide (e.symm (e c) = a) = false
        rw [e.symm_apply_apply]
        exact decide_eq_false hac.symm)
      (by
        rw [hsb']
        show decide (e.symm (e a) = a) = true
        rw [e.symm_apply_apply]
        exact decide_eq_true rfl)
      (by
        rw [hsa']
        show decide (e.symm (e b) = a) = false
        rw [e.symm_apply_apply]
        exact decide_eq_false hab.symm)
  have hDD' : D'.numCircles st' = D.numCircles st := hL.numCircles_eq
  have hfun : (fun k => st' (skip (e c) (skip b₁' (skip a₂' (Fin.cast hn k))))) =
      fun k => st (skip c (skip b₁ (skip a₂ k))) := funext fun k => by
    have h : skip (e c) (skip b₁' (skip a₂' (Fin.cast hn k))) =
        e (skip c (skip b₁ (skip a₂ k))) := congrArg Prod.fst (hGG' (k, 0))
    show st (e.symm (skip (e c) (skip b₁' (skip a₂' (Fin.cast hn k))))) = _
    rw [h, e.symm_apply_apply]
  refine PD.eq_of_cast hn hedge hover (fun k => st' (skip (e c) (skip b₁' (skip a₂' k)))) ?_
  exact (congrArg (((D.resolve c false).resolve b₁ false).resolve a₂ true).numCircles
    hfun).trans (hc.trans (hDD'.symm.trans hc'.symm))

end KhovanovR3
