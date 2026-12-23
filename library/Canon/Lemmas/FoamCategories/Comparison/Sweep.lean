/-
Sweeps of marked webs.
-/
import Canon.Lemmas.FoamCategories.Comparison.SegmentMap

/-!
# Sweeps of marked webs

A sweep passes the vertices of a marked web one by one, upwards from its sources, and keeps the
row of the segments of positive colour that it crosses.  At a vertex with one such segment on each
side the row keeps its labels, otherwise its labels change by a merge or a split.  The word of
these merges and splits has the web of the sweep up to marks: here the two maps of segments are
built along the sweep.

* `FoamCat.MarkedWeb.Sweep`: sweeps, their vertices and their words.
* `FoamCat.MarkedWeb.Sweep.trans`: sweeps compose.
* `FoamCat.MarkedWeb.SweepMaps`: the maps along a sweep and their properties.
* `FoamCat.MarkedWeb.Sweep.exists_sweepMaps`: **every sweep has them**.
-/

noncomputable section

namespace FoamCat

open PresentedBicategory

variable {n : ℕ} {w : List WebStep} {l : List ℕ}

/-- The places of a region of a word by coordinates: the number of the region from the target and
the place. -/
def placeRow (n : ℕ) (w : List WebStep) (l : List ℕ) (r : ℕ) : List (ℕ × ℕ) :=
  (List.range' 0 (regionLabels n w l r).length).map (Prod.mk r)

/-- The vertices of a word on coordinates, as the places that leave and that enter each. -/
def placeGroups (n : ℕ) : List WebStep → List ℕ → List (List (ℕ × ℕ) × List (ℕ × ℕ))
  | [], _ => []
  | s :: w, l =>
    (stepOuts s (placeRow n (s :: w) l 0)).zip (stepIns s (placeRow n (s :: w) l 1)) ++
      (placeGroups n w l).map
        (Prod.map (List.map (Prod.map (· + 1) id)) (List.map (Prod.map (· + 1) id)))

/-- Places joined by vertices with one place on each side. -/
def PlaceJoined (n : ℕ) (w : List WebStep) (l : List ℕ) : ℕ × ℕ → ℕ × ℕ → Prop :=
  Relation.EqvGen fun x y => ([x], [y]) ∈ placeGroups n w l

/-- Two lists of places agree up to their order and such vertices. -/
def PlaceJoinedLists (n : ℕ) (w : List WebStep) (l : List ℕ) (a b : List (ℕ × ℕ)) : Prop :=
  ∃ m, a.Perm m ∧ List.Forall₂ (PlaceJoined n w l) m b

/-- The places of a region below the first vertex. -/
theorem placeRow_succ (s : WebStep) (r : ℕ) :
    placeRow n (s :: w) l (r + 1) = (placeRow n w l r).map (Prod.map (· + 1) id) := by
  rw [placeRow, placeRow, List.map_map]
  rfl

/-- The vertices of every layer are among those on coordinates. -/
theorem layer_mem_placeGroups : ∀ (w : List WebStep) (i : ℕ) (hi : i < w.length),
    ∀ g ∈ (stepOuts w[i] (placeRow n w l i)).zip (stepIns w[i] (placeRow n w l (i + 1))),
      g ∈ placeGroups n w l
  | [], i, hi, _, _ => absurd hi (Nat.not_lt_zero i)
  | s :: w, 0, _, g, hg => List.mem_append_left _ hg
  | s :: w, i + 1, hi, g, hg => by
    refine List.mem_append_right _ ?_
    simp only [List.getElem_cons_succ, placeRow_succ, ← map_stepOuts, ← map_stepIns,
      List.zip_map] at hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
    exact List.mem_map.2 ⟨g', layer_mem_placeGroups w i (Nat.lt_of_succ_lt_succ hi) g' hg', rfl⟩

/-- Joined places stay joined below a further vertex. -/
theorem PlaceJoined.shift {x y : ℕ × ℕ} (h : PlaceJoined n w l x y) (s : WebStep) :
    PlaceJoined n (s :: w) l (Prod.map (· + 1) id x) (Prod.map (· + 1) id y) := by
  induction h with
  | rel x y h =>
    exact .rel _ _ (List.mem_append_right _ (List.mem_map.2 ⟨_, h, rfl⟩))
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- Joined lists stay joined below a further vertex. -/
theorem PlaceJoinedLists.shift {a b : List (ℕ × ℕ)} (h : PlaceJoinedLists n w l a b)
    (s : WebStep) :
    PlaceJoinedLists n (s :: w) l (a.map (Prod.map (· + 1) id)) (b.map (Prod.map (· + 1) id)) := by
  obtain ⟨m, hp, hm⟩ := h
  exact ⟨m.map _, hp.map _, List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
    (hm.imp fun _ _ h => h.shift s))⟩

/-- A segment of a list in a range of places. -/
theorem map_getD_range' {α : Type*} (A O S : List α) (z : α) :
    (List.range' A.length O.length).map (fun a => (A ++ O ++ S).getD a z) = O :=
  List.ext_getElem (by simp) fun i h₁ h₂ => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_append, h₂]

namespace MarkedWeb

variable {B : Type} {col : B → ℕ} (G : MarkedWeb B col)

/-- A sweep from one row of segments to another through a list of vertices, the last one first,
with its word of merges and splits. -/
inductive Sweep : List (B ⊕ G.Inner) → List (Fin G.numVertices) → List WebStep →
    List (B ⊕ G.Inner) → Prop
  /-- The empty sweep. -/
  | nil (Λ : List (B ⊕ G.Inner)) : Sweep Λ [] [] Λ
  /-- Passing a vertex with one segment of positive colour on each side. -/
  | straight {Λ₀ vs w P S v o i} (h : Sweep Λ₀ vs w (P ++ i :: S))
      (ho : G.live (G.outs v) = [o]) (hi : G.live (G.ins v) = [i]) :
      Sweep Λ₀ (v :: vs) w (P ++ o :: S)
  /-- Passing a split. -/
  | split {Λ₀ vs w P S v a b c} (h : Sweep Λ₀ vs w (P ++ c :: S))
      (ho : (G.live (G.outs v)).Perm [a, b]) (hi : G.live (G.ins v) = [c]) :
      Sweep Λ₀ (v :: vs) (.split P.length (G.colour a) :: w) (P ++ a :: b :: S)
  /-- Passing a merge. -/
  | merge {Λ₀ vs w P S v a b c} (h : Sweep Λ₀ vs w (P ++ a :: b :: S))
      (ho : G.live (G.outs v) = [c]) (hi : (G.live (G.ins v)).Perm [a, b]) :
      Sweep Λ₀ (v :: vs) (.merge P.length :: w) (P ++ c :: S)

variable {G}

/-- Sweeps compose. -/
theorem Sweep.trans {Λ₀ Λ₁ Λ₂ : List (B ⊕ G.Inner)} {vs vs' : List (Fin G.numVertices)}
    {w w' : List WebStep} (h : G.Sweep Λ₀ vs w Λ₁) (h' : G.Sweep Λ₁ vs' w' Λ₂) :
    G.Sweep Λ₀ (vs' ++ vs) (w' ++ w) Λ₂ := by
  induction h' with
  | nil => exact h
  | straight _ ho hi ih => exact ih.straight ho hi
  | split _ ho hi ih => exact ih.split ho hi
  | merge _ ho hi ih => exact ih.merge ho hi

/-- Segments joined by marks have one colour. -/
theorem colour_eq_of_eqvGen {s t : B ⊕ G.Inner} (h : Relation.EqvGen G.Straight s t) :
    G.colour s = G.colour t := by
  induction h with
  | rel s t h => exact h.colour_eq
  | refl s => rfl
  | symm s t _ ih => exact ih.symm
  | trans s t u _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A segment leaves at most one vertex. -/
theorem eq_of_mem_outs {v v' : Fin G.numVertices} {s : B ⊕ G.Inner} (h : s ∈ G.outs v)
    (h' : s ∈ G.outs v') : v = v' := by
  have hd := List.pairwise_ofFn.1 (List.nodup_flatten.1 G.outs_nodup).2
  rcases lt_trichotomy v v' with hv | hv | hv
  · exact absurd h' (hd hv h)
  · exact hv
  · exact absurd h (hd hv h')

/-- The segments that leave a vertex are different. -/
theorem nodup_live_outs (v : Fin G.numVertices) : (G.live (G.outs v)).Nodup :=
  ((List.nodup_flatten.1 G.outs_nodup).1 _ (List.mem_ofFn.2 ⟨v, rfl⟩)).filter _

/-- A member of the live segments is a member. -/
theorem mem_of_mem_live {L : List (B ⊕ G.Inner)} {s : B ⊕ G.Inner} (h : s ∈ G.live L) : s ∈ L :=
  (List.mem_filter.1 h).1

/-- The segment at the coordinates of a place among given levels. -/
def levelSegment (z : B ⊕ G.Inner) (levels : List (List (B ⊕ G.Inner))) (x : ℕ × ℕ) :
    B ⊕ G.Inner :=
  (levels.getD x.1 []).getD x.2 z

/-- The segments met by a sweep. -/
def Reached (Λ₀ : List (B ⊕ G.Inner)) (vs : List (Fin G.numVertices)) (s : B ⊕ G.Inner) : Prop :=
  s ∈ Λ₀ ∨ ∃ v ∈ vs, s ∈ G.live (G.outs v)

/-- The levels of a sweep give the segments of the regions of its word and `R` gives the places
of the segments it met: both maps keep labels and vertices and are inverse up to marks. -/
structure SweepMaps (n : ℕ) (l : List ℕ) (z : B ⊕ G.Inner) (Λ₀ : List (B ⊕ G.Inner))
    (vs : List (Fin G.numVertices)) (w : List WebStep) (Λ : List (B ⊕ G.Inner))
    (levels : List (List (B ⊕ G.Inner))) (R : B ⊕ G.Inner → ℕ × ℕ) : Prop where
  /-- The labels of the regions. -/
  labels : ∀ r ≤ w.length, regionLabels n w l r = (levels.getD r []).map G.colour
  /-- The levels have positive colours and were met. -/
  mem_level : ∀ r, ∀ s ∈ levels.getD r [], G.colour s ≠ 0 ∧ Reached Λ₀ vs s
  /-- The row after the sweep was met. -/
  mem_top : ∀ s ∈ Λ, G.colour s ≠ 0 ∧ Reached Λ₀ vs s
  /-- What enters the vertices was met. -/
  mem_ins : ∀ v ∈ vs, ∀ s ∈ G.live (G.ins v), Reached Λ₀ vs s
  /-- The first region has as many places as the row after the sweep. -/
  length_top : (levels.getD 0 []).length = Λ.length
  /-- The first region is the row after the sweep up to marks. -/
  top : ∀ a < Λ.length,
    Relation.EqvGen G.Straight (levelSegment z levels (0, a)) (Λ.getD a z)
  /-- The last region is the row before the sweep. -/
  bottom : levels.getD w.length [] = Λ₀
  /-- A vertex of the word goes to a vertex or to nothing, up to marks. -/
  groups : ∀ g ∈ placeGroups n w l,
    G.JoinedLists (g.1.map (levelSegment z levels)) (g.2.map (levelSegment z levels)) ∨
      ∃ v, G.JoinedLists (g.1.map (levelSegment z levels)) (G.live (G.outs v)) ∧
        G.JoinedLists (g.2.map (levelSegment z levels)) (G.live (G.ins v))
  /-- A segment met has a place of its colour. -/
  place : ∀ s, Reached Λ₀ vs s →
    (R s).1 ≤ w.length ∧ (regionLabels n w l (R s).1)[(R s).2]? = some (G.colour s)
  /-- The place of the segment of a place is joined to it. -/
  left_joined : ∀ r ≤ w.length, ∀ a < (levels.getD r []).length,
    PlaceJoined n w l (R (levelSegment z levels (r, a))) (r, a)
  /-- The places of the row after the sweep. -/
  left_joined_top : ∀ a < Λ.length, PlaceJoined n w l (R (Λ.getD a z)) (0, a)
  /-- The segment of the place of a segment is joined to it. -/
  right_joined : ∀ s, Reached Λ₀ vs s →
    Relation.EqvGen G.Straight (levelSegment z levels (R s)) s
  /-- A vertex of the sweep goes to a vertex of the word or to nothing, up to marks. -/
  vertices : ∀ v ∈ vs,
    PlaceJoinedLists n w l ((G.live (G.outs v)).map R) ((G.live (G.ins v)).map R) ∨
      ∃ g ∈ placeGroups n w l, PlaceJoinedLists n w l ((G.live (G.outs v)).map R) g.1 ∧
        PlaceJoinedLists n w l ((G.live (G.ins v)).map R) g.2

/-- The empty sweep has maps. -/
theorem sweepMaps_nil {z : B ⊕ G.Inner} {Λ₀ : List (B ⊕ G.Inner)}
    [DecidableEq (B ⊕ G.Inner)] (hnd : Λ₀.Nodup) (hl : l = Λ₀.map G.colour)
    (hlive : ∀ s ∈ Λ₀, G.colour s ≠ 0) :
    SweepMaps n l z Λ₀ [] [] Λ₀ [Λ₀] fun s => (0, Λ₀.idxOf s) := by
  have hR : ∀ s, Reached Λ₀ [] s → s ∈ Λ₀ := fun s hs => hs.elim id fun ⟨_, h, _⟩ => by simp at h
  have hget : ∀ s ∈ Λ₀, Λ₀.getD (Λ₀.idxOf s) z = s := fun s hs => by
    rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.2 hs), List.getElem_idxOf]
  have hidx : ∀ a < Λ₀.length, Λ₀.idxOf (Λ₀.getD a z) = a := fun a ha => by
    rw [List.getD_eq_getElem _ _ ha]
    exact hnd.idxOf_getElem a ha
  refine ⟨fun r hr => ?_, fun r s hs => ?_, fun s hs => ⟨hlive s hs, Or.inl hs⟩,
    fun v hv => by simp at hv, rfl, fun a _ => .refl _, rfl,
    fun g hg => by simp [placeGroups] at hg,
    fun s hs => ⟨Nat.le_refl 0, ?_⟩, fun r hr a ha => ?_, fun a ha => ?_, fun s hs => ?_,
    fun v hv => by simp at hv⟩
  · obtain rfl : r = 0 := Nat.le_zero.1 hr
    simpa [regionLabels] using hl
  · rcases r with _ | r
    · exact ⟨hlive s hs, Or.inl hs⟩
    · simp at hs
  · simp [regionLabels, hl, List.idxOf_lt_length_iff.2 (hR s hs),
      List.getElem_idxOf]
  · obtain rfl : r = 0 := Nat.le_zero.1 hr
    have : (levelSegment z [Λ₀] (0, a)) = Λ₀.getD a z := rfl
    simp only [this, hidx a ha]
    exact .refl _
  · simp only [hidx a ha]
    exact .refl _
  · simp only [levelSegment, List.getD_cons_zero, hget s (hR s hs)]
    exact .refl _

namespace SweepMaps

variable {z : B ⊕ G.Inner} {Λ₀ : List (B ⊕ G.Inner)} {vs : List (Fin G.numVertices)}
  {levels : List (List (B ⊕ G.Inner))} {R : B ⊕ G.Inner → ℕ × ℕ} {v : Fin G.numVertices}
  {P S : List (B ⊕ G.Inner)}

/-- A segment leaving a new vertex was not met. -/
theorem not_reached (hv : v ∉ vs) (hsrc : ∀ s ∈ Λ₀, ∀ u, s ∉ G.outs u) {s : B ⊕ G.Inner}
    (hs : s ∈ G.live (G.outs v)) : ¬ Reached Λ₀ vs s := by
  rintro (h | ⟨u, hu, h⟩)
  · exact hsrc s h v (mem_of_mem_live hs)
  · exact hv (eq_of_mem_outs (mem_of_mem_live hs) (mem_of_mem_live h) ▸ hu)

/-- **Maps extend over a straight vertex.** -/
theorem straight [DecidableEq (B ⊕ G.Inner)] {o i : B ⊕ G.Inner}
    (h : SweepMaps n l z Λ₀ vs w (P ++ i :: S) levels R)
    (ho : G.live (G.outs v) = [o]) (hi : G.live (G.ins v) = [i]) (hv : v ∉ vs)
    (hsrc : ∀ s ∈ Λ₀, ∀ u, s ∉ G.outs u) :
    SweepMaps n l z Λ₀ (v :: vs) w (P ++ o :: S) levels
      (fun s => if s = o then (0, P.length) else R s) := by
  have hmem : o ∈ G.live (G.outs v) := by simp [ho]
  have hne : ∀ s, Reached Λ₀ vs s → s ≠ o := fun s hs e => not_reached hv hsrc hmem (e ▸ hs)
  have hre : ∀ s, Reached Λ₀ vs s → (if s = o then (0, P.length) else R s) = R s :=
    fun s hs => if_neg (hne s hs)
  have hmono : ∀ s, Reached Λ₀ vs s → Reached Λ₀ (v :: vs) s := fun s hs =>
    hs.imp id fun ⟨u, hu, h⟩ => ⟨u, List.mem_cons_of_mem _ hu, h⟩
  have hcase : ∀ s, Reached Λ₀ (v :: vs) s → Reached Λ₀ vs s ∨ s = o := by
    rintro s (h | ⟨u, hu, h⟩)
    · exact Or.inl (Or.inl h)
    · rcases List.mem_cons.1 hu with rfl | hu
      · exact Or.inr (by simpa [ho] using h)
      · exact Or.inl (Or.inr ⟨u, hu, h⟩)
  have hst : Relation.EqvGen G.Straight i o := .symm _ _ (.rel _ _ ⟨v, ho, hi⟩)
  have hp : P.length < (P ++ i :: S).length := by simp
  have hiP : (P ++ i :: S).getD P.length z = i := by simp [List.getD_eq_getElem?_getD]
  have hoP : (P ++ o :: S).getD P.length z = o := by simp [List.getD_eq_getElem?_getD]
  have hother : ∀ a, a ≠ P.length → (P ++ o :: S).getD a z = (P ++ i :: S).getD a z :=
    fun a ha => by
      rcases Nat.lt_or_gt_of_ne ha with hlt | hgt
      · simp [List.getD_eq_getElem?_getD, List.getElem?_append, hlt]
      · obtain ⟨c, rfl⟩ : ∃ c, a = P.length + (c + 1) := ⟨a - P.length - 1, by omega⟩
        simp [List.getD_eq_getElem?_getD, List.getElem?_append]
  have hlevel : ∀ r, ∀ a < (levels.getD r []).length,
      Reached Λ₀ vs (levelSegment z levels (r, a)) := fun r a ha => by
    refine (h.mem_level r _ ?_).2
    simp only [levelSegment, List.getD_eq_getElem _ _ ha]
    exact List.getElem_mem ha
  have hlen : (P ++ o :: S).length = (P ++ i :: S).length := by simp
  refine ⟨h.labels, fun r s hs => ⟨(h.mem_level r s hs).1, hmono _ (h.mem_level r s hs).2⟩,
    fun s hs => ?_, fun u hu s hs => ?_, h.length_top.trans hlen.symm, fun a ha => ?_, h.bottom,
    h.groups, fun s hs => ?_, fun r hr a ha => ?_, fun a ha => ?_, fun s hs => ?_,
    fun u hu => ?_⟩
  · by_cases e : s = o
    · subst e
      exact ⟨colour_ne_zero_of_mem_live hmem, Or.inr ⟨v, List.mem_cons_self, hmem⟩⟩
    · have hs' : s ∈ P ++ i :: S := by
        simp only [List.mem_append, List.mem_cons, e, false_or] at hs ⊢
        tauto
      exact ⟨(h.mem_top s hs').1, hmono _ (h.mem_top s hs').2⟩
  · rcases List.mem_cons.1 hu with rfl | hu
    · obtain rfl : s = i := by simpa [hi] using hs
      exact hmono _ (h.mem_top s (by simp)).2
    · exact hmono _ (h.mem_ins u hu s hs)
  · by_cases e : a = P.length
    · subst e
      rw [hoP]
      exact .trans _ _ _ (hiP ▸ h.top _ hp) hst
    · rw [hother a e]
      exact h.top a (hlen ▸ ha)
  · rcases hcase s hs with hs | rfl
    · rw [hre s hs]
      exact h.place s hs
    · rw [if_pos rfl]
      refine ⟨Nat.zero_le _, ?_⟩
      have ha : P.length < (levels.getD 0 []).length := h.length_top ▸ hp
      rw [h.labels 0 (Nat.zero_le _), List.getElem?_map, List.getElem?_eq_getElem ha,
        Option.map_some, ← List.getD_eq_getElem _ z ha]
      exact congrArg some ((colour_eq_of_eqvGen (hiP ▸ h.top _ hp)).trans (colour_eq_of_eqvGen hst))
  · rw [hre _ (hlevel r a ha)]
    exact h.left_joined r hr a ha
  · by_cases e : a = P.length
    · subst e
      rw [hoP, if_pos rfl]
      exact .refl _
    · rw [hother a e, hre _ ((h.mem_top _ (by
        rw [List.getD_eq_getElem _ _ (hlen ▸ ha)]
        exact List.getElem_mem _)).2)]
      exact h.left_joined_top a (hlen ▸ ha)
  · rcases hcase s hs with hs | rfl
    · rw [hre s hs]
      exact h.right_joined s hs
    · rw [if_pos rfl]
      exact .trans _ _ _ (hiP ▸ h.top _ hp) hst
  · rcases List.mem_cons.1 hu with rfl | hu
    · refine Or.inl ⟨_, List.Perm.refl _, ?_⟩
      simp only [ho, hi, List.map_cons, List.map_nil, if_true, hre i (h.mem_top i (by simp)).2,
        List.forall₂_cons, List.forall₂_nil_left_iff, and_true]
      exact .symm _ _ (hiP ▸ h.left_joined_top _ hp)
    · have e : ∀ L : List (B ⊕ G.Inner), (∀ s ∈ L, Reached Λ₀ vs s) →
          L.map (fun s => if s = o then (0, P.length) else R s) = L.map R := fun L hL =>
        List.map_congr_left fun s hs => hre s (hL s hs)
      rw [e _ fun s hs => Or.inr ⟨u, hu, hs⟩, e _ (h.mem_ins u hu)]
      exact h.vertices u hu

/-- **Maps extend over a merge or a split.** -/
theorem cons [DecidableEq (B ⊕ G.Inner)] {O I : List (B ⊕ G.Inner)} {t : WebStep}
    (h : SweepMaps n l z Λ₀ vs w (P ++ I ++ S) levels R)
    (ho : (G.live (G.outs v)).Perm O) (hi : (G.live (G.ins v)).Perm I) (hv : v ∉ vs)
    (hsrc : ∀ s ∈ Λ₀, ∀ u, s ∉ G.outs u)
    (houts : ∀ X Y Z : List (ℕ × ℕ), X.length = P.length → Y.length = O.length →
      stepOuts t (X ++ Y ++ Z) = singletons X ++ Y :: singletons Z)
    (hins : ∀ X Y Z : List (ℕ × ℕ), X.length = P.length → Y.length = I.length →
      stepIns t (X ++ Y ++ Z) = singletons X ++ Y :: singletons Z)
    (hact : regionLabels n (t :: w) l 0 = (P ++ O ++ S).map G.colour) :
    SweepMaps n l z Λ₀ (v :: vs) (t :: w) (P ++ O ++ S) ((P ++ O ++ S) :: levels)
      (fun s => if s ∈ O then (0, P.length + O.idxOf s) else Prod.map (· + 1) id (R s)) := by
  set levels' := (P ++ O ++ S) :: levels with hlevels'
  set R' := fun s => if s ∈ O then (0, P.length + O.idxOf s) else Prod.map (· + 1) id (R s) with hR'
  have hOnd : O.Nodup := ho.nodup_iff.1 (nodup_live_outs v)
  have hnew : ∀ s ∈ O, ¬ Reached Λ₀ vs s := fun s hs =>
    not_reached hv hsrc (ho.mem_iff.2 hs)
  have hre : ∀ s, Reached Λ₀ vs s → R' s = Prod.map (· + 1) id (R s) := fun s hs =>
    if_neg fun e => hnew s e hs
  have hmono : ∀ s, Reached Λ₀ vs s → Reached Λ₀ (v :: vs) s := fun s hs =>
    hs.imp id fun ⟨u, hu, h⟩ => ⟨u, List.mem_cons_of_mem _ hu, h⟩
  have hcase : ∀ s, Reached Λ₀ (v :: vs) s → Reached Λ₀ vs s ∨ s ∈ O := by
    rintro s (h | ⟨u, hu, h⟩)
    · exact Or.inl (Or.inl h)
    · rcases List.mem_cons.1 hu with rfl | hu
      · exact Or.inr (ho.mem_iff.1 h)
      · exact Or.inl (Or.inr ⟨u, hu, h⟩)
  have hOmem : ∀ s ∈ O, G.colour s ≠ 0 ∧ Reached Λ₀ (v :: vs) s := fun s hs =>
    ⟨colour_ne_zero_of_mem_live (ho.mem_iff.2 hs),
      Or.inr ⟨v, List.mem_cons_self, ho.mem_iff.2 hs⟩⟩
  have htop : ∀ s ∈ P ++ O ++ S, G.colour s ≠ 0 ∧ Reached Λ₀ (v :: vs) s := fun s hs => by
    simp only [List.mem_append] at hs
    rcases hs with (hs | hs) | hs
    · exact ⟨(h.mem_top s (by simp [hs])).1, hmono _ (h.mem_top s (by simp [hs])).2⟩
    · exact hOmem s hs
    · exact ⟨(h.mem_top s (by simp [hs])).1, hmono _ (h.mem_top s (by simp [hs])).2⟩
  have hsucc : ∀ r, regionLabels n (t :: w) l (r + 1) = regionLabels n w l r := fun _ => rfl
  have hseg : ∀ x, levelSegment z levels' (Prod.map (· + 1) id x) = levelSegment z levels x :=
    fun _ => rfl
  have hsplit : ∀ a b c : ℕ, List.range' 0 (a + b + c) =
      List.range' 0 a ++ List.range' a b ++ List.range' (a + b) c := fun a b c => by
    have e₁ := List.range'_append_1 (s := 0) (m := a) (n := b)
    have e₂ := List.range'_append_1 (s := 0) (m := a + b) (n := c)
    rw [Nat.zero_add] at e₁ e₂
    rw [e₁, e₂]
  have hrow0 : placeRow n (t :: w) l 0 = (List.range' 0 P.length).map (Prod.mk 0) ++
      (List.range' P.length O.length).map (Prod.mk 0) ++
        (List.range' (P.length + O.length) S.length).map (Prod.mk 0) := by
    rw [placeRow, hact, List.length_map, List.length_append, List.length_append, ← List.map_append,
      ← List.map_append, hsplit]
  have hrow1 : placeRow n (t :: w) l 1 = (List.range' 0 P.length).map (Prod.mk 1) ++
      (List.range' P.length I.length).map (Prod.mk 1) ++
        (List.range' (P.length + I.length) S.length).map (Prod.mk 1) := by
    rw [placeRow, hsucc, h.labels 0 (Nat.zero_le _), List.length_map, h.length_top,
      List.length_append, List.length_append, ← List.map_append, ← List.map_append, hsplit]
  have hnew_groups : (stepOuts t (placeRow n (t :: w) l 0)).zip
      (stepIns t (placeRow n (t :: w) l 1)) =
      (List.range' 0 P.length).map (fun a => ([(0, a)], [(1, a)])) ++
        ((List.range' P.length O.length).map (Prod.mk 0),
          (List.range' P.length I.length).map (Prod.mk 1)) ::
        (List.range' 0 S.length).map
          (fun a => ([(0, P.length + O.length + a)], [(1, P.length + I.length + a)])) := by
    rw [hrow0, hrow1, houts _ _ _ (by simp) (by simp), hins _ _ _ (by simp) (by simp),
      List.zip_append (by simp [singletons]), List.zip_cons_cons]
    simp [singletons, List.map_map, List.zip_map', Function.comp_def, List.range'_eq_map_range,
      Nat.add_assoc]
  have hgmem : ∀ g ∈ (stepOuts t (placeRow n (t :: w) l 0)).zip
      (stepIns t (placeRow n (t :: w) l 1)), g ∈ placeGroups n (t :: w) l :=
    fun g hg => List.mem_append_left _ hg
  have hP : ∀ a < P.length, PlaceJoined n (t :: w) l (1, a) (0, a) := fun a ha =>
    .symm _ _ (.rel _ _ (hgmem _ (hnew_groups ▸ List.mem_append_left _
      (List.mem_map.2 ⟨a, by simp [ha], rfl⟩))))
  have hS : ∀ a < S.length, PlaceJoined n (t :: w) l (1, P.length + I.length + a)
      (0, P.length + O.length + a) := fun a ha =>
    .symm _ _ (.rel _ _ (hgmem _ (hnew_groups ▸ List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_map.2 ⟨a, by simp [ha], rfl⟩)))))
  have hoth : ∀ (M : List (B ⊕ G.Inner)), (∀ a < P.length, (P ++ M ++ S).getD a z = P.getD a z) ∧
      ∀ a, (P ++ M ++ S).getD (P.length + M.length + a) z = S.getD a z := fun M =>
    ⟨fun a ha => by simp [List.getD_eq_getElem?_getD, List.getElem?_append, ha],
      fun a => by simp [List.getD_eq_getElem?_getD, List.getElem?_append, Nat.add_assoc]⟩
  have hold : ∀ a < (P ++ I ++ S).length, PlaceJoined n (t :: w) l
      (R' ((P ++ I ++ S).getD a z)) (1, a) := fun a ha => by
    rw [hre _ ((h.mem_top _ (by
      rw [List.getD_eq_getElem _ _ ha]
      exact List.getElem_mem _)).2)]
    exact (h.left_joined_top a ha).shift t
  have hnewO : ∀ j < O.length, R' ((P ++ O ++ S).getD (P.length + j) z) = (0, P.length + j) :=
    fun j hj => by
      have e : (P ++ O ++ S).getD (P.length + j) z = O[j] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append, hj]
      simp only [hR', e, List.getElem_mem, if_true, hOnd.idxOf_getElem j hj]
  have hjoin0 : ∀ a < (P ++ O ++ S).length,
      PlaceJoined n (t :: w) l (R' ((P ++ O ++ S).getD a z)) (0, a) := fun a ha => by
    simp only [List.length_append] at ha
    rcases Nat.lt_or_ge a P.length with ha' | ha'
    · rw [(hoth O).1 a ha', ← (hoth I).1 a ha']
      exact .trans _ _ _ (hold a (by simp; omega)) (hP a ha')
    · rcases Nat.lt_or_ge a (P.length + O.length) with ha'' | ha''
      · obtain ⟨j, rfl⟩ : ∃ j, a = P.length + j := ⟨a - P.length, by omega⟩
        rw [hnewO j (by omega)]
        exact .refl _
      · obtain ⟨j, rfl⟩ : ∃ j, a = P.length + O.length + j :=
          ⟨a - P.length - O.length, by omega⟩
        rw [(hoth O).2 j, ← (hoth I).2 j]
        exact .trans _ _ _ (hold _ (by simp; omega)) (hS j (by omega))
  have himI : G.JoinedLists
      (((List.range' P.length I.length).map (Prod.mk 1)).map (levelSegment z levels'))
      (G.live (G.ins v)) := by
    have hf : List.Forall₂ (Relation.EqvGen G.Straight)
        (((List.range' P.length I.length).map (Prod.mk 1)).map (levelSegment z levels'))
        ((List.range' P.length I.length).map fun a => (P ++ I ++ S).getD a z) := by
      rw [List.map_map]
      refine List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2
        fun a ha => ?_))
      exact h.top a (by simp only [List.mem_range'_1] at ha; simp; omega)
    rw [map_getD_range'] at hf
    exact (congrFun (congrFun List.forall₂_comp_perm_eq_perm_comp_forall₂ _) _).mp
      ⟨_, hf, hi.symm⟩
  have himO : ((List.range' P.length O.length).map (Prod.mk 0)).map (levelSegment z levels') =
      O := by
    rw [List.map_map]
    exact map_getD_range' P O S z
  refine ⟨fun r hr => ?_, fun r s hs => ?_, htop, fun u hu s hs => ?_, rfl, fun a _ => .refl _,
    by simpa [hlevels'] using h.bottom, fun g hg => ?_, fun s hs => ?_, fun r hr a ha => ?_,
    hjoin0, fun s hs => ?_, fun u hu => ?_⟩
  · rcases r with _ | r
    · simpa [hlevels'] using hact
    · simpa [hlevels', hsucc] using h.labels r (Nat.le_of_succ_le_succ hr)
  · rcases r with _ | r
    · exact htop s hs
    · exact ⟨(h.mem_level r s hs).1, hmono _ (h.mem_level r s hs).2⟩
  · rcases List.mem_cons.1 hu with rfl | hu
    · exact hmono _ (h.mem_top s (by simp [hi.mem_iff.1 hs])).2
    · exact hmono _ (h.mem_ins u hu s hs)
  · rcases List.mem_append.1 hg with hg | hg
    · rw [hnew_groups] at hg
      rcases List.mem_append.1 hg with hg | hg
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hg
        simp only [List.mem_range'_1, Nat.zero_add, Nat.zero_le, true_and] at ha
        refine Or.inl ⟨_, List.Perm.refl _, ?_⟩
        simp only [List.map_cons, List.map_nil, List.forall₂_cons, List.forall₂_nil_left_iff,
          and_true]
        have e := h.top a (by simp; omega)
        rw [(hoth I).1 a ha] at e
        show Relation.EqvGen G.Straight ((P ++ O ++ S).getD a z) (levelSegment z levels (0, a))
        rw [(hoth O).1 a ha]
        exact .symm _ _ e
      · rcases List.mem_cons.1 hg with rfl | hg
        · refine Or.inr ⟨v, ⟨_, ?_, List.forall₂_same.2 fun _ _ => .refl _⟩, himI⟩
          rw [himO]
          exact ho.symm
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hg
          simp only [List.mem_range'_1, Nat.zero_add, Nat.zero_le, true_and] at ha
          refine Or.inl ⟨_, List.Perm.refl _, ?_⟩
          simp only [List.map_cons, List.map_nil, List.forall₂_cons, List.forall₂_nil_left_iff,
            and_true]
          have e := h.top (P.length + I.length + a) (by simp; omega)
          rw [(hoth I).2 a] at e
          show Relation.EqvGen G.Straight ((P ++ O ++ S).getD (P.length + O.length + a) z)
            (levelSegment z levels (0, P.length + I.length + a))
          rw [(hoth O).2 a]
          exact .symm _ _ e
    · obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
      simpa [List.map_map, Function.comp_def, hseg] using h.groups g' hg'
  · rcases hcase s hs with hs | hs
    · rw [hre s hs]
      exact ⟨Nat.succ_le_succ (h.place s hs).1, (h.place s hs).2⟩
    · simp only [hR', hs, if_true]
      refine ⟨Nat.zero_le _, ?_⟩
      rw [hact, List.getElem?_map]
      simp [List.getElem?_append, List.idxOf_lt_length_iff.2 hs, List.getElem_idxOf]
  · rcases r with _ | r
    · exact hjoin0 a ha
    · have hs : Reached Λ₀ vs (levelSegment z levels (r, a)) := (h.mem_level r _ (by
        simp only [levelSegment,
          List.getD_eq_getElem _ _ (show a < (levels.getD r []).length from ha)]
        exact List.getElem_mem _)).2
      show PlaceJoined n (t :: w) l (R' (levelSegment z levels (r, a))) (r + 1, a)
      rw [hre _ hs]
      exact (h.left_joined r (Nat.le_of_succ_le_succ hr) a ha).shift t
  · rcases hcase s hs with hs | hs
    · rw [hre s hs, hseg]
      exact h.right_joined s hs
    · simp only [hR', hs, if_true]
      have e : levelSegment z levels' (0, P.length + O.idxOf s) = s := by
        simp [levelSegment, hlevels', List.getD_eq_getElem?_getD, List.getElem?_append,
          List.idxOf_lt_length_iff.2 hs, List.getElem_idxOf]
      rw [e]
      exact .refl _
  · rcases List.mem_cons.1 hu with rfl | hu
    · refine Or.inr ⟨_, hgmem _ (hnew_groups ▸ List.mem_append_right _ List.mem_cons_self),
        ⟨_, ho.map _, ?_⟩, ⟨_, hi.map _, ?_⟩⟩
      · conv => arg 2; rw [← map_getD_range' P O S z]
        rw [List.map_map]
        refine List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2
          fun a ha => ?_))
        simp only [List.mem_range'_1] at ha
        exact hjoin0 a (by simp; omega)
      · conv => arg 2; rw [← map_getD_range' P I S z]
        rw [List.map_map]
        refine List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2
          fun a ha => ?_))
        simp only [List.mem_range'_1] at ha
        exact hold a (by simp; omega)
    · have e : ∀ L : List (B ⊕ G.Inner), (∀ s ∈ L, Reached Λ₀ vs s) →
          L.map R' = (L.map R).map (Prod.map (· + 1) id) := fun L hL => by
        rw [List.map_map]
        exact List.map_congr_left fun s hs => hre s (hL s hs)
      rw [e _ fun s hs => Or.inr ⟨u, hu, hs⟩, e _ (h.mem_ins u hu)]
      rcases h.vertices u hu with hj | ⟨g, hg, h₁, h₂⟩
      · exact Or.inl (hj.shift t)
      · exact Or.inr ⟨_, List.mem_append_right _ (List.mem_map.2 ⟨g, hg, rfl⟩), h₁.shift t,
          h₂.shift t⟩

end SweepMaps

end MarkedWeb

/-- The groups of the outgoing and incoming places around a split. -/
theorem stepGroups_split (p a : ℕ) : ∀ X Y Z : List (ℕ × ℕ), X.length = p →
    (Y.length = 2 → stepOuts (.split p a) (X ++ Y ++ Z) = singletons X ++ Y :: singletons Z) ∧
      (Y.length = 1 → stepIns (.split p a) (X ++ Y ++ Z) = singletons X ++ Y :: singletons Z) := by
  rintro X Y Z rfl
  refine ⟨fun hY => ?_, fun hY => ?_⟩
  · match Y, hY with
    | [c, d], _ => simp [stepOuts, pairAt, singletons]
  · match Y, hY with
    | [c], _ => simp [stepIns, singletons]

/-- The groups of the outgoing and incoming places around a merge. -/
theorem stepGroups_merge (p : ℕ) : ∀ X Y Z : List (ℕ × ℕ), X.length = p →
    (Y.length = 1 → stepOuts (.merge p) (X ++ Y ++ Z) = singletons X ++ Y :: singletons Z) ∧
      (Y.length = 2 → stepIns (.merge p) (X ++ Y ++ Z) = singletons X ++ Y :: singletons Z) := by
  rintro X Y Z rfl
  refine ⟨fun hY => ?_, fun hY => ?_⟩
  · match Y, hY with
    | [c], _ => simp [stepOuts, singletons]
  · match Y, hY with
    | [c, d], _ => simp [stepIns, pairAt, singletons]

/-- The result of a merge at the end of a prefix. -/
theorem eq_of_mergeLabels {M a b : ℕ} : ∀ {u v x : List ℕ},
    WebStep.mergeLabels M u.length (u ++ a :: b :: v) = some x → x = u ++ (a + b) :: v
  | [], v, x, h => by
    simp only [List.length_nil, List.nil_append, WebStep.mergeLabels] at h
    split_ifs at h
    exact (Option.some.inj h).symm
  | c :: u, v, x, h => by
    simp only [List.length_cons, List.cons_append, WebStep.mergeLabels, Option.map_eq_some_iff] at h
    obtain ⟨y, hy, rfl⟩ := h
    rw [eq_of_mergeLabels hy, List.cons_append]

/-- The result of a split at the end of a prefix. -/
theorem eq_of_splitLabels {a c : ℕ} : ∀ {u v x : List ℕ},
    WebStep.splitLabels a u.length (u ++ c :: v) = some x → x = u ++ a :: (c - a) :: v
  | [], v, x, h => by
    simp only [List.length_nil, List.nil_append, WebStep.splitLabels] at h
    split_ifs at h
    exact (Option.some.inj h).symm
  | d :: u, v, x, h => by
    simp only [List.length_cons, List.cons_append, WebStep.splitLabels, Option.map_eq_some_iff] at h
    obtain ⟨y, hy, rfl⟩ := h
    rw [eq_of_splitLabels hy, List.cons_append]

namespace MarkedWeb

variable {B : Type} {col : B → ℕ} {G : MarkedWeb B col}

/-- The live colours on the two sides of a vertex have one sum. -/
theorem sum_live_colour_eq (v : Fin G.numVertices) :
    ((G.live (G.outs v)).map G.colour).sum = ((G.live (G.ins v)).map G.colour).sum := by
  have e : ∀ L : List (B ⊕ G.Inner), ((G.live L).map G.colour).sum = (L.map G.colour).sum :=
    fun L => by
      induction L with
      | nil => rfl
      | cons a L ih =>
        simp only [live, List.filter_cons]
        by_cases ha : G.colour a = 0
        · simpa [ha, live] using ih
        · simpa [ha, live] using ih
  rw [e, e]
  exact G.balanced v

/-- **Maps extend along a sweep through new vertices**: the old levels stay below the new ones. -/
theorem SweepMaps.exists_extend {z : B ⊕ G.Inner} {Λ₀ Λ₁ Λ : List (B ⊕ G.Inner)}
    {vs₁ vs : List (Fin G.numVertices)} {w₁ : List WebStep}
    {levels : List (List (B ⊕ G.Inner))} {R : B ⊕ G.Inner → ℕ × ℕ}
    (hm₁ : SweepMaps n l z Λ₀ vs₁ w₁ Λ₁ levels R) (h : G.Sweep Λ₁ vs w Λ)
    (hvs : (vs ++ vs₁).Nodup) (hsrc : ∀ s ∈ Λ₀, ∀ u, s ∉ G.outs u)
    (hw : wordAct (webAct n) (w ++ w₁) (some l) ≠ none) :
    ∃ new R', new.length = w.length ∧
      SweepMaps n l z Λ₀ (vs ++ vs₁) (w ++ w₁) Λ (new ++ levels) R' := by
  classical
  have htop : ∀ {vs' : List (Fin G.numVertices)} {w' : List WebStep} {Λ' : List (B ⊕ G.Inner)}
      {levels : List (List (B ⊕ G.Inner))} {R : B ⊕ G.Inner → ℕ × ℕ},
      SweepMaps n l z Λ₀ vs' w' Λ' levels R → regionLabels n w' l 0 = Λ'.map G.colour := by
    intro vs' w' Λ' levels R hm
    rw [hm.labels 0 (Nat.zero_le _)]
    refine List.ext_getElem (by simp only [List.length_map]; exact hm.length_top) fun a h₁ h₂ => ?_
    simp only [List.length_map] at h₁ h₂
    rw [List.getElem_map, List.getElem_map, ← List.getD_eq_getElem _ z h₁,
      ← List.getD_eq_getElem _ z h₂]
    exact colour_eq_of_eqvGen (hm.top a h₂)
  have hstep : ∀ {w' : List WebStep} {t : WebStep}, wordAct (webAct n) (t :: w') (some l) ≠ none →
      wordAct (webAct n) w' (some l) ≠ none ∧
        ∃ x, t.apply n (regionLabels n w' l 0) = some x ∧ regionLabels n (t :: w') l 0 = x := by
    intro w' t ht
    have ht' : wordAct (webAct n) w' (some l) ≠ none := fun e => ht (by
      show webAct n t (wordAct (webAct n) w' (some l)) = none
      rw [e]
      rfl)
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 ht'
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 ht
    refine ⟨ht', x, ?_, by simp [regionLabels, hx]⟩
    rw [show regionLabels n w' l 0 = y by simp [regionLabels, hy]]
    rw [show wordAct (webAct n) (t :: w') (some l) = webAct n t (wordAct (webAct n) w' (some l))
      from rfl, hy] at hx
    exact hx
  induction h with
  | nil => exact ⟨[], R, rfl, hm₁⟩
  | straight _ ho hi ih =>
    rw [List.cons_append, List.nodup_cons] at hvs
    obtain ⟨new, R', hnew, hm⟩ := ih hvs.2 hw
    exact ⟨new, _, hnew, hm.straight ho hi hvs.1 hsrc⟩
  | @split vs' w' P S v a b c _ ho hi ih =>
    rw [List.cons_append, List.nodup_cons] at hvs
    rw [List.cons_append] at hw
    obtain ⟨hw', x, hx, hx'⟩ := hstep hw
    obtain ⟨new, R', hnew, hm⟩ := ih hvs.2 hw'
    rw [htop hm, List.map_append, List.map_cons] at hx
    have hc : G.colour c = G.colour a + G.colour b := by
      have e := sum_live_colour_eq (G := G) v
      rw [(ho.map G.colour).sum_eq, hi] at e
      simpa using e.symm
    have hP : P.length = (P.map G.colour).length := (List.length_map _).symm
    have e := eq_of_splitLabels (hP ▸ hx : WebStep.splitLabels _ _ _ = some x)
    rw [hc, Nat.add_sub_cancel_left] at e
    have hm' := SweepMaps.cons (t := .split P.length (G.colour a)) (O := [a, b]) (I := [c])
      (P := P) (S := S) (by simpa using hm) ho (List.Perm.of_eq hi) hvs.1 hsrc
      (fun X Y Z hX hY => (stepGroups_split _ _ X Y Z hX).1 hY)
      (fun X Y Z hX hY => (stepGroups_split _ _ X Y Z hX).2 hY) (by simp [hx', e])
    exact ⟨_ :: new, _, congrArg (· + 1) hnew, by simpa using hm'⟩
  | @merge vs' w' P S v a b c _ ho hi ih =>
    rw [List.cons_append, List.nodup_cons] at hvs
    rw [List.cons_append] at hw
    obtain ⟨hw', x, hx, hx'⟩ := hstep hw
    obtain ⟨new, R', hnew, hm⟩ := ih hvs.2 hw'
    rw [htop hm, List.map_append, List.map_cons, List.map_cons] at hx
    have hc : G.colour c = G.colour a + G.colour b := by
      have e := sum_live_colour_eq (G := G) v
      rw [(hi.map G.colour).sum_eq, ho] at e
      simpa using e
    have hP : P.length = (P.map G.colour).length := (List.length_map _).symm
    have e := eq_of_mergeLabels (hP ▸ hx : WebStep.mergeLabels _ _ _ = some x)
    rw [← hc] at e
    have hm' := SweepMaps.cons (t := .merge P.length) (O := [c]) (I := [a, b])
      (P := P) (S := S) (by simpa using hm) (List.Perm.of_eq ho) hi hvs.1 hsrc
      (fun X Y Z hX hY => (stepGroups_merge _ X Y Z hX).1 hY)
      (fun X Y Z hX hY => (stepGroups_merge _ X Y Z hX).2 hY) (by simp [hx', e])
    exact ⟨_ :: new, _, congrArg (· + 1) hnew, by simpa using hm'⟩

/-- **Every sweep through different vertices has maps.** -/
theorem Sweep.exists_sweepMaps (z : B ⊕ G.Inner) {Λ₀ Λ : List (B ⊕ G.Inner)}
    {vs : List (Fin G.numVertices)} (h : G.Sweep Λ₀ vs w Λ) (hvs : vs.Nodup)
    (hnd : Λ₀.Nodup) (hsrc : ∀ s ∈ Λ₀, ∀ u, s ∉ G.outs u) (hlive : ∀ s ∈ Λ₀, G.colour s ≠ 0)
    (hl : l = Λ₀.map G.colour) (hw : wordAct (webAct n) w (some l) ≠ none) :
    ∃ levels R, SweepMaps n l z Λ₀ vs w Λ levels R := by
  classical
  obtain ⟨new, R, -, hm⟩ := (sweepMaps_nil (n := n) (z := z) hnd hl hlive).exists_extend h
    (by simpa using hvs) hsrc (by simpa using hw)
  exact ⟨new ++ [Λ₀], R, by simpa using hm⟩

end MarkedWeb

end FoamCat

end
