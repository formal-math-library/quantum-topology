/-
Two stars glued along a web star: the link of a point of the middle plane.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.LinkTransport
import Canon.Lemmas.LinkPoly.FoamEvaluation.FiniteCheck
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin

/-!
# Glued stars

At a point of a web with two or three segments, indexed by `E`, a foam over it and a foam under
it each have a star: one upright edge to a tip and, for every segment, a triangle at the segment
and a triangle at the tip, joined along a spoke to a middle point.  Glued along the segments the
two stars have as link a circle or a theta graph, and the cyclic orders are compatible when the
turns about the two tips are inverse to each other.

* `GlFoam.Triangulation.turnsTo_pair`: the turn at an edge with two triangles.
* `GlFoam.Triangulation.IsGluedStar.isInteriorLink`: the link is that of an interior point.
* `GlFoam.Triangulation.IsGluedStar.isCompatibleAt`: compatibility.
-/

namespace GlFoam.Triangulation

open FiniteCheck

/-- The neighbours of the centre of two glued stars: the two tips, the far ends of the segments
and the middle points of the two sides. -/
abbrev GluedPoint (E : Type) : Type := Bool ⊕ E ⊕ (Bool × E)

/-- The arcs of the link of two glued stars, each given once. -/
def gluedArc {E : Type} [DecidableEq E] : GluedPoint E → GluedPoint E → Bool
  | .inr (.inl e), .inr (.inr x) => decide (x.2 = e)
  | .inl s, .inr (.inr x) => decide (x.1 = s)
  | _, _ => false

/-- The link of the centre of two glued stars. -/
def gluedGraph (E : Type) [DecidableEq E] : SimpleGraph (GluedPoint E) :=
  SimpleGraph.fromRel fun x y => gluedArc x y = true

instance (E : Type) [DecidableEq E] : DecidableRel (gluedGraph E).Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ (gluedArc x y = true ∨ gluedArc y x = true)))

/-- Every arc of the link lies on a circle through both tips, so it is no bridge. -/
theorem gluedGraph_not_isBridge {E : Type} [DecidableEq E] [Nontrivial E] {x y : GluedPoint E}
    (h : (gluedGraph E).Adj x y) : ¬ (gluedGraph E).IsBridge s(x, y) := by
  wlog harc : gluedArc x y = true generalizing x y
  · rw [Sym2.eq_swap]
    exact this h.symm (h.2.resolve_left harc)
  rw [SimpleGraph.isBridge_iff, not_not]
  have step : ∀ a b : GluedPoint E, gluedArc a b = true → a ≠ x ∨ b ≠ y →
      ((gluedGraph E).deleteEdges {s(x, y)}).Reachable a b := by
    intro a b hab hne
    refine SimpleGraph.Adj.reachable ?_
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, gluedGraph, SimpleGraph.fromRel_adj]
    rcases a with s | e | ⟨s, e⟩ <;> rcases b with s' | e' | ⟨s', e'⟩ <;>
      simp [gluedArc] at hab ⊢ <;> rcases x with t | f | ⟨t, f⟩ <;>
      rcases y with t' | f' | ⟨t', f'⟩ <;> simp_all [gluedArc]
    all_goals tauto
  have leg : ∀ s e, .inr (.inr (s, e)) ≠ y →
      ((gluedGraph E).deleteEdges {s(x, y)}).Reachable (.inl s) (.inr (.inl e)) := fun s e h =>
    (step _ (.inr (.inr (s, e))) (by simp [gluedArc]) (Or.inr h)).trans
      (step _ _ (by simp [gluedArc]) (Or.inr h)).symm
  rcases x with s | e | ⟨s, e⟩ <;> rcases y with s' | e' | ⟨t, f⟩ <;> simp [gluedArc] at harc <;>
    subst harc <;> obtain ⟨e, he⟩ := exists_ne f
  · exact (leg t e (by simp [he])).trans <| (leg (!t) e (by simp)).symm.trans <|
      (leg (!t) f (by simp)).trans (step _ _ (by simp [gluedArc]) (Or.inl (by simp)))
  · exact (leg (!t) f (by simp)).symm.trans <| (leg (!t) e (by simp)).trans <|
      (leg t e (by simp [he])).symm.trans (step _ _ (by simp [gluedArc]) (Or.inl (by simp)))

/-- Over two segments the link is a circle, an interior link. -/
theorem gluedGraph_two : IsInteriorLink (gluedGraph (Fin 2)) :=
  isInteriorLink_of_reach _ 4 (.inl false) (by decide +kernel) (by decide +kernel)
    (fun _ _ => gluedGraph_not_isBridge) (by decide +kernel) (by decide +kernel)

/-- Over three segments the link is a theta graph, an interior link. -/
theorem gluedGraph_three : IsInteriorLink (gluedGraph (Fin 3)) :=
  isInteriorLink_of_reach _ 4 (.inl false) (by decide +kernel) (by decide +kernel)
    (fun _ _ => gluedGraph_not_isBridge) (by decide +kernel) (by decide +kernel)

/-- The link of two stars glued along two or three segments is that of an interior point. -/
theorem gluedGraph_isInteriorLink (E : Type) [DecidableEq E] [Fintype E]
    (hE : Fintype.card E = 2 ∨ Fintype.card E = 3) : IsInteriorLink (gluedGraph E) := by
  have iso : ∀ n, Fintype.card E = n → Nonempty (gluedGraph (Fin n) ≃g gluedGraph E) := by
    intro n hn
    let e : Fin n ≃ E := (Fintype.equivFinOfCardEq hn).symm
    refine ⟨⟨Equiv.sumCongr (Equiv.refl Bool)
      (Equiv.sumCongr e (Equiv.prodCongr (Equiv.refl Bool) e)), fun {x y} => ?_⟩⟩
    rcases x with s | a | ⟨s, a⟩ <;> rcases y with s' | b | ⟨s', b⟩ <;>
      simp [gluedGraph, gluedArc, e.injective.eq_iff]
  rcases hE with h | h
  · obtain ⟨f⟩ := iso 2 h
    exact gluedGraph_two.of_iso f
  · obtain ⟨f⟩ := iso 3 h
    exact gluedGraph_three.of_iso f

variable {α : Type} [DecidableEq α] {T : ℕ} {vertex : Fin T → Fin 3 → α}
  {next : Fin T × Fin 3 → Fin T × Fin 3}

/-- A dart of the triangle `t` at `v` whose edge runs to `w`. -/
def IsDartAt (vertex : Fin T → Fin 3 → α) (t : Fin T) (v w : α)
    (d : (Fin T × Fin 3) × Bool) : Prop :=
  d.1.1 = t ∧ dartPoint vertex d = v ∧ edge vertex d.1 = s(v, w)

/-- At an edge of two triangles the turn passes from one to the other. -/
theorem turnsTo_pair (hinj : ∀ t, Function.Injective (vertex t)) {t₁ t₂ : Fin T} {v w : α}
    (hboth : ∀ t, v ∈ Set.range (vertex t) ∧ w ∈ Set.range (vertex t) ↔ t = t₁ ∨ t = t₂)
    (hne : t₁ ≠ t₂) {d y : (Fin T × Fin 3) × Bool} (hd : IsDartAt vertex t₁ v w d) :
    TurnsTo vertex next d y ↔ IsDartAt vertex t₂ v w y := by
  obtain ⟨ht, hp, he⟩ := hd
  have hc : (sidesAlong vertex d.1).card = 2 := by
    classical
    rw [card_sidesAlong_eq hinj he, Nat.card_eq_fintype_card, Fintype.card_subtype,
      show (Finset.univ.filter fun t => v ∈ Set.range (vertex t) ∧ w ∈ Set.range (vertex t)) =
        {t₁, t₂} by ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hboth,
          Finset.mem_insert, Finset.mem_singleton],
      Finset.card_pair hne]
  have hnb : ¬ IsBinding vertex d.1 := by unfold IsBinding; omega
  have hnd : ¬ IsBoundary vertex d.1 := by unfold IsBoundary; omega
  constructor
  · rintro ⟨h1, h2, -, h4⟩
    have hy : edge vertex y.1 = s(v, w) := h2.trans he
    refine ⟨((hboth _).1 (mem_range_of_edge hy)).resolve_left fun e => ?_, h1.trans hp, hy⟩
    have := dart_unique hinj (e.trans ht.symm) h1 h2
    exact (h4 hnb).elim (fun h => h (by rw [this])) hnd
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h2.trans hp.symm, h3.trans he.symm, fun h => absurd h hnb, fun _ => Or.inl fun e => ?_⟩
    exact hne (by rw [← ht, ← h1, e])

variable {E : Type}

/-- Two stars glued at `v`: for either of the two sides and every segment the triangle at the
segment and the one at the tip, and no other triangle at `v`. -/
structure IsGluedStar (vertex : Fin T → Fin 3 → α) (v : α) (ν : GluedPoint E → α)
    (top side : Bool → E → Fin T) : Prop where
  vertex_injective : ∀ t, Function.Injective (vertex t)
  injective : Function.Injective ν
  ne_center : ∀ x, ν x ≠ v
  range_top : ∀ s e, Set.range (vertex (top s e)) =
    {v, ν (.inr (.inr (s, e))), ν (.inr (.inl e))}
  range_side : ∀ s e, Set.range (vertex (side s e)) = {v, ν (.inr (.inr (s, e))), ν (.inl s)}
  exhaust : ∀ t, v ∈ Set.range (vertex t) → ∃ s e, t = top s e ∨ t = side s e

namespace IsGluedStar

variable {v : α} {ν : GluedPoint E → α} {top side : Bool → E → Fin T}
  (h : IsGluedStar vertex v ν top side)

include h

omit [DecidableEq α] in
/-- The points of a triangle at a segment, among the neighbours. -/
theorem mem_top (s : Bool) (e : E) (x : GluedPoint E) :
    ν x ∈ Set.range (vertex (top s e)) ↔ x = .inr (.inr (s, e)) ∨ x = .inr (.inl e) := by
  rw [h.range_top]
  simp [h.injective.eq_iff, h.ne_center x]

omit [DecidableEq α] in
/-- The points of a triangle at a tip, among the neighbours. -/
theorem mem_side (s : Bool) (e : E) (x : GluedPoint E) :
    ν x ∈ Set.range (vertex (side s e)) ↔ x = .inr (.inr (s, e)) ∨ x = .inl s := by
  rw [h.range_side]
  simp [h.injective.eq_iff, h.ne_center x]

omit [DecidableEq α] in
/-- The centre lies in every triangle of the two stars. -/
theorem center_mem (s : Bool) (e : E) :
    v ∈ Set.range (vertex (top s e)) ∧ v ∈ Set.range (vertex (side s e)) := by
  rw [h.range_top, h.range_side]
  simp

omit [DecidableEq α] in
/-- The triangles at segments differ. -/
theorem top_inj {s s' : Bool} {e e' : E} (he : top s e = top s' e') : s = s' ∧ e = e' := by
  have := (h.mem_top s' e' (.inr (.inr (s, e)))).1 (he ▸ (h.mem_top s e _).2 (Or.inl rfl))
  simpa using this

omit [DecidableEq α] in
/-- The triangles at tips differ. -/
theorem side_inj {s s' : Bool} {e e' : E} (he : side s e = side s' e') : s = s' ∧ e = e' := by
  have := (h.mem_side s' e' (.inr (.inr (s, e)))).1 (he ▸ (h.mem_side s e _).2 (Or.inl rfl))
  simpa using this

omit [DecidableEq α] in
/-- A triangle at a segment is no triangle at a tip. -/
theorem top_ne_side (s s' : Bool) (e e' : E) : top s e ≠ side s' e' := fun he => by
  simpa using (h.mem_side s' e' (.inr (.inl e))).1 (he ▸ (h.mem_top s e _).2 (Or.inr rfl))

omit [DecidableEq α] in
/-- The neighbours of the centre. -/
theorem neighbours_eq [Nonempty E] : neighbours vertex v = Set.range ν := by
  ext w
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨hv, hw⟩ := mem_range_of_edge hx
    have hne : w ≠ v := by
      intro e
      subst e
      rcases Sym2.eq_iff.1 hx with ⟨a, b⟩ | ⟨a, b⟩ <;>
        exact absurd (h.vertex_injective x.1 (a.trans b.symm)) (by omega)
    obtain ⟨s, e, ht | ht⟩ := h.exhaust x.1 hv <;> rw [ht] at hw
    · rw [h.range_top] at hw
      rcases hw with hw | hw | hw
      · exact absurd hw hne
      · exact ⟨_, hw.symm⟩
      · exact ⟨_, hw.symm⟩
    · rw [h.range_side] at hw
      rcases hw with hw | hw | hw
      · exact absurd hw hne
      · exact ⟨_, hw.symm⟩
      · exact ⟨_, hw.symm⟩
  · rintro ⟨x, rfl⟩
    have key : ∃ t, v ∈ Set.range (vertex t) ∧ ν x ∈ Set.range (vertex t) := by
      rcases x with s | e | ⟨s, e⟩
      · obtain ⟨e⟩ := ‹Nonempty E›
        exact ⟨side s e, (h.center_mem s e).2, (h.mem_side _ _ _).2 (Or.inr rfl)⟩
      · exact ⟨top true e, (h.center_mem _ e).1, (h.mem_top _ _ _).2 (Or.inr rfl)⟩
      · exact ⟨top s e, (h.center_mem s e).1, (h.mem_top _ _ _).2 (Or.inl rfl)⟩
    obtain ⟨t, hv, hw⟩ := key
    obtain ⟨k, hk⟩ := exists_side hv hw (h.ne_center x).symm
    exact ⟨(t, k), hk⟩

omit [DecidableEq α] in
/-- The centre has the link of an interior point. -/
theorem isInteriorLink [DecidableEq E] [Fintype E]
    (hE : Fintype.card E = 2 ∨ Fintype.card E = 3) : IsInteriorLink (linkGraph vertex v) := by
  have : Nonempty E := Fintype.card_pos_iff.1 (by omega)
  let f : GluedPoint E ≃ neighbours vertex v :=
    (Equiv.ofInjective ν h.injective).trans (Equiv.setCongr h.neighbours_eq.symm)
  have hf : ∀ x, (f x : α) = ν x := fun x => rfl
  refine (gluedGraph_isInteriorLink E hE).of_iso ⟨f, fun {x y} => ?_⟩
  show (f x ≠ f y ∧ _) ↔ (gluedGraph E).Adj x y
  rw [f.injective.ne_iff, gluedGraph, SimpleGraph.fromRel_adj, hf, hf]
  refine and_congr_right fun hne => ⟨?_, ?_⟩
  · rintro ⟨t, hv, hx, hy⟩
    obtain ⟨s, e, rfl | rfl⟩ := h.exhaust t hv
    · rw [h.mem_top] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all [gluedArc]
    · rw [h.mem_side] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all [gluedArc]
  · intro harc
    rcases x with s | a | ⟨s, a⟩ <;> rcases y with s' | b | ⟨s', b⟩ <;>
      simp [gluedArc] at harc
    · subst harc
      exact ⟨side s' b, (h.center_mem _ _).2, (h.mem_side _ _ _).2 (Or.inr rfl),
        (h.mem_side _ _ _).2 (Or.inl rfl)⟩
    · subst harc
      exact ⟨top s' b, (h.center_mem _ _).1, (h.mem_top _ _ _).2 (Or.inr rfl),
        (h.mem_top _ _ _).2 (Or.inl rfl)⟩
    · subst harc
      exact ⟨side s a, (h.center_mem _ _).2, (h.mem_side _ _ _).2 (Or.inl rfl),
        (h.mem_side _ _ _).2 (Or.inr rfl)⟩
    · subst harc
      exact ⟨top s a, (h.center_mem _ _).1, (h.mem_top _ _ _).2 (Or.inl rfl),
        (h.mem_top _ _ _).2 (Or.inr rfl)⟩

/-- The cyclic orders at the centre are compatible when the turn about one tip is the inverse of
the turn about the other. -/
theorem isCompatibleAt [Fintype E] (hE : Fintype.card E = 2 ∨ Fintype.card E = 3)
    (σ : Equiv.Perm E)
    (hturn : ∀ (s : Bool) (e : E) (d y : (Fin T × Fin 3) × Bool),
      IsDartAt vertex (side s e) v (ν (.inl s)) d →
      (TurnsTo vertex next d y ↔
        IsDartAt vertex (side s (cond s (σ.symm e) (σ e))) v (ν (.inl s)) y)) :
    IsCompatibleAt vertex next v := by
  classical
  have : Nonempty E := Fintype.card_pos_iff.1 (by omega)
  -- the darts: side, segment, at the segment or at the tip, along the spoke or not
  let tri : Bool × E × Bool × Bool → Fin T := fun i =>
    cond i.2.2.1 (top i.1 i.2.1) (side i.1 i.2.1)
  let node : Bool × E × Bool × Bool → GluedPoint E := fun i =>
    cond i.2.2.2 (.inr (.inr (i.1, i.2.1))) (cond i.2.2.1 (.inr (.inl i.2.1)) (.inl i.1))
  have hmem : ∀ i, v ∈ Set.range (vertex (tri i)) ∧ ν (node i) ∈ Set.range (vertex (tri i)) := by
    rintro ⟨s, e, _ | _, _ | _⟩
    · exact ⟨(h.center_mem s e).2, (h.mem_side s e _).2 (Or.inr rfl)⟩
    · exact ⟨(h.center_mem s e).2, (h.mem_side s e _).2 (Or.inl rfl)⟩
    · exact ⟨(h.center_mem s e).1, (h.mem_top s e _).2 (Or.inr rfl)⟩
    · exact ⟨(h.center_mem s e).1, (h.mem_top s e _).2 (Or.inl rfl)⟩
  choose D hD using fun i => exists_dart (hmem i).1 (hmem i).2 (h.ne_center _).symm
  have huniq : ∀ i y, IsDartAt vertex (tri i) v (ν (node i)) y → y = D i := fun i y hy =>
    dart_unique h.vertex_injective (hy.1.trans (hD i).1.symm) (hy.2.1.trans (hD i).2.1.symm)
      (hy.2.2.trans (hD i).2.2.symm)
  let ψ : Bool × E × Bool × Bool → {d : (Fin T × Fin 3) × Bool // dartPoint vertex d = v} :=
    fun i => ⟨D i, (hD i).2.1⟩
  have hψ : Function.Bijective ψ := by
    constructor
    · intro i j hij
      have e1 : D i = D j := congrArg Subtype.val hij
      have et : tri i = tri j := by rw [← (hD i).1, e1, (hD j).1]
      have en : node i = node j := by
        have h' : s(v, ν (node i)) = s(v, ν (node j)) := by rw [← (hD i).2.2, e1, (hD j).2.2]
        exact h.injective (Sym2.congr_right.1 h')
      obtain ⟨s, e, b, c⟩ := i
      obtain ⟨s', e', b', c'⟩ := j
      cases b <;> cases b' <;> simp only [tri, cond_true, cond_false] at et
      · obtain ⟨rfl, rfl⟩ := h.side_inj et
        cases c <;> cases c' <;> simp [node] at en ⊢
      · exact absurd et.symm (h.top_ne_side _ _ _ _)
      · exact absurd et (h.top_ne_side _ _ _ _)
      · obtain ⟨rfl, rfl⟩ := h.top_inj et
        cases c <;> cases c' <;> simp [node] at en ⊢
    · rintro ⟨⟨⟨t, k⟩, b⟩, hd⟩
      have hv : v ∈ Set.range (vertex t) := by
        cases b
        · exact ⟨k + 1, hd⟩
        · exact ⟨k, hd⟩
      obtain ⟨w, hw, hwr⟩ : ∃ w, edge vertex (t, k) = s(v, w) ∧ w ∈ Set.range (vertex t) := by
        cases b
        · exact ⟨vertex t k, by rw [← hd]; exact Sym2.eq_swap, k, rfl⟩
        · exact ⟨vertex t (k + 1), by rw [← hd]; rfl, k + 1, rfl⟩
      have hwn : w ∈ neighbours vertex v := ⟨(t, k), hw⟩
      rw [h.neighbours_eq] at hwn
      obtain ⟨x, rfl⟩ := hwn
      obtain ⟨s, e, ht | ht⟩ := h.exhaust t hv <;> rw [ht] at hwr
      · rcases (h.mem_top s e x).1 hwr with rfl | rfl
        · exact ⟨(s, e, true, true), Subtype.ext (huniq (s, e, true, true) _ ⟨ht, hd, hw⟩).symm⟩
        · exact ⟨(s, e, true, false), Subtype.ext (huniq (s, e, true, false) _ ⟨ht, hd, hw⟩).symm⟩
      · rcases (h.mem_side s e x).1 hwr with rfl | rfl
        · exact ⟨(s, e, false, true), Subtype.ext (huniq (s, e, false, true) _ ⟨ht, hd, hw⟩).symm⟩
        · exact ⟨(s, e, false, false),
            Subtype.ext (huniq (s, e, false, false) _ ⟨ht, hd, hw⟩).symm⟩
  -- the other corner
  have hoc : ∀ s e b c, otherCorner (D (s, e, b, c)) = D (s, e, b, !c) := by
    intro s e b c
    have hr : Set.range (vertex (D (s, e, b, c)).1.1) =
        {v, ν (node (s, e, b, c)), ν (node (s, e, b, !c))} := by
      rw [(hD (s, e, b, c)).1]
      cases b <;> cases c <;> simp only [tri, node, cond_true, cond_false, Bool.not_true,
        Bool.not_false, h.range_top, h.range_side]
      · rw [Set.pair_comm]
      · rw [Set.pair_comm]
    obtain ⟨o1, o2, o3⟩ :=
      edge_otherCorner h.vertex_injective (hD (s, e, b, c)).2.1 (hD (s, e, b, c)).2.2 hr
    exact huniq (s, e, b, !c) _ ⟨o1.trans (hD (s, e, b, c)).1, o2, o3⟩
  -- the turn after the other corner
  let g : Bool × E × Bool × Bool → Bool × E × Bool × Bool := fun i =>
    cond i.2.2.2
      (cond i.2.2.1 (!i.1, i.2.1, true, false)
        (i.1, cond i.1 (σ.symm i.2.1) (σ i.2.1), false, false))
      (i.1, i.2.1, !i.2.2.1, true)
  have hg : ∀ i y, TurnsTo vertex next (otherCorner (D i)) y ↔ y = D (g i) := by
    rintro ⟨s, e, b, c⟩ y
    have hcenter : ∀ t, v ∈ Set.range (vertex t) → ∃ s e, t = top s e ∨ t = side s e := h.exhaust
    have close : ∀ j, (IsDartAt vertex (tri j) v (ν (node j)) y ↔ y = D j) := fun j =>
      ⟨huniq j y, fun hy => hy ▸ hD j⟩
    rw [hoc, ← close]
    cases c
    · -- along a spoke
      refine turnsTo_pair h.vertex_injective (t₁ := tri (s, e, b, true)) (fun t => ?_) ?_
        (hD (s, e, b, true))
      · constructor
        · rintro ⟨hv, hw⟩
          obtain ⟨s', e', rfl | rfl⟩ := hcenter t hv
          · have := (h.mem_top _ _ _).1 hw
            simp [node, g] at this
            obtain ⟨rfl, rfl⟩ := this
            cases b <;> simp [tri, g]
          · have := (h.mem_side _ _ _).1 hw
            simp [node, g] at this
            obtain ⟨rfl, rfl⟩ := this
            cases b <;> simp [tri, g]
        · rintro (rfl | rfl)
          · exact hmem (s, e, b, true)
          · exact hmem (g (s, e, b, false))
      · cases b <;> simp [tri, g]
        · exact (h.top_ne_side s s e e).symm
        · exact h.top_ne_side s s e e
    · cases b
      · exact hturn s e _ y (hD (s, e, false, false))
      · -- along a segment
        refine turnsTo_pair h.vertex_injective (t₁ := tri (s, e, true, false)) (fun t => ?_) ?_
          (hD (s, e, true, false))
        · constructor
          · rintro ⟨hv, hw⟩
            obtain ⟨s', e', rfl | rfl⟩ := hcenter t hv
            · have := (h.mem_top _ _ _).1 hw
              simp [node, g] at this
              subst this
              cases s <;> cases s' <;> simp [tri, g]
            · have := (h.mem_side _ _ _).1 hw
              simp [node, g] at this
          · rintro (rfl | rfl)
            · exact hmem (s, e, true, false)
            · exact hmem (g (s, e, true, true))
        · simp only [tri, g, cond_true]
          exact fun he => by simpa using (h.top_inj he).1
  -- the regions are as many as the segments
  let L : Bool × E × Bool × Bool → E := fun i =>
    cond ((i.2.2.1 == i.2.2.2) ^^ i.1) i.2.1 (σ i.2.1)
  have hface : Nat.card (LinkFace vertex next v) = Fintype.card E := by
    have e1 : Nat.card (LinkFace vertex next v) = Nat.card (Quot fun i j => j = g i) := by
      refine (Nat.card_congr (Quot.congr (Equiv.ofBijective ψ hψ) fun i j => ?_)).symm
      show _ ↔ TurnsTo vertex next (otherCorner (D i)) (D j)
      rw [hg]
      exact ⟨fun e => by rw [e], fun e => hψ.1 (Subtype.ext e)⟩
    rw [e1, ← Nat.card_eq_fintype_card]
    let f : (Quot fun i j => j = g i) → E := Quot.lift L fun i j hij => by
      subst hij
      obtain ⟨s, e, b, c⟩ := i
      cases s <;> cases b <;> cases c <;> simp [L, g]
    refine Nat.card_eq_of_bijective f ⟨?_, fun e => ⟨Quot.mk _ (false, e, false, false), rfl⟩⟩
    have step : ∀ i, Quot.mk (fun i j => j = g i) i = Quot.mk _ (g i) := fun i => Quot.sound rfl
    have hrep : ∀ i, Quot.mk (fun i j => j = g i) i = Quot.mk _ (false, L i, false, false) := by
      rintro ⟨s, e, b, c⟩
      have c1 : ∀ a, Quot.mk (fun i j => j = g i) (false, a, true, false) =
          Quot.mk _ (false, σ a, false, false) := fun a => (step _).trans (step _)
      have c2 : ∀ a, Quot.mk (fun i j => j = g i) (true, a, false, false) =
          Quot.mk _ (false, a, true, false) := fun a => (step _).trans (step _)
      have c3 : ∀ a, Quot.mk (fun i j => j = g i) (true, a, true, false) =
          Quot.mk _ (true, σ.symm a, false, false) := fun a => (step _).trans (step _)
      cases s <;> cases b <;> cases c
      · rfl
      · exact step _
      · exact c1 e
      · refine ((step (false, e, true, true)).trans (c3 e)).trans ((c2 _).trans ((c1 _).trans ?_))
        simp [L, g]
      · exact (c2 e).trans (c1 e)
      · refine (step _).trans ((c2 _).trans ((c1 _).trans ?_))
        simp [L, g]
      · refine (c3 e).trans ((c2 _).trans ((c1 _).trans ?_))
        simp [L]
      · exact (step _).trans (c1 e)
    rintro ⟨i⟩ ⟨j⟩ hij
    show Quot.mk _ i = Quot.mk _ j
    rw [hrep i, hrep j, show L i = L j from hij]
  have hneigh : Nat.card (neighbours vertex v) = 2 + 3 * Fintype.card E := by
    rw [h.neighbours_eq, ← Nat.card_congr (Equiv.ofInjective ν h.injective),
      Nat.card_eq_fintype_card]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
    omega
  have htri : (Finset.univ.filter fun t => ∃ k, vertex t k = v).card = 4 * Fintype.card E := by
    have himg : (Finset.univ.filter fun t => ∃ k, vertex t k = v) =
        Finset.univ.image fun p : Bool × E × Bool => cond p.2.2 (top p.1 p.2.1) (side p.1 p.2.1) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ht
        obtain ⟨s, e, rfl | rfl⟩ := h.exhaust t ht
        · exact ⟨(s, e, true), rfl⟩
        · exact ⟨(s, e, false), rfl⟩
      · rintro ⟨⟨s, e, b⟩, rfl⟩
        cases b
        · exact (h.center_mem s e).2
        · exact (h.center_mem s e).1
    rw [himg, Finset.card_image_of_injective]
    · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
      omega
    · rintro ⟨s, e, b⟩ ⟨s', e', b'⟩ he
      cases b <;> cases b' <;> simp only [cond_true, cond_false] at he
      · obtain ⟨rfl, rfl⟩ := h.side_inj he; rfl
      · exact absurd he.symm (h.top_ne_side _ _ _ _)
      · exact absurd he (h.top_ne_side _ _ _ _)
      · obtain ⟨rfl, rfl⟩ := h.top_inj he; rfl
  unfold IsCompatibleAt
  rw [hface, hneigh, htri]
  omega

end IsGluedStar

end GlFoam.Triangulation
