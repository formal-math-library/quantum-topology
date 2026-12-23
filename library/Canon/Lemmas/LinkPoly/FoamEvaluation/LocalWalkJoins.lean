/-
Joined ends of the contracted arcs of programs of local walks.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.LocalWalkContraction
import Canon.Lemmas.LinkPoly.FoamEvaluation.EventJoins

/-!
# Joins along contracted arcs

Arcs read off tables of pigments are kept by an injective renaming, and there are none for a
pigment that is not a renamed one.  Ends that the contracted arcs join are joined in the planes of
the slab, and so are events joined there.

* `GlFoam.ChainStep.tableParted_image`, `GlFoam.ChainStep.tableJoined_image`: renamed pigments.
* `GlFoam.ChainStep.not_tableParted_of_notMem`, `GlFoam.ChainStep.not_tableJoined_of_notMem`:
  the other pigments.
* `GlFoam.SlabFoam.IsContraction.eqvGen_ends`, `GlFoam.SlabFoam.IsContraction.eqvGen_through`:
  joined ends are joined in the slab.
* `GlFoam.isEventJoin_map`: joined events mapped.
-/

namespace GlFoam

open LocalStep

/-- Joined events are joined after a map that keeps what joins them. -/
theorem isEventJoin_map {α β : Type*} {J : α → α → Prop} {J' : β → β → Prop} {g : α → β}
    {L : List (Bool × α)} {e : ℤ} (h : IsEventJoin J L e)
    (hg : ∀ a ∈ L, ∀ b ∈ L, J a.2 b.2 → J' (g a.2) (g b.2)) :
    IsEventJoin J' (L.map fun a => (a.1, g a.2)) e := by
  induction h with
  | nil => exact .nil
  | @pair A B e b u v _ huv ih =>
    have sub : ∀ a ∈ A ++ B, a ∈ A ++ (b, u) :: (!b, v) :: B := fun a ha => by
      rcases List.mem_append.1 ha with ha | ha
      exacts [List.mem_append_left _ ha,
        List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha))]
    have ih' := ih fun a ha c hc => hg a (sub a ha) c (sub c hc)
    rw [List.map_append] at ih'
    rw [List.map_append, List.map_cons, List.map_cons]
    exact ih'.pair b (g u) (g v) (hg (b, u) (by simp) (!b, v) (by simp) huv)

namespace ChainStep

variable {ι : Type*} [DecidableEq ι] {C C' : Type*} [DecidableEq C] [DecidableEq C']

/-- What two pigments part at the anchors of a level of the tables. -/
abbrev tableParted (P : List (ChainStep ι)) (A : List C) (T : ι → Fin 8 → Finset C) (i j : C)
    (l : ℕ) : Anchor ι → Prop :=
  IsPartedAnchor (colourAt P A T l) i j

/-- What two pigments join along a walk of the tables. -/
abbrev tableJoined (next : ι × Bool → ι × Bool) (P : List (ChainStep ι)) (A : List C)
    (T : ι → Fin 8 → Finset C) (i j : C) (l : ℕ) (v w : Anchor ι) : Prop :=
  ∃ s ∈ P[l]?, ∃ a ∈ A[l]?,
    IsJoinedAnchors next s.walk a (colourAt P A T l) (colourAt P A T (l + 1)) i j v w

variable {next : ι × Bool → ι × Bool} {P : List (ChainStep ι)} {A : List C}
  {T : ι → Fin 8 → Finset C} {f : C → C'} (hf : Function.Injective f)

include hf

/-- **Renamed pigments part alike.** -/
theorem tableParted_image (i j : C) :
    tableParted P (A.map f) (fun c k => (T c k).image f) (f i) (f j) = tableParted P A T i j :=
  funext fun l => funext fun v => propext <| by
    simp only [tableParted, colourAt_image hf, IsPartedAnchor]
    refine and_congr_right fun _ => ?_
    have := partedList_image hf ((List.ofFn (innerPieces v.1.2)).map (colourAt P A T l v.1.1)) i j
    rwa [List.map_map] at this

/-- **Renamed pigments are joined alike.** -/
theorem tableJoined_image (i j : C) :
    tableJoined next P (A.map f) (fun c k => (T c k).image f) (f i) (f j) =
      tableJoined next P A T i j :=
  funext fun l => funext fun v => funext fun w => propext <| by
    have hp : ∀ (s t : Finset C) (a : C), PartedList [s.image f, t.image f, {f a}] (f i) (f j) ↔
        PartedList [s, t, {a}] i j := fun s t a => by
      simpa using partedList_image hf [s, t, {a}] i j
    simp only [tableJoined, IsJoinedAnchors, colourAt_image hf, List.getElem?_map, Option.mem_def,
      Option.map_eq_some_iff]
    constructor
    · rintro ⟨s, hs, _, ⟨a, ha, rfl⟩, t, ht, h, e⟩
      exact ⟨s, hs, a, ha, t, ht, (hp _ _ _).1 h, e⟩
    · rintro ⟨s, hs, a, ha, t, ht, h, e⟩
      exact ⟨s, hs, _, ⟨a, ha, rfl⟩, t, ht, (hp _ _ _).2 h, e⟩

variable {i j : C'} (h : i ∉ Set.range f ∨ j ∉ Set.range f)

include h

/-- Other pigments part at no anchor. -/
theorem not_tableParted_of_notMem (l : ℕ) (v : Anchor ι) :
    ¬ tableParted P (A.map f) (fun c k => (T c k).image f) i j l v := by
  rintro ⟨-, hp⟩
  simp only [colourAt_image hf] at hp
  rw [show (fun k => (colourAt P A T l v.1.1 k).image f) =
    Finset.image f ∘ colourAt P A T l v.1.1 from rfl, ← List.map_map] at hp
  obtain ⟨hi, hj⟩ := mem_range_of_partedList hp
  exact h.elim (· hi) (· hj)

/-- Other pigments are not joined. -/
theorem not_tableJoined_of_notMem (l : ℕ) (v w : Anchor ι) :
    ¬ tableJoined next P (A.map f) (fun c k => (T c k).image f) i j l v w := by
  rintro ⟨s, -, a, ha, t, -, hp, -⟩
  simp only [List.getElem?_map, Option.mem_def, Option.map_eq_some_iff] at ha
  obtain ⟨a₀, -, rfl⟩ := ha
  simp only [colourAt_image hf] at hp
  obtain ⟨hi, hj⟩ := mem_range_of_partedList (f := f)
    (l := [colourAt P A T l t.crossing t.piece, colourAt P A T (l + 1) t.crossing t.piece, {a₀}])
    (by simpa using hp)
  exact h.elim (· hi) (· hj)

end ChainStep

namespace SlabFoam

variable {ι : Type*} {A : ℕ → ℝ × ℝ → Prop} {B : ℕ → ℝ × ℝ → ℝ × ℝ → Prop} {L : ℕ}
  {node : ι → ℝ × ℝ} {retr : ℝ × ℝ → Option ι} {A' : ℕ → ι → Prop} {B' : ℕ → ι → ι → Prop}

/-- Joined ends of the contracted chain are joined in the planes. -/
theorem IsContraction.eqvGen_ends (hc : IsContraction A B (L + 1) node retr A' B') {v w : ι}
    {s t : Bool}
    (h : Relation.EqvGen (LevelArc A' B' (L + 1)) (v, endLevel L s) (w, endLevel L t)) :
    Relation.EqvGen (Relation.Map (LevelArc A B (L + 1)) (levelPoint L) (levelPoint L))
      (node v, bif s then 1 else 0) (node w, bif t then 1 else 0) := by
  obtain ⟨h₀, h₁, -⟩ := levelHeight_mem L
  convert eqvGen_image (levelPoint L) (hc.forward h) using 1
  · cases s <;> simp [levelPoint, endLevel, h₀, h₁]
  · cases t <;> simp [levelPoint, endLevel, h₀, h₁]

/-- A parted point that is not contracted is joined to itself in the other plane. -/
theorem IsContraction.eqvGen_through (hc : IsContraction A B (L + 1) node retr A' B') {p : ℝ × ℝ}
    (hp : retr p = none) (h : A 0 p) :
    Relation.EqvGen (Relation.Map (LevelArc A B (L + 1)) (levelPoint L) (levelPoint L))
      (p, 0) (p, 1) := by
  obtain ⟨h₀, h₁, -⟩ := levelHeight_mem L
  convert eqvGen_image (levelPoint L) (hc.eqvGen_vertical hp h _ le_rfl) using 1 <;>
    simp [levelPoint, h₀, h₁]

end SlabFoam

namespace DrawnDiagram

variable {D : DrawnDiagram} {ι : Type*} {c : ι → Fin D.numCrossings}
  {next : ι × Bool → ι × Bool} {inner : List (ι × Bool)}

/-- The inner points of another crossing are not contracted. -/
theorem anchorOf_node_of_notMem {d : Fin D.numCrossings} (hd : d ∉ Set.range c) {k : Fin 8}
    (hk : 4 ≤ k) : D.anchorOf c next inner (D.node d k) = none := by
  classical
  unfold anchorOf
  split_ifs with h₁ h₂
  · obtain ⟨v, hv⟩ := h₁
    exact absurd ⟨_, (D.inner_inj hk hv.symm).1.symm⟩ hd
  · obtain ⟨-, l, -, hp⟩ := h₂.choose_spec
    exact absurd hp.symm (D.inner_ne_end d hk _).2
  · rfl

end DrawnDiagram

end GlFoam
