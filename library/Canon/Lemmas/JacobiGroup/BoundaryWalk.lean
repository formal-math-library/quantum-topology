/-
The boundary of the surface of a uni-trivalent graph on oriented circles.
-/
import Canon.Lemmas.JacobiGroup.CircleOrder
import Canon.Lemmas.JacobiGroup.Resolve

/-!
# The boundary of the surface of a graph on circles

A uni-trivalent graph whose feet lie on oriented circles gives a surface: a disc on each circle, a
disc at each trivalent vertex and a band along each edge. Its boundary runs through the half-edges.

## Main definitions

* `UniTrivalentGraph.IsNext`: the next foot on a circle.
* `UniTrivalentGraph.HasOneBoundary`: the boundary has one component.

## Main results

* `UniTrivalentGraph.isNext_of_continuous`: the next foot stays the next one while the feet move.
* `UniTrivalentGraph.not_hasOneBoundary_of_isNext_pair`: an isolated chord splits off a component.
-/

open Circle Function Relation Set

theorem Relation.eqvGen_of_map {X Y : Type*} {r : X → X → Prop} {q : Y → Y → Prop} {f : X → Y}
    (h : ∀ a b, r a b → EqvGen q (f a) (f b)) {a b : X} (hab : EqvGen r a b) :
    EqvGen q (f a) (f b) := by
  induction hab with
  | rel a b hab => exact h a b hab
  | refl a => exact .refl _
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- Two relations have one class or more together, if maps in both directions carry each relation to
the equivalence relation of the other one and are inverse up to it. -/
theorem Relation.forall_eqvGen_iff {X Y : Type*} {r : X → X → Prop} {q : Y → Y → Prop} {e : Y → X}
    {ρ : X → Y} (h1 : ∀ a b, r a b → EqvGen q (ρ a) (ρ b))
    (h2 : ∀ t t', q t t' → EqvGen r (e t) (e t')) (h3 : ∀ a, EqvGen r a (e (ρ a)))
    (h4 : ∀ t, ρ (e t) = t) : (∀ a b, EqvGen r a b) ↔ ∀ t t', EqvGen q t t' := by
  refine ⟨fun h t t' => ?_, fun h a b => ?_⟩
  · rw [← h4 t, ← h4 t']
    exact eqvGen_of_map h1 (h _ _)
  · exact (h3 a).trans _ _ _ ((eqvGen_of_map h2 (h _ _)).trans _ _ _ (h3 b).symm)

namespace UniTrivalentGraph

variable {α K : Type*} {D : UniTrivalentGraph α} {p : α → K × Circle} {h h' k k' : D.HalfEdge}

section Next

variable (D p) in
/-- The foot `h'` is the next one after the foot `h` on its circle. -/
def IsNext (h h' : D.HalfEdge) : Prop :=
  ∃ a b, D.foot h = some a ∧ D.foot h' = some b ∧ (p b).1 = (p a).1 ∧
    ∀ k c, D.foot k = some c → (p c).1 = (p a).1 →
      angleDiff (p c).2 (p a).2 ≤ angleDiff (p b).2 (p a).2

theorem IsNext.right_unique (hp : Injective p) (hk : D.IsNext p h k) (hk' : D.IsNext p h k') :
    k = k' := by
  obtain ⟨a, b, ha, hb, hab, hmax⟩ := hk
  obtain ⟨a', b', ha', hb', hab', hmax'⟩ := hk'
  obtain rfl : a = a' := Option.some_injective _ (ha.symm.trans ha')
  obtain rfl : b = b' := hp (Prod.ext (hab.trans hab'.symm)
    (angleDiff_left_injective ((hmax' k b hb hab).antisymm (hmax k' b' hb' hab'))))
  exact D.foot_injective _ _ _ hb hb'

theorem IsNext.left_unique (hp : Injective p) (hk : D.IsNext p h k) (hk' : D.IsNext p h' k) :
    h = h' := by
  obtain ⟨a, b, ha, hb, hab, hmax⟩ := hk
  obtain ⟨a', b', ha', hb', hab', hmax'⟩ := hk'
  obtain rfl : b = b' := Option.some_injective _ (hb.symm.trans hb')
  have h1 := hmax h' a' ha' (hab'.symm.trans hab)
  have h2 := hmax' h a ha (hab.symm.trans hab')
  suffices h3 : (p a).2 = (p a').2 from
    D.foot_injective _ _ _ ha ((hp (Prod.ext (hab.symm.trans hab') h3)) ▸ ha')
  by_contra hne
  have h3 := angleDiff_pos hne
  have h4 := angleDiff_pos (Ne.symm hne)
  have hba : (p b).2 ≠ (p a).2 := fun e => by
    rw [e, angleDiff_self] at h1
    exact h4.not_ge h1
  have hba' : (p b).2 ≠ (p a').2 := fun e => by
    rw [e, angleDiff_self] at h2
    exact h3.not_ge h2
  have h5 := angleDiff_add_of_le (x := (p a).2) (y := (p b).2) (z := (p a').2) (by
    linarith [angleDiff_add_angleDiff hne, angleDiff_add_angleDiff hba])
  have h6 := angleDiff_add_of_le (x := (p a').2) (y := (p b).2) (z := (p a).2) (by
    linarith [angleDiff_add_angleDiff hne, angleDiff_add_angleDiff hba'])
  linarith [angleDiff_add_angleDiff hne, angleDiff_add_angleDiff hba,
    angleDiff_add_angleDiff hba', Real.pi_pos]

/-- While the feet move along their circles without meeting, the next foot stays the next one. -/
theorem isNext_of_continuous {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {G : X → α → K × Circle} (hG : ∀ a, Continuous fun t => (G t a).2)
    (hG' : ∀ s t a, (G s a).1 = (G t a).1) (hinj : ∀ t, Injective (G t)) {s t : X}
    (hn : D.IsNext (G s) h h') : D.IsNext (G t) h h' := by
  obtain ⟨a, b, ha, hb, hab, hmax⟩ := hn
  have hne {c d : α} (hcd : (G s c).1 = (G s d).1) (h : c ≠ d) (r : X) : (G r c).2 ≠ (G r d).2 :=
    fun e => h (hinj r (Prod.ext ((hG' r s c).trans (hcd.trans (hG' s r d))) e))
  refine ⟨a, b, ha, hb, (hG' t s b).trans (hab.trans (hG' s t a)), fun k c hk hc => ?_⟩
  have hc' : (G s c).1 = (G s a).1 := (hG' s t c).trans (hc.trans (hG' t s a))
  by_cases hca : c = a
  · rw [hca, angleDiff_self]
    exact angleDiff_nonneg _ _
  by_cases hcb : c = b
  · rw [hcb]
  have hba : b ≠ a := by
    rintro rfl
    have h1 := hmax k c hk hc'
    rw [angleDiff_self] at h1
    exact (angleDiff_pos (hne hc' hca s)).not_ge h1
  exact angleDiff_le_angleDiff_of_forall_ne (hG c) (hG b) (hG a) (hne (hc'.trans hab.symm) hcb)
    (hne hc' hca) (hne hab hba) (hmax k c hk hc')

end Next

section Turn

variable (D) in
/-- The next half-edge at a vertex, in the cyclic order there or, for `s = true`, against it. -/
def turn (s : Bool) (h : D.HalfEdge) : D.HalfEdge := if s then D.rot (D.rot h) else D.rot h

theorem turn_turn_turn (s : Bool) (h : D.HalfEdge) : D.turn s (D.turn s (D.turn s h)) = h := by
  cases s <;> simp [turn, D.rot_rot_rot]

theorem turn_injective (s : Bool) : Injective (D.turn s) := fun h k hk => by
  rw [← turn_turn_turn s h, hk, turn_turn_turn]

theorem turn_of_rot_eq {s : Bool} (hh : D.rot h = h) : D.turn s h = h := by
  cases s <;> simp [turn, hh]

theorem rot_turn_eq_iff {s : Bool} : D.rot (D.turn s h) = D.turn s h ↔ D.rot h = h := by
  cases s
  · exact D.rot_injective.eq_iff
  · exact D.rot_injective.eq_iff.trans D.rot_injective.eq_iff

end Turn

section Boundary

variable {ε : D.HalfEdge → Bool}

variable (D p) in
/-- A step along the boundary of the surface of `D`, from the band of one half-edge to the next. The
disc at a trivalent vertex is turned over where `ε` is true. -/
def Step (ε : D.HalfEdge → Bool) (h h' : D.HalfEdge) : Prop :=
  D.IsNext p (D.pair h) h' ∨ D.rot (D.pair h) ≠ D.pair h ∧ h' = D.turn (ε (D.pair h)) (D.pair h)

variable (D p) in
/-- The surface of `D` has one boundary component. -/
def HasOneBoundary (ε : D.HalfEdge → Bool) : Prop :=
  ∀ h h', EqvGen (D.Step p ε) h h'

/-- An isolated chord splits a component off the boundary. -/
theorem not_hasOneBoundary_of_isNext_pair (hp : Injective p) (h : D.IsNext p k (D.pair k)) :
    ¬ D.HasOneBoundary p ε := by
  intro hB
  obtain ⟨a, b, ha, hb, -⟩ := id h
  have hk := D.rot_eq_of_foot _ _ ha
  have hk' := D.rot_eq_of_foot _ _ hb
  have key {x y : D.HalfEdge} (hxy : D.Step p ε x y) : x = D.pair k ↔ y = D.pair k := by
    constructor
    · rintro rfl
      rw [Step, D.pair_pair] at hxy
      exact hxy.elim (fun hxy => hxy.right_unique hp h) fun hxy => absurd hk hxy.1
    · rintro rfl
      rcases hxy with hxy | ⟨hx, hxy⟩
      · rw [h.left_unique hp hxy, D.pair_pair]
      · exact absurd (rot_turn_eq_iff.1 (hxy ▸ hk')) hx
  have key' {x y : D.HalfEdge} (hxy : EqvGen (D.Step p ε) x y) : x = D.pair k ↔ y = D.pair k := by
    induction hxy with
    | rel _ _ hxy => exact key hxy
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact D.pair_ne k ((key' (hB (D.pair k) k)).1 rfl).symm

end Boundary

end UniTrivalentGraph
