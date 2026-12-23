/-
Resolving a trivalent vertex next to a foot.
-/
import Canon.Topology.Knot.FiniteType.JacobiDiagram

/-!
# Resolutions of a trivalent vertex next to a foot

A uni-trivalent graph with a univalent vertex at a point of `α` that is joined to a trivalent vertex
is resolved by removing this edge and the trivalent vertex, and putting the two free ends at two
points of `α`. This file removes half-edges from a graph and puts the free ends at points of `α`;
the resolutions are of this form. A resolution of a strict graph is strict and has its degree.

## Main definitions

* `UniTrivalentGraph.IsLeg`: a univalent half-edge whose other half is at a trivalent vertex.
* `UniTrivalentGraph.cut`: the graph left when half-edges are removed.

## Main results

* `UniTrivalentGraph.isSTUResolution_cut`: the graph with a leg and its trivalent vertex removed is
  a resolution.
* `UniTrivalentGraph.IsSTUResolution.isStrict`, `UniTrivalentGraph.IsSTUResolution.degree_eq`:
  resolutions keep strictness and degree.
-/

namespace UniTrivalentGraph

variable {α : Type*} (D : UniTrivalentGraph α)

/-- The map to the next half-edge at a vertex is injective. -/
theorem rot_injective : Function.Injective D.rot := fun x y h => by
  rw [← D.rot_rot_rot x, h, D.rot_rot_rot]

/-- The map to the other half of an edge is injective. -/
theorem pair_injective : Function.Injective D.pair := fun x y h => by
  rw [← D.pair_pair x, h, D.pair_pair]

variable {D} in
/-- The half-edge before `y` is the second one after it. -/
theorem eq_rot_rot {x y : D.HalfEdge} (h : D.rot x = y) : x = D.rot (D.rot y) := by
  rw [← h, D.rot_rot_rot]

/-- A half-edge `h₀` at a univalent vertex whose other half is at a trivalent vertex. -/
structure IsLeg (h₀ : D.HalfEdge) : Prop where
  rot_self : D.rot h₀ = h₀
  rot_pair_ne : D.rot (D.pair h₀) ≠ D.pair h₀

variable {D} {h₀ : D.HalfEdge}

namespace IsLeg

variable (h : D.IsLeg h₀)

include h

theorem rot_ne : D.rot (D.pair h₀) ≠ h₀ := fun e =>
  D.pair_ne h₀ (D.rot_injective (e.trans h.rot_self.symm))

theorem rot_rot_ne : D.rot (D.rot (D.pair h₀)) ≠ h₀ := fun e =>
  h.rot_ne (D.rot_injective (e.trans h.rot_self.symm))

theorem rot_rot_ne_pair : D.rot (D.rot (D.pair h₀)) ≠ D.pair h₀ := fun e =>
  h.rot_pair_ne ((congrArg D.rot e).symm.trans (D.rot_rot_rot _))

theorem rot_rot_ne_rot : D.rot (D.rot (D.pair h₀)) ≠ D.rot (D.pair h₀) := fun e =>
  h.rot_pair_ne (D.rot_injective e)

end IsLeg

section Cut

variable (D) (R : Finset D.HalfEdge) (g : D.HalfEdge → Option α)

/-- The half-edges of `R` can be removed from `D`, if the others are put at points of `α` as `g`
says. -/
structure IsCut : Prop where
  pair_mem : ∀ h ∈ R, D.pair h ∈ R
  rot_notMem : ∀ h ∉ R, g h = none → D.rot h ∉ R ∧ g (D.rot h) = none
  injective : ∀ h ∉ R, ∀ h' ∉ R, ∀ a, (g h).or (D.foot h) = some a →
    (g h').or (D.foot h') = some a → h = h'

variable {D R g}

/-- The graph `D` without the half-edges of `R`. The half-edges to which `g` gives points of `α`
become univalent vertices at these points. -/
def cut (hc : D.IsCut R g) : UniTrivalentGraph α where
  HalfEdge := {x // x ∉ R}
  pair x := ⟨D.pair x, fun h => x.2 (D.pair_pair x.1 ▸ hc.pair_mem _ h)⟩
  pair_pair x := Subtype.ext (D.pair_pair x)
  pair_ne x e := D.pair_ne x (congrArg Subtype.val e)
  rot x := if hx : g x = none then ⟨D.rot x, (hc.rot_notMem x x.2 hx).1⟩ else x
  rot_rot_rot x := by
    by_cases hx : g x = none
    · have h1 := hc.rot_notMem x x.2 hx
      have h2 := hc.rot_notMem _ h1.1 h1.2
      simp only [dif_pos hx, dif_pos h1.2, dif_pos h2.2]
      exact Subtype.ext (D.rot_rot_rot x)
    · simp only [dif_neg hx]
  foot x := (g x).or (D.foot x)
  rot_eq_of_foot x c hx := by
    by_cases h : g x = none
    · rw [h, Option.none_or] at hx
      rw [dif_pos h]
      exact Subtype.ext (D.rot_eq_of_foot x c hx)
    · exact dif_neg h
  foot_injective x y a hx hy := Subtype.ext (hc.injective x x.2 y y.2 a hx hy)

variable (hc : D.IsCut R g)

theorem cut_rot_of_eq_none {x : (cut hc).HalfEdge} (hx : g x.1 = none) :
    ((cut hc).rot x).1 = D.rot x.1 :=
  congrArg Subtype.val (dif_pos hx : (cut hc).rot x = _)

theorem cut_rot_of_ne_none {x : (cut hc).HalfEdge} (hx : g x.1 ≠ none) : (cut hc).rot x = x :=
  dif_neg hx

/-- Removing also a leg and its trivalent vertex gives a resolution. -/
theorem isSTUResolution_cut {h₀ : D.HalfEdge} (h0 : h₀ ∉ R) {R' : Finset D.HalfEdge}
    (hR : ∀ h, h ∈ R' ↔ h ∈ R ∨ h = h₀ ∨ h = D.pair h₀) {g' : D.HalfEdge → Option α}
    {hc' : D.IsCut R' g'} {a b : α} (hx : g (D.pair h₀) = none)
    (hb : g' (D.rot (D.pair h₀)) = some b) (ha : g' (D.rot (D.rot (D.pair h₀))) = some a)
    (hg : ∀ h ∉ R', h ≠ D.rot (D.pair h₀) → h ≠ D.rot (D.rot (D.pair h₀)) → g' h = g h) :
    (cut hc).IsSTUResolution (cut hc') ⟨h₀, h0⟩ a b := by
  have hR' {h : D.HalfEdge} (hh : h ∉ R') : h ∉ R := fun hr => hh ((hR h).2 (.inl hr))
  have h1 : ((cut hc).rot ((cut hc).pair ⟨h₀, h0⟩)).1 = D.rot (D.pair h₀) :=
    cut_rot_of_eq_none hc hx
  have h2 : ((cut hc).rot ((cut hc).rot ((cut hc).pair ⟨h₀, h0⟩))).1 =
      D.rot (D.rot (D.pair h₀)) := by
    rw [cut_rot_of_eq_none hc (h1 ▸ (hc.rot_notMem _ ((cut hc).pair ⟨h₀, h0⟩).2 hx).2), h1]
  refine ⟨fun t => ⟨t.1, hR' t.2⟩, fun x y h => Subtype.ext (congrArg Subtype.val h :),
    fun h => ⟨?_, fun hh => ?_⟩, fun t => ⟨rfl, ?_⟩⟩
  · rintro ⟨t, rfl⟩
    have := t.2
    rw [hR] at this
    exact ⟨fun e => this (.inr (.inl (congrArg Subtype.val e))),
      fun e => this (.inr (.inr (congrArg Subtype.val e)))⟩
  · refine ⟨⟨h.1, fun hh' => ?_⟩, rfl⟩
    rcases (hR _).1 hh' with h' | h' | h'
    · exact h.2 h'
    · exact hh.1 (Subtype.ext h')
    · exact hh.2 (Subtype.ext h')
  · split_ifs with c1 c2
    · have c1 : t.1 = _ := (congrArg Subtype.val c1).trans h1
      refine ⟨cut_rot_of_ne_none hc' (by simp [c1, hb]), ?_⟩
      change (g' t.1).or (D.foot t.1) = _
      rw [c1, hb]
      rfl
    · have c2 : t.1 = _ := (congrArg Subtype.val c2).trans h2
      refine ⟨cut_rot_of_ne_none hc' (by simp [c2, ha]), ?_⟩
      change (g' t.1).or (D.foot t.1) = _
      rw [c2, ha]
      rfl
    · have h3 := hg t.1 t.2 (fun e => c1 (Subtype.ext (e.trans h1.symm)))
        (fun e => c2 (Subtype.ext (e.trans h2.symm)))
      refine ⟨Subtype.ext ?_, congrArg (fun o => Option.or o (D.foot t.1)) h3⟩
      by_cases h4 : g t.1 = none
      · exact (cut_rot_of_eq_none hc (x := ⟨t.1, hR' t.2⟩) h4).trans
          (cut_rot_of_eq_none hc' (h3.trans h4)).symm
      · exact (congrArg Subtype.val (cut_rot_of_ne_none hc (x := ⟨t.1, hR' t.2⟩) h4)).trans
          (congrArg Subtype.val (cut_rot_of_ne_none hc' (h3.trans_ne h4))).symm

end Cut

/-- A strict graph with a trivalent vertex has a leg at one. -/
theorem IsStrict.exists_isLeg (hD : D.IsStrict) {w : D.HalfEdge} (hw : D.rot w ≠ w) :
    ∃ h, D.IsLeg h := by
  obtain ⟨y, hy, hp⟩ := hD.2 w
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hy
  have hy' := D.rot_eq_of_foot y a ha
  clear ha hy
  induction hp using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd hy' hw
  | @head x z hxz _ ih =>
    by_cases hz : D.rot z = z
    · rcases hxz with rfl | rfl
      · exact ⟨_, hz, by rwa [D.pair_pair]⟩
      · exact absurd (D.rot_injective hz) hw
    · exact ih hz

/-- Resolutions do not depend on the names of the half-edges. -/
theorem IsSTUResolution.of_equiv {D' T : UniTrivalentGraph α} {a b : α}
    (hT : D.IsSTUResolution T h₀ a b) (φ : D.HalfEdge ≃ D'.HalfEdge)
    (hφ : ∀ h, D'.pair (φ h) = φ (D.pair h) ∧ D'.rot (φ h) = φ (D.rot h) ∧
      D'.foot (φ h) = D.foot h) : D'.IsSTUResolution T (φ h₀) a b := by
  obtain ⟨e, he, hr, hc⟩ := hT
  refine ⟨φ ∘ e, φ.injective.comp he, fun h => ?_, fun t => ⟨?_, ?_⟩⟩
  · obtain ⟨h, rfl⟩ := φ.surjective h
    simp only [Function.comp_apply, φ.apply_eq_iff_eq, (hφ _).1, hr, ne_eq]
  · rw [Function.comp_apply, (hφ _).1, (hc t).1, Function.comp_apply]
  · simp only [Function.comp_apply, (hφ _).1, (hφ _).2.1, (hφ _).2.2, φ.apply_eq_iff_eq]
    exact (hc t).2

/-- Nothing is removed from a graph. -/
theorem isCut_empty : D.IsCut ∅ fun _ => none where
  pair_mem _ h := absurd h (Finset.notMem_empty _)
  rot_notMem _ _ _ := ⟨Finset.notMem_empty _, rfl⟩
  injective x _ y _ a hx hy := D.foot_injective x y a hx hy

/-- The graph from which nothing is removed is the graph, up to the names of the half-edges. -/
def cutEmptyEquiv : (cut D.isCut_empty).HalfEdge ≃ D.HalfEdge :=
  Equiv.subtypeUnivEquiv fun x => Finset.notMem_empty x

/-- Removing a leg and its trivalent vertex from a graph gives a resolution. -/
theorem isSTUResolution_cut_pair {g : D.HalfEdge → Option α} {hc : D.IsCut {h₀, D.pair h₀} g}
    {a b : α} (hb : g (D.rot (D.pair h₀)) = some b) (ha : g (D.rot (D.rot (D.pair h₀))) = some a)
    (hg : ∀ h, h ≠ D.rot (D.pair h₀) → h ≠ D.rot (D.rot (D.pair h₀)) → g h = none) :
    D.IsSTUResolution (cut hc) h₀ a b := by
  have h1 : (cut D.isCut_empty).IsSTUResolution (cut hc) ⟨h₀, Finset.notMem_empty _⟩ a b :=
    isSTUResolution_cut _ _ (fun x => by simp) rfl hb ha fun x _ => hg x
  exact h1.of_equiv cutEmptyEquiv fun x => ⟨rfl, rfl, rfl⟩

/-- A leg can be resolved at any two different points that are no feet of other half-edges. -/
theorem exists_isSTUResolution (h : D.IsLeg h₀) {a b : α} (hab : a ≠ b)
    (hf : ∀ x c, D.foot x = some c → x ≠ h₀ → c ≠ a ∧ c ≠ b) :
    ∃ T, D.IsSTUResolution T h₀ a b := by
  have hc : D.IsCut {h₀, D.pair h₀} fun x => if x = D.rot (D.pair h₀) then some b else
      if x = D.rot (D.rot (D.pair h₀)) then some a else none := by
    constructor
    · simp [or_imp, forall_and, D.pair_pair]
    · intro x hx hg
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx ⊢
      split_ifs at hg with h1 h2
      refine ⟨⟨fun e => hx.1 (D.rot_injective (e.trans h.rot_self.symm)),
        fun e => h2 (eq_rot_rot e)⟩, ?_⟩
      rw [if_neg fun e => hx.2 (D.rot_injective e), if_neg fun e => h1 (D.rot_injective e)]
    · intro x hx y hy c hcx hcy
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx hy
      have hx' := hf x c
      have hy' := hf y c
      split_ifs at hcx hcy <;> simp_all
      exact D.foot_injective x y c hcx hcy
  exact ⟨_, isSTUResolution_cut_pair (hc := hc) (if_pos rfl)
    ((if_neg h.rot_rot_ne_rot).trans (if_pos rfl)) fun x h1 h2 => by rw [if_neg h1, if_neg h2]⟩

section Count

variable {a b : α} {T : UniTrivalentGraph α} (hT : D.IsSTUResolution T h₀ a b)

include hT

/-- A resolution has two half-edges fewer than the graph. -/
theorem IsSTUResolution.card_halfEdge : Fintype.card T.HalfEdge + 2 = Fintype.card D.HalfEdge := by
  obtain ⟨e, he, hrange, -⟩ := hT
  have himg : Finset.univ.image e = Finset.univ \ {h₀, D.pair h₀} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    exact hrange x
  have h1 : (Finset.univ.image e).card = Fintype.card T.HalfEdge :=
    Finset.card_image_of_injective _ he
  have h2 : ({h₀, D.pair h₀} : Finset D.HalfEdge).card ≤ Fintype.card D.HalfEdge :=
    Finset.card_le_univ _
  rw [himg, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ] at h1
  rw [Finset.card_pair (D.pair_ne h₀).symm] at h1 h2
  omega

/-- A resolution has one univalent vertex more than the graph. -/
theorem IsSTUResolution.card_filter_rot_eq (h : D.IsLeg h₀) :
    (Finset.univ.filter fun t => T.rot t = t).card =
      (Finset.univ.filter fun x => D.rot x = x).card + 1 := by
  obtain ⟨e, he, hrange, hc⟩ := hT
  have hF : (Finset.univ.filter fun t => T.rot t = t).image e =
      (Finset.univ.filter fun x => D.rot x = x).erase h₀ ∪
        {D.rot (D.pair h₀), D.rot (D.rot (D.pair h₀))} := by
    ext y
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have h1 := (hc t).2
      split_ifs at h1 with c1 c2
      · exact .inr (.inl c1)
      · exact .inr (.inr c2)
      · exact .inl ⟨((hrange _).1 ⟨t, rfl⟩).1, by rw [h1.1, ht]⟩
    · intro hy
      have hy0 : y ≠ h₀ ∧ y ≠ D.pair h₀ := by
        rcases hy with ⟨hy0, hy⟩ | rfl | rfl
        · exact ⟨hy0, fun e => h.rot_pair_ne (e ▸ hy)⟩
        · exact ⟨h.rot_ne, h.rot_pair_ne⟩
        · exact ⟨h.rot_rot_ne, h.rot_rot_ne_pair⟩
      obtain ⟨t, rfl⟩ := (hrange y).2 hy0
      refine ⟨t, ?_, rfl⟩
      have h1 := (hc t).2
      split_ifs at h1 with c1 c2
      · exact h1.1
      · exact h1.1
      · exact he (h1.1.symm.trans (by tauto))
  rw [← Finset.card_image_of_injective _ he, hF, Finset.card_union_of_disjoint,
    Finset.card_erase_of_mem (by simp [h.rot_self]), Finset.card_pair h.rot_rot_ne_rot.symm]
  · have : 0 < (Finset.univ.filter fun x => D.rot x = x).card :=
      Finset.card_pos.2 ⟨h₀, by simp [h.rot_self]⟩
    omega
  · rw [Finset.disjoint_left]
    intro y hy hy'
    have hy := (Finset.mem_filter.1 (Finset.mem_erase.1 hy).2).2
    rcases Finset.mem_insert.1 hy' with rfl | hy'
    · exact h.rot_rot_ne_rot hy
    · rw [Finset.mem_singleton.1 hy', D.rot_rot_rot] at hy
      exact h.rot_rot_ne_pair hy.symm

/-- A resolution has the degree of the graph. -/
theorem IsSTUResolution.degree_eq (h : D.IsLeg h₀) : T.degree = D.degree := by
  have hsum (G : UniTrivalentGraph α) : Fintype.card G.HalfEdge =
      (Finset.univ.filter fun x => G.rot x = x).card +
        (Finset.univ.filter fun x => G.rot x ≠ x).card :=
    Finset.card_univ.symm.trans (Finset.card_filter_add_card_filter_not _).symm
  have h1 := hT.card_halfEdge
  have h2 := hT.card_filter_rot_eq h
  have h3 := hsum T
  have h4 := hsum D
  rw [degree, degree]
  omega

/-- A resolution of a strict graph is strict. -/
theorem IsSTUResolution.isStrict (hD : D.IsStrict) : T.IsStrict := by
  obtain ⟨e, he, hrange, hc⟩ := hT
  refine ⟨fun t ht hn => ?_, fun t => ?_⟩
  · have h1 := (hc t).2
    rw [hn] at h1
    split_ifs at h1 with c1 c2
    · exact h1.2
    · exact h1.2
    · exact hD.1 _ (h1.1.trans (congrArg e ht)) h1.2.symm
  · obtain ⟨y, hy, hty⟩ := hD.2 (e t)
    suffices key : ∀ x, Relation.ReflTransGen (fun a b => b = D.pair a ∨ b = D.rot a) x y →
        ∀ t, e t = x → ∃ t', T.foot t' ≠ none ∧
          Relation.ReflTransGen (fun a b => b = T.pair a ∨ b = T.rot a) t t' from key _ hty t rfl
    intro x hxy
    induction hxy using Relation.ReflTransGen.head_induction_on with
    | refl =>
      rintro t rfl
      refine ⟨t, fun hn => ?_, .refl⟩
      have h1 := (hc t).2
      rw [hn] at h1
      split_ifs at h1
      · exact h1.2
      · exact h1.2
      · exact hy h1.2.symm
    | head hxz _ ih =>
      rintro t rfl
      have h1 := (hc t).2
      rcases hxz with rfl | rfl
      · obtain ⟨t', ht', h2⟩ := ih _ (hc t).1.symm
        exact ⟨t', ht', .head (.inl rfl) h2⟩
      · split_ifs at h1
        · exact ⟨t, by simp [h1.2], .refl⟩
        · exact ⟨t, by simp [h1.2], .refl⟩
        · obtain ⟨t', ht', h2⟩ := ih _ h1.1.symm
          exact ⟨t', ht', .head (.inr rfl) h2⟩

end Count

end UniTrivalentGraph
