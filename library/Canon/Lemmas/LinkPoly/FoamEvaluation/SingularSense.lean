/-
The sense of the singular curves of a coloured gl(3) foam without its facets of thickness three.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.ThickFacetSign

/-!
# The sense of the singular curves

Without its facets of thickness three, a closed foam of thickness at most three has singular curves
along which two facets of thickness one meet one of thickness two.  A colouring by three pigments
goes around each of them in one of the two cyclic orders: the sides where it goes in the positive
order fill up whole curves.

## Main definitions

* `GlFoam.Foam.IsSingularSide`: the thick sides of the singular curves.
* `GlFoam.Foam.SingularClass`: the singular curves.

## Main result

* `GlFoam.Colouring.positiveTripleCount_eq_card`: the number of the positive curves.
-/

namespace GlFoam

open Triangulation Foam

variable {α : Type} [DecidableEq α] {F : Foam α}

/-- The side `s` is the thick side of a binding of two facets of thickness one and one of thickness
two. -/
def Foam.IsSingularSide (F : Foam α) (s : F.Side) : Prop :=
  IsThick F.vertex F.prev s ∧ F.thickness (F.facet s.1) = 2

namespace Colouring

variable {c : Colouring 3 F} {s s' : F.Side}

theorem isSingularSide_iff : F.IsSingularSide s ↔
    IsThick F.vertex F.prev s ∧ (c.pigments s.1).card = 2 := by
  unfold IsSingularSide pigments
  rw [c.2.1]

/-- At most one singular side starts at a vertex, and at most one ends there. -/
theorem eq_of_dartPoint_eq (c : Colouring 3 F) (hF : F.IsClosed) (hs : F.IsSingularSide s)
    (hs' : F.IsSingularSide s') (b : Bool)
    (h : dartPoint F.vertex (s', b) = dartPoint F.vertex (s, b)) : s = s' := by
  rw [c.isSingularSide_iff] at hs hs'
  by_contra hne
  exact (c.card_pigments_eq_two_iff hF hs.1 hs'.1 hne b h).1 hs.2 hs'.2

/-- A positive singular side is followed by one. -/
theorem IsPositiveTriple.exists_next (hF : F.IsClosed) (h : c.IsPositiveTriple s) :
    ∃ s', c.IsPositiveTriple s' ∧ head F.vertex s' = tail F.vertex s := by
  obtain ⟨⟨a, ha⟩, h2⟩ := h
  have succ : ∀ {a} {s : F.Side}, c.IsCyclicSide a s →
      ∃ s', c.IsCyclicSide a s' ∧ head F.vertex s' = tail F.vertex s := fun {a s} ha => by
    have h := isCyclicSide_iff.1 ha
    obtain ⟨s', hs', he⟩ := (c.circlesLocal hF a (a + 1)).step s h.1
    exact ⟨s', isCyclicSide_iff.2 ⟨hs', ((c.circlesLocal hF a (a + 1)).positive s s' h.1 hs' he).1
      h.2⟩, he⟩
  obtain ⟨s', hs', he⟩ := succ ha
  by_cases h2' : (c.pigments s'.1).card = 2
  · exact ⟨s', ⟨⟨a, hs'⟩, h2'⟩, he⟩
  · obtain ⟨r, b, hne, hr, hre⟩ := ha.exists_other hF hs' he fun h => h2' (h.2 h2)
    obtain ⟨r', hr', he'⟩ := succ hr
    exact ⟨r', ⟨⟨b, hr'⟩, (ha.card_eq_two_iff_of_tail_eq hF hs' hr hr' hne.symm hre he
      (he'.trans hre)).2.2 h2⟩, he'.trans hre⟩

/-- Successive singular sides are positive together. -/
theorem isPositiveTriple_iff_of_head_eq (hF : F.IsClosed) (hs : F.IsSingularSide s)
    (hs' : F.IsSingularSide s') (he : head F.vertex s' = tail F.vertex s) :
    c.IsPositiveTriple s ↔ c.IsPositiveTriple s' := by
  have sing : ∀ {r : F.Side}, c.IsPositiveTriple r → F.IsSingularSide r := fun h =>
    c.isSingularSide_iff.2 ⟨h.1.choose_spec.1, h.2⟩
  choose f hf hfe using fun x : {s // c.IsPositiveTriple s} => x.2.exists_next hF
  constructor
  · intro h
    have := c.eq_of_dartPoint_eq hF hs' (sing (hf ⟨s, h⟩)) false
      (by simpa [dartPoint] using (hfe ⟨s, h⟩).trans he.symm)
    exact this ▸ hf ⟨s, h⟩
  · intro h
    let g : {s // c.IsPositiveTriple s} → {s // c.IsPositiveTriple s} := fun x => ⟨f x, hf x⟩
    have hg : Function.Injective g := fun x y e => Subtype.ext
      (c.eq_of_dartPoint_eq hF (sing x.2) (sing y.2) true (by
        have := congrArg (fun z => head F.vertex z.1) e
        simpa [dartPoint, g, hfe] using this.symm))
    obtain ⟨x, hx⟩ := Finite.surjective_of_injective hg ⟨s', h⟩
    have := c.eq_of_dartPoint_eq hF hs (sing x.2) true (by
      have h1 := hfe x
      rw [show f x = s' from congrArg Subtype.val hx, he] at h1
      simpa [dartPoint] using h1.symm)
    exact this ▸ x.2

/-- A property that related elements share has as many classes as there are classes of the whole
relation with an element of that property. -/
theorem _root_.GlFoam.card_quot_subtype {X : Type*} {R : X → X → Prop} {P : X → Prop}
    (h : ∀ x y, R x y → (P x ↔ P y)) : Nat.card (Quot fun x y : {x // P x} => R x y) =
      Nat.card {C : Quot R // ∃ x, Quot.mk R x = C ∧ P x} := by
  have key : ∀ {x y}, Relation.EqvGen R x y → (P x ↔ P y) ∧ ∀ (hx : P x) (hy : P y),
      Relation.EqvGen (fun x y : {x // P x} => R x y) ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y hxy
    induction hxy with
    | rel x y hr => exact ⟨h x y hr, fun _ _ => .rel _ _ hr⟩
    | refl x => exact ⟨Iff.rfl, fun _ _ => .refl _⟩
    | symm x y _ ih => exact ⟨ih.1.symm, fun hx hy => (ih.2 hy hx).symm _ _⟩
    | trans x y z _ _ ih1 ih2 =>
      exact ⟨ih1.1.trans ih2.1, fun hx hz =>
        (ih1.2 hx (ih1.1.1 hx)).trans _ _ _ (ih2.2 (ih1.1.1 hx) hz)⟩
  refine Nat.card_eq_of_bijective
    (Quot.lift (fun x : {x // P x} => ⟨Quot.mk R x.1, x.1, rfl, x.2⟩)
      fun x y hr => Subtype.ext (Quot.sound hr)) ⟨?_, ?_⟩
  · intro a b
    refine Quot.induction_on₂ a b fun x y hxy => ?_
    exact Quot.eqvGen_sound ((key (Quot.eqvGen_exact (congrArg Subtype.val hxy))).2 x.2 y.2)
  · rintro ⟨-, x, rfl, hx⟩
    exact ⟨Quot.mk _ ⟨x, hx⟩, rfl⟩

variable (F) in
/-- The singular curves of the foam without its facets of thickness three. -/
def _root_.GlFoam.Foam.SingularClass : Type :=
  Quot fun x y : {s // F.IsSingularSide s} => ∃ v, v ∈ edge F.vertex x.1 ∧ v ∈ edge F.vertex y.1

/-- Singular sides with a common end are positive together. -/
theorem isPositiveTriple_iff_of_mem_edge (hF : F.IsClosed) (hs : F.IsSingularSide s)
    (hs' : F.IsSingularSide s') {v : α} (hv : v ∈ edge F.vertex s) (hv' : v ∈ edge F.vertex s') :
    c.IsPositiveTriple s ↔ c.IsPositiveTriple s' := by
  rcases Sym2.mem_iff.1 hv with rfl | rfl <;> rcases Sym2.mem_iff.1 hv' with h | h
  · rw [c.eq_of_dartPoint_eq hF hs hs' true (by simpa [dartPoint] using h.symm)]
  · exact isPositiveTriple_iff_of_head_eq hF hs hs' h.symm
  · exact (isPositiveTriple_iff_of_head_eq hF hs' hs h).symm
  · rw [c.eq_of_dartPoint_eq hF hs hs' false (by simpa [dartPoint] using h.symm)]

/-- The positive singular curves. -/
theorem positiveTripleCount_eq_card (c : Colouring 3 F) (hF : F.IsClosed) :
    c.positiveTripleCount =
      Nat.card {C : F.SingularClass // ∃ x, Quot.mk _ x = C ∧ c.IsPositiveTriple x.1} := by
  have h := card_quot_subtype
    (R := fun x y : {s // F.IsSingularSide s} => ∃ v, v ∈ edge F.vertex x.1 ∧ v ∈ edge F.vertex y.1)
    (P := fun x => c.IsPositiveTriple x.1)
    fun x y ⟨v, hx, hy⟩ => isPositiveTriple_iff_of_mem_edge hF x.2 y.2 hx hy
  refine Eq.trans (Nat.card_congr (Quot.congr ?_ ?_)) h
  · exact (Equiv.subtypeSubtypeEquivSubtype fun {s} hs =>
      c.isSingularSide_iff.2 ⟨hs.1.choose_spec.1, hs.2⟩).symm
  · exact fun x y => Iff.rfl

end Colouring

end GlFoam
