/-
Colours of the arcs in an alternating enhanced state, and numberings of the components of a
diagram.
-/
import Canon.Lemmas.Lee.Canonical
import Canon.Lemmas.Lee.AlternatingStates

/-!
# Colours of alternating enhanced states and numberings of the components

An enhanced state of a diagram `D` colours every arc of `D` by the label of the circle through
it.  For an alternating enhanced state (a canonical generator of Lee homology) the colour changes
across every crossing, along both strands, and the enhanced state is determined by its colours.
So two alternating enhanced states differ by a function that is constant along every component
of the link.

## Main definitions and results

* `KhovanovB.EnhancedState.colour x e`: the colour of the arc `e` in the enhanced state `x`.
* `Diagram.PD.IsNumbering D comp`: the function `comp` on the arcs of `D` numbers the components
  of the link: it is constant along every component, every number is used, and every function on
  the arcs that is constant along the components is a function of the number.
* `KhovanovB.altDiff hc x y`: the difference of two alternating enhanced states, as a function of
  the number of the component with values in `ZMod 2`.  These differences make the alternating
  enhanced states a torsor for the functions on the numbers (`KhovanovB.altDiff_add`,
  `KhovanovB.eq_of_altDiff_eq_zero`, `KhovanovB.exists_altDiff_eq`).
* `KhovanovB.ColourRel Corr x y`: the alternating enhanced states `x` and `y` of two diagrams give
  equal colours to the arcs that correspond under `Corr`.  Two related pairs differ exactly by
  functions that agree on the numbers of corresponding arcs (`KhovanovB.colourRel_iff_altDiff`).
-/

namespace Diagram.PD

variable (D : PD)

/-- The two ends of an arc give the same arc. -/
theorem edgeOf_edge (d : D.Dart) : D.edgeOf (D.edge d) = D.edgeOf d :=
  congrArg Sum.inl (Quotient.sound (Or.inr (D.edge_edge d).symm))

/-- The function `comp` on the arcs of `D` numbers the components of the link of `D`: it takes
the same value on the two arcs of a strand at every crossing, every number is the number of an
arc, and every function on the arcs with the same value on the two arcs of a strand at every
crossing is a function of the number. -/
structure IsNumbering {C : Type*} (comp : D.Edge → C) : Prop where
  /-- The two arcs of a strand at a crossing have the same number. -/
  opp : ∀ d : D.Dart, comp (D.edgeOf (D.opp d)) = comp (D.edgeOf d)
  /-- Every number is the number of an arc. -/
  surjective : Function.Surjective comp
  /-- A function that is constant along the strands is a function of the number. -/
  factors : ∀ g : D.Edge → ZMod 2, (∀ d, g (D.edgeOf (D.opp d)) = g (D.edgeOf d)) →
    ∃ ι : C → ZMod 2, ∀ e, g e = ι (comp e)

end Diagram.PD

namespace KhovanovB

open Diagram

variable {D : PD}

namespace EnhancedState

/-- The colour of the arc `e` in the enhanced state `x`: the label of the circle through `e`. -/
def colour (x : EnhancedState D) (e : D.Edge) : Bool :=
  x.label (D.circleOf x.state e)

/-- The colour of an arc is the label of the circle through its darts. -/
theorem colour_edgeOf (x : EnhancedState D) (d : D.Dart) :
    x.colour (D.edgeOf d) = x.label (D.dartCircle x.state d) :=
  rfl

/-- The colour of a component without crossings is its label. -/
theorem colour_inr (x : EnhancedState D) (i : Fin D.loops) :
    x.colour (Sum.inr i) = x.label (Sum.inr i) :=
  rfl

/-- In an alternating enhanced state the colour changes across every crossing, along both
strands. -/
theorem IsAlternating.colour_opp {x : EnhancedState D} (hx : x.IsAlternating) (d : D.Dart) :
    x.colour (D.edgeOf (D.opp d)) = !x.colour (D.edgeOf d) :=
  (D.alternatingEquiv ⟨EnhancedState.equivSigma D x, hx⟩).1.2.2 d

/-- An alternating enhanced state is determined by the colours of the arcs. -/
theorem IsAlternating.eq_of_colour_eq {x y : EnhancedState D} (hx : x.IsAlternating)
    (hy : y.IsAlternating) (h : ∀ e, x.colour e = y.colour e) : x = y := by
  have h1 := D.alternatingEquiv.injective (a₁ := ⟨EnhancedState.equivSigma D x, hx⟩)
    (a₂ := ⟨EnhancedState.equivSigma D y, hy⟩)
    (Prod.ext (Subtype.ext (funext fun d => h (D.edgeOf d))) (funext fun i => h (Sum.inr i)))
  exact (EnhancedState.equivSigma D).injective (congrArg Subtype.val h1)

/-- Every colouring of the arcs that changes across every crossing, along both strands, is the
colouring of an alternating enhanced state. -/
theorem exists_isAlternating_colour_eq (κ : D.Edge → Bool)
    (hκ : ∀ d, κ (D.edgeOf (D.opp d)) = !κ (D.edgeOf d)) :
    ∃ x : EnhancedState D, x.IsAlternating ∧ ∀ e, x.colour e = κ e := by
  obtain ⟨⟨p, hp⟩, hpe⟩ := D.alternatingEquiv.surjective
    (⟨fun d => κ (D.edgeOf d), fun d => congrArg κ (D.edgeOf_edge d), hκ⟩,
      fun i => κ (Sum.inr i))
  refine ⟨(EnhancedState.equivSigma D).symm p, hp, fun e => ?_⟩
  induction e using D.edge_cases with
  | dart d => exact congrFun (congrArg (fun z => z.1.1) hpe) d
  | loop i => exact congrFun (congrArg Prod.snd hpe) i

/-- The state of an alternating enhanced state is read off the colours of the arcs at every
crossing. -/
theorem IsAlternating.state_apply {x : EnhancedState D} (hx : x.IsAlternating)
    (k : D.Crossing) :
    x.state k = if x.colour (D.edgeOf (k, 1)) = x.colour (D.edgeOf (k, 0)) then D.isOver (k, 0)
      else !D.isOver (k, 0) :=
  PD.Alternating.state_eq_of_smooth D (s := x.state)
    (κ := fun d => x.label (D.dartCircle x.state d))
    (fun d => congrArg x.label (D.dartCircle_smooth x.state d)) k (hx.colour_opp (k, 1))

end EnhancedState

/-- A planar diagram has an alternating enhanced state. -/
theorem nonempty_isAlternating (h : D.IsPlanar) :
    Nonempty {x : EnhancedState D // x.IsAlternating} := by
  have h1 := h.card_alternating_states
  have h2 : 0 < Fintype.card {x : Σ s : D.State, D.Circle s → Bool //
      ∀ c, x.2 (D.circleOf x.1 (D.edgeOf (c, 0))) ≠ x.2 (D.circleOf x.1 (D.edgeOf (c, 2)))} := by
    rw [h1]
    exact Nat.pos_of_ne_zero (pow_ne_zero _ (by norm_num))
  obtain ⟨⟨p, hp⟩⟩ := Fintype.card_pos_iff.1 h2
  exact ⟨⟨(EnhancedState.equivSigma D).symm p, hp⟩⟩

/-! ### The difference of two alternating enhanced states -/

/-- Whether two enhanced states give different colours to an arc, as an element of `ZMod 2`. -/
def colourDiff (x y : EnhancedState D) (e : D.Edge) : ZMod 2 :=
  if x.colour e = y.colour e then 0 else 1

/-- Two alternating enhanced states differ in the same way on the two arcs of a strand at a
crossing. -/
theorem colourDiff_opp {x y : EnhancedState D} (hx : x.IsAlternating) (hy : y.IsAlternating)
    (d : D.Dart) : colourDiff x y (D.edgeOf (D.opp d)) = colourDiff x y (D.edgeOf d) := by
  unfold colourDiff
  rw [hx.colour_opp, hy.colour_opp]
  cases x.colour (D.edgeOf d) <;> cases y.colour (D.edgeOf d) <;> rfl

section Numbering

variable {C : Type*} {comp : D.Edge → C}

/-- The difference of two alternating enhanced states of a diagram whose components are
numbered by `comp`: the function of the number that is `1` on the components where the two
colourings differ. -/
noncomputable def altDiff (hc : D.IsNumbering comp)
    (x y : {x : EnhancedState D // x.IsAlternating}) : C → ZMod 2 :=
  Classical.choose (hc.factors (colourDiff x.1 y.1) (colourDiff_opp x.2 y.2))

/-- The difference of two alternating enhanced states at the number of an arc tells whether
they colour the arc differently. -/
theorem altDiff_comp (hc : D.IsNumbering comp) (x y : {x : EnhancedState D // x.IsAlternating})
    (e : D.Edge) : altDiff hc x y (comp e) = if x.1.colour e = y.1.colour e then 0 else 1 :=
  (Classical.choose_spec (hc.factors (colourDiff x.1 y.1) (colourDiff_opp x.2 y.2)) e).symm

/-- The differences of alternating enhanced states add up. -/
theorem altDiff_add (hc : D.IsNumbering comp) (x y z : {x : EnhancedState D // x.IsAlternating}) :
    altDiff hc x y + altDiff hc y z = altDiff hc x z := by
  funext i
  obtain ⟨e, rfl⟩ := hc.surjective i
  rw [Pi.add_apply, altDiff_comp, altDiff_comp, altDiff_comp]
  cases x.1.colour e <;> cases y.1.colour e <;> cases z.1.colour e <;> decide

/-- Two alternating enhanced states with difference zero are equal. -/
theorem eq_of_altDiff_eq_zero (hc : D.IsNumbering comp)
    {x y : {x : EnhancedState D // x.IsAlternating}} (h : altDiff hc x y = 0) : x = y := by
  refine Subtype.ext (x.2.eq_of_colour_eq y.2 fun e => ?_)
  have h1 := congrFun h (comp e)
  rw [altDiff_comp] at h1
  by_contra hne
  rw [if_neg hne] at h1
  exact one_ne_zero h1

/-- Every function of the number is the difference of a given alternating enhanced state and
another one: the colours of a set of components can be exchanged. -/
theorem exists_altDiff_eq (hc : D.IsNumbering comp)
    (x : {x : EnhancedState D // x.IsAlternating}) (ι : C → ZMod 2) :
    ∃ y : {x : EnhancedState D // x.IsAlternating}, altDiff hc x y = ι := by
  obtain ⟨y, hy, hye⟩ := EnhancedState.exists_isAlternating_colour_eq
    (fun e => if ι (comp e) = 0 then x.1.colour e else !x.1.colour e) (fun d => by
      show (if ι (comp (D.edgeOf (D.opp d))) = 0 then x.1.colour (D.edgeOf (D.opp d))
        else !x.1.colour (D.edgeOf (D.opp d))) =
        !(if ι (comp (D.edgeOf d)) = 0 then x.1.colour (D.edgeOf d)
          else !x.1.colour (D.edgeOf d))
      rw [hc.opp, x.2.colour_opp]
      by_cases h : ι (comp (D.edgeOf d)) = 0
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h])
  refine ⟨⟨y, hy⟩, ?_⟩
  funext i
  obtain ⟨e, rfl⟩ := hc.surjective i
  rw [altDiff_comp]
  show (if x.1.colour e = y.colour e then 0 else 1) = ι (comp e)
  rw [hye]
  have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h01 (ι (comp e)) with h | h
  · rw [h, if_pos rfl, if_pos rfl]
  · rw [h, if_neg one_ne_zero]
    cases x.1.colour e <;> rfl

end Numbering

/-! ### Alternating enhanced states of two diagrams with equal colours on corresponding arcs -/

section ColourRel

variable {D' : PD} {C C' : Type*} {comp : D.Edge → C} {comp' : D'.Edge → C'}

/-- The alternating enhanced states `x` of `D` and `y` of `D'` give the same colour to any two
arcs that correspond under `Corr`. -/
def ColourRel (Corr : D.Edge → D'.Edge → Prop) (x : {x : EnhancedState D // x.IsAlternating})
    (y : {y : EnhancedState D' // y.IsAlternating}) : Prop :=
  ∀ e e', Corr e e' → x.1.colour e = y.1.colour e'

/-- Given one pair of alternating enhanced states with equal colours on corresponding arcs,
another pair has equal colours on corresponding arcs exactly when the differences of the first
entries and of the second entries agree on the numbers of corresponding arcs. -/
theorem colourRel_iff_altDiff (hc : D.IsNumbering comp) (hc' : D'.IsNumbering comp')
    {Corr : D.Edge → D'.Edge → Prop} {x x' : {x : EnhancedState D // x.IsAlternating}}
    {y y' : {y : EnhancedState D' // y.IsAlternating}} (h : ColourRel Corr x y) :
    ColourRel Corr x' y' ↔ ∀ i j, (∃ e e', Corr e e' ∧ comp e = i ∧ comp' e' = j) →
      altDiff hc x x' i = altDiff hc' y y' j := by
  constructor
  · rintro h' i j ⟨e, e', hee, rfl, rfl⟩
    rw [altDiff_comp, altDiff_comp, h e e' hee, h' e e' hee]
  · intro h' e e' hee
    have h1 := h' _ _ ⟨e, e', hee, rfl, rfl⟩
    rw [altDiff_comp, altDiff_comp, h e e' hee] at h1
    revert h1
    cases y.1.colour e' <;> cases x'.1.colour e <;> cases y'.1.colour e' <;> decide

end ColourRel

end KhovanovB
