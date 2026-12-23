import Canon.Lemmas.FurtherProofs.ClosedPositivity.Regions
import Canon.Lemmas.FurtherProofs.ClosedPositivity.RelationComplex
import Mathlib.Algebra.BigOperators.Finprod

/-!
# The classes of the circles and the degree of a labelled state

The circles of the smoothings of two curves on a closed surface have free homotopy classes.
`CircleClasses e u I` collects what is used about them; the trivial class is `none`. The function
`u` gives the Euler characteristics of the faces.

The degree of a labelled state is the number of its trivial circles with label `true` minus the
number of those with label `false`. The differential of this file, `K.Step`, is the part of the
Khovanov differential that raises the degree by one.
-/

namespace FurtherProofs.ClosedPositivity

open StateCircles

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- The classes of the circles of all smoothings of the diagram with edges `e`; trivial circles have
the class `none`. -/
structure CircleClasses (e : C × ZMod 4 → C × ZMod 4) (u : C × ZMod 4 → ℤ) (I : Type*) where
  /-- The class of the circle through a dart. -/
  cls : (C → Bool) → C × ZMod 4 → Option I
  cls_edge : ∀ s d, cls s (e d) = cls s d
  cls_arc : ∀ s d, cls s (arc s d) = cls s d
  /-- A circle away from a crossing keeps its class when the smoothing of the crossing changes. -/
  cls_update : ∀ s c b d, ¬ circle e s d (c, 0) → ¬ circle e s d (c, 2) →
    cls (Function.update s c b) d = cls s d
  /-- If a trivial circle merges with another one, then the new circle has the class of that one. -/
  cls_merge : ∀ s c i, ¬ circle e s (c, i) (c, i + 2) → cls s (c, i) = none →
    cls (Function.update s c (!s c)) (c, i + 2) = cls s (c, i + 2)
  /-- If two circles merge into a trivial one, then they have the same class. -/
  cls_eq_cls : ∀ s c, ¬ circle e s (c, 0) (c, 2) → cls (Function.update s c (!s c)) (c, 0) = none →
    cls s (c, 0) = cls s (c, 2)
  /-- The boundary of a disc is trivial. -/
  cls_disc : ∀ s d, chips e u (fun c => some (s c)) d = -2 → cls s d = none
  /-- If there is a trivial circle, then one of the regions is a disc. -/
  exists_disc : ∀ s d, cls s d = none → ∃ d', chips e u (fun c => some (s c)) d' = -2

/-- The sum over all circles of the labelled state `x` of the values of `g` at one dart of each. -/
noncomputable def LabelledState.circleSum {e : C × ZMod 4 → C × ZMod 4} (x : LabelledState e)
    (g : C × ZMod 4 → ℤ) : ℤ :=
  ∑ᶠ q : Quotient (circle e x.state), g q.out

/-- The sign of a label: `1` for the generator `true`, `-1` for the unit `false`. -/
def labelSign (b : Bool) : ℤ := if b then 1 else -1

variable {e : C × ZMod 4 → C × ZMod 4} {u : C × ZMod 4 → ℤ} {I : Type*}

/-- The class is constant on circles. -/
theorem CircleClasses.cls_eq (K : CircleClasses e u I) {s : C → Bool} {d d' : C × ZMod 4}
    (h : circle e s d d') : K.cls s d = K.cls s d' := by
  refine Setoid.eqvGen_le (s := Setoid.ker (K.cls s)) ?_ h
  rintro a b (rfl | rfl)
  · exact (K.cls_edge s a).symm
  · exact (K.cls_arc s a).symm

open Classical in
/-- The degree of a labelled state: the number of its trivial circles with label `true` minus the
number of its trivial circles with label `false`. -/
noncomputable def CircleClasses.degree (K : CircleClasses e u I) (x : LabelledState e) : ℤ :=
  x.circleSum fun d => if K.cls x.state d = none then labelSign (x.label d) else 0

/-- The part of the Khovanov differential that raises the degree by one. -/
def CircleClasses.Step (K : CircleClasses e u I) (x y : LabelledState e) : Prop :=
  (∃ c, ClosedPositivity.Step c x y) ∧ K.degree y = K.degree x + 1

/-- The labelled states that agree with the partial state `p` where it has a value. -/
def extending (e : C × ZMod 4 → C × ZMod 4) (p : C → Option Bool) : Set (LabelledState e) :=
  {x | ∀ c b, p c = some b → x.state c = b}

noncomputable instance : Fintype (LabelledState e) := Fintype.ofFinite _

omit [Fintype C] in
/-- If a crossing without a value gets one, then the labelled states with this smoothing are
left. -/
theorem mem_extending_update {p : C → Option Bool} {c : C} (hc : p c = none) {b : Bool}
    {x : LabelledState e} :
    x ∈ extending e (Function.update p c (some b)) ↔ x ∈ extending e p ∧ x.state c = b := by
  constructor
  · refine fun h => ⟨fun c' b' hb => h c' b' ?_, h c b (Function.update_self _ _ _)⟩
    rw [Function.update_of_ne, hb]
    rintro rfl
    simp [hc] at hb
  · rintro ⟨h, hb⟩ c' b' hb'
    by_cases hcc : c' = c
    · subst hcc
      rw [Function.update_self, Option.some.injEq] at hb'
      rw [hb, hb']
    · rw [Function.update_of_ne hcc] at hb'
      exact h c' b' hb'

omit [Fintype C] in
/-- Two labelled states that extend `p` can only differ at crossings where `p` has no value. -/
theorem eq_none_of_state_eq_update {p : C → Option Bool} {x y : LabelledState e}
    (hx : x ∈ extending e p) (hy : y ∈ extending e p) {c : C} (hc : x.state c = true)
    (h : y.state = Function.update x.state c false) : p c = none := by
  by_contra hp
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hp
  have h1 := hx c b hb
  have h2 := hy c b hb
  rw [h, Function.update_self] at h2
  rw [← h2, hc] at h1
  exact Bool.noConfusion h1

/-- The differential changes a smoothing from `true` to `false` only. -/
theorem CircleClasses.Step.state_eq_true {K : CircleClasses e u I} {x y : LabelledState e}
    (h : K.Step x y) {c : C} (hc : y.state c = true) : x.state c = true := by
  obtain ⟨⟨c', -, hy, -⟩, -⟩ := h
  by_cases hcc : c = c'
  · rw [hy, hcc, Function.update_self] at hc
    exact absurd hc (by simp)
  · rwa [hy, Function.update_of_ne hcc] at hc

/-- The labelled states that extend a partial state span a subquotient. -/
theorem CircleClasses.squareZeroOn_extending {K : CircleClasses e u I}
    (h : SquareZeroOn K.Step Set.univ) (p : C → Option Bool) :
    SquareZeroOn K.Step (extending e p) := by
  refine h.mono (Set.subset_univ _) fun x hx y _ z hz hxy hyz c b hb => ?_
  cases b with
  | false =>
    by_contra hy
    have := hxy.state_eq_true (by simpa using hy)
    rw [hx c _ hb] at this
    exact Bool.noConfusion this
  | true => exact hyz.state_eq_true (hz c _ hb)

end FurtherProofs.ClosedPositivity
