import Canon.Lemmas.Diagram.CheckerState
import Canon.Lemmas.Diagram.CircleCard
import Canon.Lemmas.Graph.FortuinKasteleyn
import Canon.LinkPoly.Jones
import Mathlib.Tactic.LinearCombination

/-!
# The Jones state sum of a planar code as a Potts sum on its Tait graph

Let `χ` be a checkerboard colouring of the darts of a code `D : Diagram.PD` and `t` its state
(`Diagram.PD.checkerState`).  The circles of `t` are the vertices of the Tait graph of the code,
the crossings are its edges, and a state with `c` circles that differs from `t` at the set `T`
of crossings has `c + v = |T| + 2 k(T)` (`Diagram.PD.numCircles_checkerFlip`).  With
`δ = -x - x⁻¹` the Jones state sum at `x` is therefore a sum over the sets of edges of the
Tait graph of `(δ ^ 2) ^ k(T)` times a product of weights, for every planar code, alternating
or not.  When `δ ^ 2` is a natural number `q`, the Fortuin-Kasteleyn identity turns this sum into
a sum over the colourings of the vertices by `q` colours, the Potts sum of the Tait graph; when
`δ = 0` only the spanning trees remain.

The vertices are named by any labelling of the darts that is constant exactly on the circles of
`t` (`Diagram.PD.IsCircleLabel`): the class of a dart, or the least dart of its circle, so that
the edge of a crossing `c` joins the labels of its darts `(c, 0)` and `(c, 2)`.

## Main statements

* `Diagram.PD.IsCircleLabel.natCard_quotient_add`: the components of the graph on the labels.
* `LinkPoly.pow_mul_jonesAt_eq_sum_finset`: the Jones state sum as a sum over the sets of edges
  of the Tait graph.
* `LinkPoly.pow_mul_jonesAt_eq_sum_colouring`: for `δ ^ 2 = q`, the Jones state sum as a sum over
  the colourings of the labels by `q` colours, with the weight `-x ^ 2` or `-x⁻¹ ^ 2` on the
  edges whose ends have the same colour.
* `LinkPoly.jonesAt_eq_sum_trees`: for `x ^ 2 = -1`, the Jones state sum as a signed count of the
  spanning trees of the Tait graph.
-/

open Function

namespace StateCircles

/-- **Components under an injective map of the vertices.**  Let `ι : A → V` be an injective map
of finite sets and `ρ` a relation on `A`.  The graph on `V` with an edge from `ι p` to `ι q` for
all `ρ p q` has the components of the graph of `ρ` on `A` and one more for every point outside
the image of `ι`. -/
theorem natCard_quotient_eqvGen_map_add {A V : Type*} [Finite A] [Finite V] (ι : A → V)
    (hι : Injective ι) (ρ : A → A → Prop) :
    Nat.card (Quotient (Relation.EqvGen.setoid fun u w : V =>
        ∃ p q, ρ p q ∧ u = ι p ∧ w = ι q)) + Nat.card A =
      Nat.card (Quotient (Relation.EqvGen.setoid ρ)) + Nat.card V := by
  classical
  set SV := Relation.EqvGen.setoid fun u w : V => ∃ p q, ρ p q ∧ u = ι p ∧ w = ι q
  set SA := Relation.EqvGen.setoid ρ
  -- the classes on `V` are the classes on `A` and the points outside the image
  let f : V → Quotient SA ⊕ {v : V // v ∉ Set.range ι} := fun v =>
    if h : v ∈ Set.range ι then Sum.inl (Quotient.mk SA h.choose) else Sum.inr ⟨v, h⟩
  have hfι : ∀ p, f (ι p) = Sum.inl (Quotient.mk SA p) := by
    intro p
    have h : ι p ∈ Set.range ι := ⟨p, rfl⟩
    simp only [f, dif_pos h]
    rw [hι h.choose_spec]
  have hf : ∀ u w, SV u w → f u = f w := by
    intro u w huw
    induction huw with
    | rel u w h =>
      obtain ⟨p, q, hpq, rfl, rfl⟩ := h
      rw [hfι, hfι]
      exact congrArg Sum.inl (Quotient.sound (Relation.EqvGen.rel _ _ hpq))
    | refl u => rfl
    | symm u w _ ih => exact ih.symm
    | trans u w z _ _ ih1 ih2 => exact ih1.trans ih2
  have hmap : ∀ p q, SA p q → SV (ι p) (ι q) := by
    intro p q hpq
    induction hpq with
    | rel p q h => exact Relation.EqvGen.rel _ _ ⟨p, q, h, rfl, rfl⟩
    | refl p => exact SV.refl' _
    | symm p q _ ih => exact SV.symm' ih
    | trans p q z _ _ ih1 ih2 => exact SV.trans' ih1 ih2
  let F : Quotient SV → Quotient SA ⊕ {v : V // v ∉ Set.range ι} := Quotient.lift f hf
  have hF : Bijective F := by
    constructor
    · intro a b
      induction a using Quotient.inductionOn with
      | _ u =>
      induction b using Quotient.inductionOn with
      | _ w =>
      intro h
      have h' : f u = f w := h
      by_cases hu : u ∈ Set.range ι
      · by_cases hw : w ∈ Set.range ι
        · obtain ⟨p, rfl⟩ := hu
          obtain ⟨q, rfl⟩ := hw
          rw [hfι, hfι] at h'
          exact Quotient.sound (hmap p q (Quotient.exact (Sum.inl.inj h')))
        · obtain ⟨p, rfl⟩ := hu
          rw [hfι] at h'
          simp only [f, dif_neg hw] at h'
          exact absurd h' (by simp)
      · by_cases hw : w ∈ Set.range ι
        · obtain ⟨q, rfl⟩ := hw
          rw [hfι] at h'
          simp only [f, dif_neg hu] at h'
          exact absurd h' (by simp)
        · simp only [f, dif_neg hu, dif_neg hw] at h'
          have := Sum.inr.inj h'
          rw [Subtype.mk.injEq] at this
          rw [this]
    · rintro (q | ⟨v, hv⟩)
      · induction q using Quotient.inductionOn with
        | _ p => exact ⟨Quotient.mk SV (ι p), hfι p⟩
      · refine ⟨Quotient.mk SV v, ?_⟩
        change f v = _
        simp only [f, dif_neg hv]
  have h1 := Nat.card_eq_of_bijective F hF
  rw [Nat.card_sum] at h1
  have h2 : Nat.card {v : V // v ∉ Set.range ι} + Nat.card A = Nat.card V := by
    have e : A ≃ {v : V // v ∈ Set.range ι} := Equiv.ofInjective ι hι
    rw [Nat.card_congr e]
    have := Nat.card_congr (Equiv.sumCompl fun v : V => v ∈ Set.range ι)
    rw [Nat.card_sum] at this
    omega
  omega

end StateCircles

namespace Diagram

namespace PD

open StateCircles

variable {D : PD} {V : Type*}

/-- A map `r` on the darts of a code labels the circles of the state `t` when two darts have the
same label exactly if they lie on one circle of `t`.  The classes of the darts are such labels,
and so are the least darts of the circles. -/
def IsCircleLabel (D : PD) (t : D.State) (r : D.Dart → V) : Prop :=
  ∀ d d', r d = r d' ↔ StateCircles.circleSetoid D.edge (D.smooth t) d d'

/-- The smoothing of a state followed by the smoothing of the complementary state passes to the
opposite dart. -/
theorem smooth_not_smooth (D : PD) (t : D.State) (d : D.Dart) :
    D.smooth (D.compState t) (D.smooth t d) = D.opp d := by
  have h : ∀ (b s : Bool) (i : ZMod 4),
      (if (decide ((if (decide (i = 1 ∨ i = 3) == b) = s then i + 1 else i - 1) = 1 ∨
            (if (decide (i = 1 ∨ i = 3) == b) = s then i + 1 else i - 1) = 3) == b) = !s
        then (if (decide (i = 1 ∨ i = 3) == b) = s then i + 1 else i - 1) + 1
        else (if (decide (i = 1 ∨ i = 3) == b) = s then i + 1 else i - 1) - 1) = i + 2 := by
    decide
  obtain ⟨c, i⟩ := d
  rw [smooth_apply, smooth_apply]
  exact Prod.ext rfl (h (D.oddOver c) (t c) i)

namespace IsCircleLabel

variable {t : D.State} {r : D.Dart → V}

/-- The two darts joined by a smoothing arc of the state carry the same label. -/
theorem apply_smooth (hr : D.IsCircleLabel t r) (d : D.Dart) : r (D.smooth t d) = r d :=
  (hr _ _).2 (Setoid.symm' _ (circleSetoid_apply_right D.edge (D.smooth t) d))

/-- The circle through the dart `2` of a crossing is the circle through the dart that the
complementary smoothing joins to the dart `0`. -/
theorem apply_smooth_not_zero (hr : D.IsCircleLabel t r) (c : D.Crossing) :
    r (D.smooth (D.compState t) (c, 0)) = r (c, 2) := by
  have h := D.smooth_not_smooth (D.compState t) (c, 0)
  rw [D.compState_compState] at h
  rw [← hr.apply_smooth (D.smooth (D.compState t) (c, 0)), h]
  rfl

/-- The labels of a dart and of the dart joined to it by the complementary smoothing are the
labels of the darts `0` and `2` of their crossing, in one of the two orders. -/
theorem apply_smooth_not (hr : D.IsCircleLabel t r) (c : D.Crossing) (i : ZMod 4) :
    (r (c, i) = r (c, 0) ∧ r (D.smooth (D.compState t) (c, i)) = r (c, 2)) ∨
      (r (c, i) = r (c, 2) ∧ r (D.smooth (D.compState t) (c, i)) = r (c, 0)) := by
  have hP := D.isSmoothingPair_not t
  have h0 := hr.apply_smooth_not_zero c
  have h2 : D.smooth (D.compState t) (D.smooth t (c, 0)) = (c, 2) :=
    D.smooth_not_smooth t (c, 0)
  rcases hP.fibre (c, 0) (c, i) rfl with h | h | h | h
  · rw [h]
    exact Or.inl ⟨rfl, h0⟩
  · rw [h, hP.a_a]
    exact Or.inr ⟨h0, rfl⟩
  · rw [h, hr.apply_smooth, h2]
    exact Or.inl ⟨rfl, rfl⟩
  · rw [h, hP.a_a, hr.apply_smooth, h2]
    exact Or.inr ⟨rfl, rfl⟩

/-- **The Tait graph on the labels.**  Let `r` label the circles of a state `t` by the elements
of a finite set `V`, and let `T` be a set of crossings.  The graph on `V` with an edge from the
label of the dart `0` to the label of the dart `2` of every crossing of `T` has the components of
the graph on the circles of `t` with the crossings of `T` as edges, and one more for every
element of `V` that is not a label. -/
theorem natCard_quotient_add [Finite V] (hr : D.IsCircleLabel t r) (T : Finset D.Crossing) :
    Nat.card (Quotient (Relation.EqvGen.setoid fun u w : V =>
        ∃ c ∈ T, u = r (c, 0) ∧ w = r (c, 2))) + StateCircles.numCircles D.edge (D.smooth t) =
      StateCircles.numComponentsB D.edge (D.smooth (D.compState t)) (D.smooth t)
        (Prod.fst : D.Dart → D.Crossing) T + Nat.card V := by
  let ι : Quotient (StateCircles.circleSetoid D.edge (D.smooth t)) → V :=
    Quotient.lift r fun d d' h => (hr d d').2 h
  have hι : Injective ι := by
    intro p q
    induction p using Quotient.inductionOn with
    | _ d =>
    induction q using Quotient.inductionOn with
    | _ d' => exact fun h => Quotient.sound ((hr d d').1 h)
  have key := natCard_quotient_eqvGen_map_add ι hι fun p q => ∃ d : D.Dart,
    d.1 ∈ T ∧ p = Quotient.mk'' d ∧ q = Quotient.mk'' (D.smooth (D.compState t) d)
  -- the edges between the labels of the darts `0` and `2` generate the same components
  have hS : (Relation.EqvGen.setoid fun u w : V => ∃ p q, (∃ d : D.Dart,
        d.1 ∈ T ∧ p = Quotient.mk'' d ∧ q = Quotient.mk'' (D.smooth (D.compState t) d)) ∧
        u = ι p ∧ w = ι q) =
      Relation.EqvGen.setoid fun u w : V => ∃ c ∈ T, u = r (c, 0) ∧ w = r (c, 2) := by
    apply le_antisymm
    · refine Setoid.eqvGen_le ?_
      rintro u w ⟨p, q, ⟨⟨c, i⟩, hd, rfl, rfl⟩, rfl, rfl⟩
      rcases hr.apply_smooth_not c i with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Relation.EqvGen.rel _ _ ⟨c, hd, e1, e2⟩
      · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨c, hd, e2, e1⟩)
    · refine Setoid.eqvGen_le ?_
      rintro u w ⟨c, hc, rfl, rfl⟩
      exact Relation.EqvGen.rel _ _ ⟨Quotient.mk'' (c, 0),
        Quotient.mk'' (D.smooth (D.compState t) (c, 0)), ⟨(c, 0), hc, rfl, rfl⟩, rfl,
        (hr.apply_smooth_not_zero c).symm⟩
  rw [hS] at key
  exact key

/-- A set of labels of the circles of a state has at least as many elements as the state has
circles through crossings. -/
theorem numCircles_le_card [Fintype V] (hr : D.IsCircleLabel t r) :
    StateCircles.numCircles D.edge (D.smooth t) ≤ Fintype.card V := by
  rw [← Nat.card_eq_fintype_card]
  refine Nat.card_le_card_of_injective (Quotient.lift r fun d d' h => (hr d d').2 h) ?_
  intro p q
  induction p using Quotient.inductionOn with
  | _ d =>
  induction q using Quotient.inductionOn with
  | _ d' => exact fun h => Quotient.sound ((hr d d').1 h)

/-- A labelling of the circles of a state that takes every value has as many values as the state
has circles through crossings. -/
theorem card_eq [Fintype V] (hr : D.IsCircleLabel t r) (hs : Surjective r) :
    Fintype.card V = StateCircles.numCircles D.edge (D.smooth t) := by
  rw [← Nat.card_eq_fintype_card]
  refine (Nat.card_eq_of_bijective (Quotient.lift r fun d d' h => (hr d d').2 h) ⟨?_, ?_⟩).symm
  · intro p q
    induction p using Quotient.inductionOn with
    | _ d =>
    induction q using Quotient.inductionOn with
    | _ d' => exact fun h => Quotient.sound ((hr d d').1 h)
  · intro v
    obtain ⟨d, rfl⟩ := hs v
    exact ⟨Quotient.mk _ d, rfl⟩

end IsCircleLabel

end PD

end Diagram

namespace LinkPoly

open Diagram

variable {R : Type*} [CommRing R]

/-- The power of `x` in the term of the Jones state sum of the state that differs from the state
of a colouring at the crossings of `T`: each crossing of `T` contributes the factor `x⁻¹` if the
state of the colouring has the `B`-smoothing there, and `x` otherwise. -/
theorem pow_card_filter_checkerFlip (D : PD) (χ : D.Dart → Bool) (x : Rˣ)
    (T : Finset D.Crossing) :
    (x : R) ^ (Finset.univ.filter fun c => D.checkerFlip χ T c = true).card =
      (x : R) ^ (Finset.univ.filter fun c => D.checkerState χ c = true).card *
        ∏ c ∈ T, if D.checkerState χ c = true then ((x⁻¹ : Rˣ) : R) else (x : R) := by
  have hx : ∀ s : D.State, (x : R) ^ (Finset.univ.filter fun c => s c = true).card =
      ∏ c, if s c = true then (x : R) else 1 := fun s => by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  rw [hx, hx, ← Fintype.prod_ite_mem T, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ => ?_
  by_cases hcT : c ∈ T <;> cases hs : D.checkerState χ c <;> simp [PD.checkerFlip, hcT, hs]

/-- **The Jones state sum on the Tait graph.**  Let `χ` be a checkerboard colouring of a code with
at least one component, `t` its state, with `v` circles through crossings, and `δ = -x - x⁻¹`.
Then `δ ^ (v + 1)` times the value at `x` of the Jones polynomial is the monomial
`(-1) ^ n * x ^ (p - 2 m) * δ ^ l * x ^ |t|`, with `l` the number of components without
crossings, times the sum over the sets `T` of crossings of `(δ ^ 2) ^ k(T) * ∏ c ∈ T, δ * y c`:
here `k(T)` counts the components of the graph on the circles of `t` with edge set `T`, and the
weight `y c` is `x⁻¹` at the crossings where `t` has the `B`-smoothing and `x` at the others. -/
theorem pow_mul_jonesAt_eq_sum_finset (D : PD) (o : D.Orientation) (hD : 0 < D.numComponentsB)
    {χ : D.Dart → Bool} (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d) (h2 : ∀ d, χ (D.edge d) = !χ d)
    (x : Rˣ) :
    (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^
        (StateCircles.numCircles D.edge (D.smooth (D.checkerState χ)) + 1) * jonesAt x D o =
      (-1) ^ D.numCrossings * (x : R) ^ (Finset.univ.filter fun c => D.sign o c = 1).card *
        ((x⁻¹ : Rˣ) : R) ^ (2 * (Finset.univ.filter fun c => D.sign o c = -1).card) *
        ((-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ D.loops *
          ((x : R) ^ (Finset.univ.filter fun c => D.checkerState χ c = true).card *
            ∑ T : Finset D.Crossing,
              ((-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ 2) ^
                StateCircles.numComponentsB D.edge (D.smooth (D.compState (D.checkerState χ)))
                  (D.smooth (D.checkerState χ)) (Prod.fst : D.Dart → D.Crossing) T *
              ∏ c ∈ T, ((-(x : R) - ((x⁻¹ : Rˣ) : R)) *
                if D.checkerState χ c = true then ((x⁻¹ : Rˣ) : R) else (x : R)))) := by
  unfold jonesAt
  set δ : R := -(x : R) - ((x⁻¹ : Rˣ) : R) with hδ
  have key : ∀ T : Finset D.Crossing,
      δ ^ (StateCircles.numCircles D.edge (D.smooth (D.checkerState χ)) + 1) *
        ((x : R) ^ (Finset.univ.filter fun c => D.checkerFlip χ T c = true).card *
          δ ^ (D.numCircles (D.checkerFlip χ T) - 1)) =
      δ ^ D.loops * ((x : R) ^ (Finset.univ.filter fun c => D.checkerState χ c = true).card *
        ((δ ^ 2) ^ StateCircles.numComponentsB D.edge (D.smooth (D.compState (D.checkerState χ)))
            (D.smooth (D.checkerState χ)) (Prod.fst : D.Dart → D.Crossing) T *
          ∏ c ∈ T, (δ * if D.checkerState χ c = true then ((x⁻¹ : Rˣ) : R) else (x : R)))) := by
    intro T
    have hc := D.numCircles_checkerFlip h1 h2 T
    have hpos := D.one_le_numCircles hD (D.checkerFlip χ T)
    have ev := D.numCircles_eq (D.checkerState χ)
    have e2 : δ ^ (StateCircles.numCircles D.edge (D.smooth (D.checkerState χ)) + 1) *
        δ ^ (D.numCircles (D.checkerFlip χ T) - 1) =
        δ ^ D.loops * (δ ^ T.card * (δ ^ 2) ^ StateCircles.numComponentsB D.edge
          (D.smooth (D.compState (D.checkerState χ))) (D.smooth (D.checkerState χ))
          (Prod.fst : D.Dart → D.Crossing) T) := by
      rw [← pow_add, ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      omega
    rw [Finset.prod_mul_distrib, Finset.prod_const, pow_card_filter_checkerFlip]
    linear_combination ((x : R) ^ (Finset.univ.filter fun c => D.checkerState χ c = true).card *
      ∏ c ∈ T, if D.checkerState χ c = true then ((x⁻¹ : Rˣ) : R) else (x : R)) * e2
  have hsum : δ ^ (StateCircles.numCircles D.edge (D.smooth (D.checkerState χ)) + 1) *
      ∑ s : D.State, (x : R) ^ (Finset.univ.filter fun c => s c = true).card *
        δ ^ (D.numCircles s - 1) =
      δ ^ D.loops * ((x : R) ^ (Finset.univ.filter fun c => D.checkerState χ c = true).card *
        ∑ T : Finset D.Crossing,
          (δ ^ 2) ^ StateCircles.numComponentsB D.edge (D.smooth (D.compState (D.checkerState χ)))
            (D.smooth (D.checkerState χ)) (Prod.fst : D.Dart → D.Crossing) T *
          ∏ c ∈ T, (δ * if D.checkerState χ c = true then ((x⁻¹ : Rˣ) : R) else (x : R))) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Fintype.sum_equiv (D.checkerEquiv χ) _ _ fun s => ?_
    rw [← key, show D.checkerFlip χ (D.checkerEquiv χ s) = s from (D.checkerEquiv χ).left_inv s]
  rw [mul_left_comm, hsum]

/-- **The Jones state sum as a Potts sum.**  Let `χ` be a checkerboard colouring of a code with at
least one component, `t` its state, with `v` circles through crossings, and let `r` label the
circles of `t` by elements of a finite set `V`.  Suppose that `δ = -x - x⁻¹` has `δ ^ 2 = q`,
the number of elements of a finite set `C` of colours.  Then `q ^ (|V| - v) * δ ^ (v + 1)` times
the value at `x` of the Jones polynomial is `(-1) ^ n * x ^ (p - 2 m) * δ ^ l * x ^ |t|` times
the sum over the colourings `σ : V → C` of the product over the crossings `c` of `w c` when the
labels of the darts `0` and `2` of `c` have the same colour and of `1` otherwise; the weight
`w c` is `-x⁻¹ ^ 2` at the crossings where `t` has the `B`-smoothing and `-x ^ 2` at the others.
The elements of `V` that are not labels are free in the sum, whence the power of `q`. -/
theorem pow_mul_jonesAt_eq_sum_colouring (D : PD) (o : D.Orientation) (hD : 0 < D.numComponentsB)
    {χ : D.Dart → Bool} (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d) (h2 : ∀ d, χ (D.edge d) = !χ d)
    (x : Rˣ) {C : Type*} [Fintype C] [DecidableEq C]
    (hq : (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ 2 = (Fintype.card C : R))
    {V : Type*} [Fintype V] [DecidableEq V] {r : D.Dart → V}
    (hr : D.IsCircleLabel (D.checkerState χ) r) :
    (Fintype.card C : R) ^
          (Fintype.card V - StateCircles.numCircles D.edge (D.smooth (D.checkerState χ))) *
        (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^
          (StateCircles.numCircles D.edge (D.smooth (D.checkerState χ)) + 1) * jonesAt x D o =
      (-1) ^ D.numCrossings * (x : R) ^ (Finset.univ.filter fun c => D.sign o c = 1).card *
        ((x⁻¹ : Rˣ) : R) ^ (2 * (Finset.univ.filter fun c => D.sign o c = -1).card) *
        ((-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ D.loops *
          ((x : R) ^ (Finset.univ.filter fun c => D.checkerState χ c = true).card *
            ∑ σ : V → C, ∏ c : D.Crossing, if σ (r (c, 0)) = σ (r (c, 2)) then
              (if D.checkerState χ c = true then -((x⁻¹ : Rˣ) : R) ^ 2 else -(x : R) ^ 2)
            else 1)) := by
  rw [mul_assoc, pow_mul_jonesAt_eq_sum_finset D o hD h1 h2 x]
  set δ : R := -(x : R) - ((x⁻¹ : Rˣ) : R) with hδ
  have hxx : (x : R) * ((x⁻¹ : Rˣ) : R) = 1 := x.mul_inv
  have FK := FortuinKasteleyn.sum_prod_add_eq_sum_finset_of_ends (C := C)
    (fun c : D.Crossing => r (c, 0)) (fun c => r (c, 2)) (fun _ => (1 : R))
    (fun c => δ * if D.checkerState χ c = true then ((x⁻¹ : Rˣ) : R) else (x : R))
  have hpt : ∀ (σ : V → C) (c : D.Crossing),
      (1 + if σ (r (c, 0)) = σ (r (c, 2)) then
        δ * (if D.checkerState χ c = true then ((x⁻¹ : Rˣ) : R) else (x : R)) else 0) =
      if σ (r (c, 0)) = σ (r (c, 2)) then
        (if D.checkerState χ c = true then -((x⁻¹ : Rˣ) : R) ^ 2 else -(x : R) ^ 2) else 1 := by
    intro σ c
    split_ifs
    · rw [hδ]
      linear_combination -hxx
    · rw [hδ]
      linear_combination -hxx
    · rw [add_zero]
  have hk : ∀ T : Finset D.Crossing, (Fintype.card C : R) ^
        (Fintype.card V - StateCircles.numCircles D.edge (D.smooth (D.checkerState χ))) *
      (δ ^ 2) ^ StateCircles.numComponentsB D.edge (D.smooth (D.compState (D.checkerState χ)))
        (D.smooth (D.checkerState χ)) (Prod.fst : D.Dart → D.Crossing) T =
      (Fintype.card C : R) ^ Nat.card (Quotient (Relation.EqvGen.setoid fun a b : V =>
        ∃ c ∈ T, a = r (c, 0) ∧ b = r (c, 2))) := by
    intro T
    have e := hr.natCard_quotient_add T
    rw [Nat.card_eq_fintype_card (α := V)] at e
    have hle := hr.numCircles_le_card
    rw [hq, ← pow_add]
    congr 1
    omega
  have hmain : (Fintype.card C : R) ^
        (Fintype.card V - StateCircles.numCircles D.edge (D.smooth (D.checkerState χ))) *
      ∑ T : Finset D.Crossing,
        (δ ^ 2) ^ StateCircles.numComponentsB D.edge (D.smooth (D.compState (D.checkerState χ)))
          (D.smooth (D.checkerState χ)) (Prod.fst : D.Dart → D.Crossing) T *
        ∏ c ∈ T, (δ * if D.checkerState χ c = true then ((x⁻¹ : Rˣ) : R) else (x : R)) =
      ∑ σ : V → C, ∏ c : D.Crossing, if σ (r (c, 0)) = σ (r (c, 2)) then
        (if D.checkerState χ c = true then -((x⁻¹ : Rˣ) : R) ^ 2 else -(x : R) ^ 2)
      else 1 := by
    rw [← Finset.sum_congr rfl fun σ _ => Finset.prod_congr rfl fun c _ => hpt σ c, FK,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.prod_const_one, mul_one, ← mul_assoc, hk T]
  linear_combination ((-1) ^ D.numCrossings *
    (x : R) ^ (Finset.univ.filter fun c => D.sign o c = 1).card *
    ((x⁻¹ : Rˣ) : R) ^ (2 * (Finset.univ.filter fun c => D.sign o c = -1).card) *
    δ ^ D.loops *
    (x : R) ^ (Finset.univ.filter fun c => D.checkerState χ c = true).card) * hmain

open Classical in
/-- **The Jones state sum at `δ = 0` on the trees of the Tait graph.**  Let `χ` be a checkerboard
colouring of a code with at least one component and no component without crossings, `t` its
state, and let `r` label the circles of `t` by the elements of a finite set `V`, every element
being a label.  If `x ^ 2 = -1`, only the states with one circle count in the Jones state sum,
and the value at `x` of the Jones polynomial is `(-1) ^ n * x ^ (p - 2 m) * x ^ |t|` times the
sum of `x ^ |T| * ∏ c ∈ T, ε c` over the sets `T` of crossings with `|T| + 2 k(T) = |V| + 1`:
here `k(T)` counts the components of the graph on `V` with an edge from the label of the dart `0`
to the label of the dart `2` of every crossing of `T`, so that these sets are the spanning trees
of the graph, and `ε c` is `-1` at the crossings where `t` has the `B`-smoothing and `1` at the
others. -/
theorem jonesAt_eq_sum_trees (D : PD) (o : D.Orientation) (hD : 0 < D.numComponentsB)
    (hl : D.loops = 0) {χ : D.Dart → Bool} (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) (x : Rˣ) (hx : (x : R) ^ 2 = -1)
    {V : Type*} [Fintype V] {r : D.Dart → V}
    (hr : D.IsCircleLabel (D.checkerState χ) r) (hs : Surjective r) :
    jonesAt x D o =
      (-1) ^ D.numCrossings * (x : R) ^ (Finset.univ.filter fun c => D.sign o c = 1).card *
        ((x⁻¹ : Rˣ) : R) ^ (2 * (Finset.univ.filter fun c => D.sign o c = -1).card) *
        ((x : R) ^ (Finset.univ.filter fun c => D.checkerState χ c = true).card *
          ∑ T ∈ Finset.univ.filter fun T : Finset D.Crossing =>
              T.card + 2 * Nat.card (Quotient (Relation.EqvGen.setoid fun a b : V =>
                ∃ c ∈ T, a = r (c, 0) ∧ b = r (c, 2))) = Fintype.card V + 1,
            (x : R) ^ T.card * ∏ c ∈ T, if D.checkerState χ c = true then (-1 : R) else 1) := by
  have hinv : ((x⁻¹ : Rˣ) : R) = -(x : R) :=
    Units.inv_eq_of_mul_eq_one_right (by linear_combination -hx)
  have hδ : -(x : R) - ((x⁻¹ : Rˣ) : R) = 0 := by
    rw [hinv]
    ring
  have key : ∀ T : Finset D.Crossing,
      (x : R) ^ (Finset.univ.filter fun c => D.checkerFlip χ T c = true).card *
        (0 : R) ^ (D.numCircles (D.checkerFlip χ T) - 1) =
      if T.card + 2 * Nat.card (Quotient (Relation.EqvGen.setoid fun a b : V =>
          ∃ c ∈ T, a = r (c, 0) ∧ b = r (c, 2))) = Fintype.card V + 1 then
        (x : R) ^ (Finset.univ.filter fun c => D.checkerState χ c = true).card *
          ((x : R) ^ T.card * ∏ c ∈ T, if D.checkerState χ c = true then (-1 : R) else 1)
      else 0 := by
    intro T
    have hc := D.numCircles_checkerFlip h1 h2 T
    have hpos := D.one_le_numCircles hD (D.checkerFlip χ T)
    have ev := D.numCircles_eq (D.checkerState χ)
    have e := hr.natCard_quotient_add T
    rw [Nat.card_eq_fintype_card (α := V)] at e
    have hV := hr.card_eq hs
    have hiff : T.card + 2 * Nat.card (Quotient (Relation.EqvGen.setoid fun a b : V =>
        ∃ c ∈ T, a = r (c, 0) ∧ b = r (c, 2))) = Fintype.card V + 1 ↔
        D.numCircles (D.checkerFlip χ T) = 1 := by
      omega
    by_cases h : D.numCircles (D.checkerFlip χ T) = 1
    · rw [if_pos (hiff.2 h), h, pow_zero, mul_one, pow_card_filter_checkerFlip,
        show (x : R) ^ T.card = ∏ _c ∈ T, (x : R) from (Finset.prod_const _).symm,
        ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun c _ => ?_
      split_ifs
      · rw [hinv, mul_neg_one]
      · rw [mul_one]
    · rw [if_neg (mt hiff.1 h), zero_pow (by omega), mul_zero]
  have hsum : ∑ s : D.State, (x : R) ^ (Finset.univ.filter fun c => s c = true).card *
        (0 : R) ^ (D.numCircles s - 1) =
      (x : R) ^ (Finset.univ.filter fun c => D.checkerState χ c = true).card *
        ∑ T ∈ Finset.univ.filter fun T : Finset D.Crossing =>
            T.card + 2 * Nat.card (Quotient (Relation.EqvGen.setoid fun a b : V =>
              ∃ c ∈ T, a = r (c, 0) ∧ b = r (c, 2))) = Fintype.card V + 1,
          (x : R) ^ T.card * ∏ c ∈ T, if D.checkerState χ c = true then (-1 : R) else 1 := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Fintype.sum_equiv (D.checkerEquiv χ) _ _ fun s => ?_
    rw [← key, show D.checkerFlip χ (D.checkerEquiv χ s) = s from (D.checkerEquiv χ).left_inv s]
  unfold jonesAt
  rw [hδ, hsum]

end LinkPoly
