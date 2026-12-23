/-
The value of an unoriented link diagram computed by changing its crossings towards a layered
diagram: definitions, and the relation at every crossing.
-/
import Canon.LinkPoly.Kauffman
import Canon.Lemmas.Diagram.ResolveCommute
import Canon.Lemmas.Diagram.Component
import Canon.Lemmas.Diagram.Orientable
import Canon.Lemmas.Diagram.SkeinWrithe
import Canon.Lemmas.Diagram.SkeinTriples
import Canon.Lemmas.Diagram.PlanarResolve
import Canon.Lemmas.Diagram.PlanarCrossings

/-!
# Changing the crossings of an unoriented diagram towards a layered diagram

This file starts the construction of Kauffman's invariant of regular isotopy, and of its
Dubrovnik form, on the planar codes.  Both satisfy a relation
`Λ(D₊) - κ Λ(D₋) = z (Λ(D₀) - κ Λ(D∞))` with `κ * κ = 1` (`κ = -1` for Kauffman's invariant,
`κ = 1` for the Dubrovnik form), and the construction is made once for such a `κ`.

A *target* of a diagram `D` says, for every crossing, which of its two strands should lie on
top.  Changing one after the other the crossings at which `D` differs from the target, and
adding at each change the two terms of the relation, in which the smoothed diagrams are
evaluated by a given function `Q`, ends at the diagram that agrees with the target, which gets
the value `a ^ w * d ^ (c - 1)`, where `w` is the sum of the signs of the crossings of a
component with itself and `c` is the number of components.  The result is
`LinkPoly.KauffmanDescent.descent`.

The targets that describe a trivial link come from the *stackings*
(`LinkPoly.KauffmanDescent.IsStacking`): a stacking gives a height to every passage of a strand
through a crossing, so that the components lie in disjoint layers and, along every component,
the height has one local minimum.  The strand with the smaller height is to lie on top.

Feeding the computation with its own values on the diagrams with one crossing less, for a chosen
stacking of every diagram, defines `LinkPoly.KauffmanDescent.value`.

## Main statements

* `LinkPoly.KauffmanDescent.descent_skein`: if `Q` satisfies the relation on the planar diagrams
  with one crossing less, the value computed towards any target satisfies the relation at every
  crossing.
* `LinkPoly.KauffmanDescent.writhe_eq_selfWrithe_of_standard`: in a planar diagram that agrees
  with the target of a stacking, the writhe is the sum of the signs of the crossings of a
  component with itself.
* `LinkPoly.KauffmanDescent.Good`: the properties of the values of the planar diagrams with at
  most `n` crossings, which are proved by induction on `n` in
  `Canon/Lemmas/LinkPoly/KauffmanExistence.lean`; `Good.skein` is the relation.
* `LinkPoly.KauffmanDescent.value_map`, `LinkPoly.KauffmanDescent.exists_value_zero_eq`: the
  values commute with ring homomorphisms, and for `z = 0` the value of a diagram with `c`
  components is a power of `κ` times a power of `a` times `d ^ (c - 1)`.
-/

namespace LinkPoly

namespace KauffmanDescent

open Diagram

/-- The sum of the signs of the crossings at which a component of the diagram meets itself. -/
noncomputable def selfWrithe (D : PD) : ℤ :=
  ∑ c : D.Crossing, if D.componentOf (c, 0) = D.componentOf (c, 1) then
    D.sign (Classical.choice D.nonempty_orientation) c else 0

/-- The sum of the signs of the crossings at which a component meets itself can be computed with
any orientation of the diagram. -/
theorem selfWrithe_eq (D : PD) (o : D.Orientation) :
    selfWrithe D = ∑ c : D.Crossing,
      if D.componentOf (c, 0) = D.componentOf (c, 1) then D.sign o c else 0 :=
  Finset.sum_congr rfl fun c _ => by
    by_cases hc : D.componentOf (c, 0) = D.componentOf (c, 1)
    · rw [if_pos hc, if_pos hc, D.sign_eq_of_componentOf_eq _ o hc]
    · rw [if_neg hc, if_neg hc]

/-- The crossings at which the diagram differs from the target. -/
def badSet (D : PD) (g : D.Crossing → Bool) : Finset D.Crossing :=
  Finset.univ.filter fun c => D.oddOver c ≠ g c

/-- A crossing is in the set exactly when the strand on top is not the one the target names. -/
theorem mem_badSet {D : PD} {g : D.Crossing → Bool} {c : D.Crossing} :
    c ∈ badSet D g ↔ D.oddOver c ≠ g c := by
  simp [badSet]

/-- The diagram `D` with the crossing `c` changed, written out field by field so that its
crossings and darts are visibly those of `D`. -/
@[reducible]
def switch (D : PD) (c : D.Crossing) : PD :=
  { numCrossings := D.numCrossings
    edge := D.edge
    edge_edge := D.edge_edge
    edge_ne := D.edge_ne
    isOver := fun d => if d.1 = c then !D.isOver d else D.isOver d
    isOver_rot := (D.crossingChange c).isOver_rot
    loops := D.loops }

/-- The diagram with a crossing changed, as `Diagram.PD.crossingChange`. -/
theorem switch_eq (D : PD) (c : D.Crossing) : switch D c = D.crossingChange c := rfl

/-- Changing a crossing exchanges its two strands and no others. -/
theorem oddOver_switch (D : PD) (c c' : D.Crossing) :
    (switch D c).oddOver c' = if c' = c then !D.oddOver c' else D.oddOver c' := rfl

/-- Changing a crossing at which the diagram differs from the target removes it from the set of
such crossings. -/
theorem badSet_switch {D : PD} {g : D.Crossing → Bool} {c : D.Crossing}
    (h : c ∈ badSet D g) : badSet (switch D c) g = (badSet D g).erase c := by
  ext c'
  rw [mem_badSet, Finset.mem_erase, mem_badSet, oddOver_switch]
  by_cases hc : c' = c
  · rw [if_pos hc, hc]
    have h0 : D.oddOver c ≠ g c := mem_badSet.mp h
    have key : ∀ p q : Bool, p ≠ q → ¬ (!p) ≠ q := by decide
    exact ⟨fun h' => absurd h' (key _ _ h0), fun h' => absurd rfl h'.1⟩
  · rw [if_neg hc]
    exact ⟨fun h' => ⟨hc, h'⟩, fun h' => h'.2⟩

/-- Changing a crossing at which the diagram differs from the target lowers the number of such
crossings. -/
theorem card_badSet_switch {D : PD} {g : D.Crossing → Bool} {c : D.Crossing}
    (h : c ∈ badSet D g) : (badSet (switch D c) g).card < (badSet D g).card := by
  rw [badSet_switch h]
  exact Finset.card_erase_lt_of_mem h

variable {R : Type*} [CommRing R]

/-- The value of the diagram `D` computed towards the target `g`: if `D` agrees with the target,
it is `a ^ w * d ^ (c - 1)`, where `w` is the sum of the signs of the crossings of a component
with itself and `c` is the number of components; otherwise the first crossing at which `D`
differs from the target is changed, and the value is `κ` times the value of the changed diagram
plus `z (Q(D₀) - κ Q(D∞))`, where `D₀` and `D∞` are the two smoothings of the crossing. -/
noncomputable def descent (κ : R) (a : Rˣ) (z d : R) (Q : PD → R) :
    (D : PD) → (D.Crossing → Bool) → R
  | D, g =>
    if h : (badSet D g).Nonempty then
      κ * descent κ a z d Q (switch D ((badSet D g).min' h)) g +
        z * (Q (D.resolve ((badSet D g).min' h) false) -
          κ * Q (D.resolve ((badSet D g).min' h) true))
    else ((a ^ selfWrithe D : Rˣ) : R) * d ^ (D.numComponentsB - 1)
termination_by D g => (badSet D g).card
decreasing_by exact card_badSet_switch (Finset.min'_mem _ h)

/-- The value of a diagram that agrees with the target. -/
theorem descent_of_empty (κ : R) (a : Rˣ) (z d : R) (Q : PD → R) (D : PD)
    (g : D.Crossing → Bool) (h : badSet D g = ∅) :
    descent κ a z d Q D g = ((a ^ selfWrithe D : Rˣ) : R) * d ^ (D.numComponentsB - 1) := by
  rw [descent, dif_neg (by rw [h]; exact Finset.not_nonempty_empty)]

/-- The value of a diagram that differs from the target, in terms of the first crossing at which
it differs. -/
theorem descent_of_nonempty (κ : R) (a : Rˣ) (z d : R) (Q : PD → R) (D : PD)
    (g : D.Crossing → Bool) (h : (badSet D g).Nonempty) :
    descent κ a z d Q D g =
      κ * descent κ a z d Q (switch D ((badSet D g).min' h)) g +
        z * (Q (D.resolve ((badSet D g).min' h) false) -
          κ * Q (D.resolve ((badSet D g).min' h) true)) := by
  rw [descent, dif_pos h]

/-- A planar diagram with a crossing changed is planar. -/
theorem switch_isPlanar {D : PD} (hD : D.IsPlanar) (c : D.Crossing) : (switch D c).IsPlanar :=
  (D.crossingChange_isPlanar_iff c).mpr hD

/-- Two crossings can be changed in either order. -/
theorem switch_comm (D : PD) (c c' : D.Crossing) :
    switch (switch D c) c' = switch (switch D c') c :=
  D.crossingChange_comm c c'

/-- Changing a crossing twice gives back the diagram. -/
theorem switch_switch (D : PD) (c : D.Crossing) : switch (switch D c) c = D :=
  D.crossingChange_crossingChange_self c

/-- The value depends only on the diagram. -/
theorem descent_congr_code (κ : R) (a : Rˣ) (z d : R) (Q : PD → R) {D D' : PD} (h : D = D')
    (g : D.Crossing → Bool) (g' : D'.Crossing → Bool) (hg : HEq g g') :
    descent κ a z d Q D g = descent κ a z d Q D' g' := by
  subst h
  rw [eq_of_heq hg]

/-- The value of a diagram with two crossings changed does not depend on their order. -/
theorem descent_switch_comm (κ : R) (a : Rˣ) (z d : R) (Q : PD → R) (D : PD) (c c' : D.Crossing)
    (g : D.Crossing → Bool) :
    descent κ a z d Q (switch (switch D c) c') g = descent κ a z d Q (switch (switch D c') c) g :=
  descent_congr_code κ a z d Q (switch_comm D c c') g g HEq.rfl

/-- The value of a diagram with a crossing changed twice is the value of the diagram. -/
theorem descent_switch_switch (κ : R) (a : Rˣ) (z d : R) (Q : PD → R) (D : PD) (c : D.Crossing)
    (g : D.Crossing → Bool) :
    descent κ a z d Q (switch (switch D c) c) g = descent κ a z d Q D g :=
  descent_congr_code κ a z d Q (switch_switch D c) g g HEq.rfl

/-- Smoothing a changed crossing gives the other smoothing of the crossing. -/
theorem resolve_switch_self (D : PD) (c : D.Crossing) (b : Bool) :
    (switch D c).resolve c b = D.resolve c (!b) :=
  D.resolve_crossingChange c b

/-- Smoothing a crossing and changing another crossing commute. -/
theorem resolve_switch_of_ne (D : PD) {c c' : D.Crossing} (h : c' ≠ c) (b : Bool) :
    (switch D c').resolve c b = switch (D.resolve c b) (PD.unskip c c' h) :=
  D.resolve_crossingChange_of_ne h b

/-- The relation at a crossing at which the diagram differs from the target. -/
theorem descent_skein_of_mem (κ : R) (a : Rˣ) (z d : R) (Q : PD → R) (n : ℕ)
    (hQ : ∀ E : PD, E.IsPlanar → E.numCrossings + 1 = n → ∀ c : E.Crossing,
      Q E = κ * Q (switch E c) + z * (Q (E.resolve c false) - κ * Q (E.resolve c true)))
    (m : ℕ) : ∀ (D : PD), D.IsPlanar → D.numCrossings = n → ∀ (g : D.Crossing → Bool),
      (badSet D g).card = m → ∀ c ∈ badSet D g,
      descent κ a z d Q D g = κ * descent κ a z d Q (switch D c) g +
        z * (Q (D.resolve c false) - κ * Q (D.resolve c true)) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro D hD hn g hm c hc
    have hne : (badSet D g).Nonempty := ⟨c, hc⟩
    have e0 := descent_of_nonempty κ a z d Q D g hne
    set c₀ := (badSet D g).min' hne with hc₀
    have hc₀mem : c₀ ∈ badSet D g := Finset.min'_mem _ hne
    by_cases hcc : c₀ = c
    · rw [← hcc]
      exact e0
    · have hcc' : c ≠ c₀ := fun h => hcc h.symm
      have hpos : D.numCrossings - 1 + 1 = n := by
        have := c.pos
        omega
      -- the two diagrams with one of the crossings changed
      have h1 : c ∈ badSet (switch D c₀) g := by
        rw [badSet_switch hc₀mem]
        exact Finset.mem_erase.mpr ⟨hcc', hc⟩
      have h2 : c₀ ∈ badSet (switch D c) g := by
        rw [badSet_switch hc]
        exact Finset.mem_erase.mpr ⟨hcc, hc₀mem⟩
      have e1 := ih _ (hm ▸ card_badSet_switch hc₀mem) (switch D c₀) (switch_isPlanar hD c₀) hn g
        rfl c h1
      have e2 := ih _ (hm ▸ card_badSet_switch hc) (switch D c) (switch_isPlanar hD c) hn g
        rfl c₀ h2
      rw [descent_switch_comm κ a z d Q D c₀ c] at e1
      rw [resolve_switch_of_ne D hcc false, resolve_switch_of_ne D hcc true] at e1
      rw [resolve_switch_of_ne D hcc' false, resolve_switch_of_ne D hcc' true] at e2
      have qF := hQ (D.resolve c false) (hD.resolve c false) hpos (PD.unskip c c₀ hcc)
      have qT := hQ (D.resolve c true) (hD.resolve c true) hpos (PD.unskip c c₀ hcc)
      have q'F := hQ (D.resolve c₀ false) (hD.resolve c₀ false) hpos (PD.unskip c₀ c hcc')
      have q'T := hQ (D.resolve c₀ true) (hD.resolve c₀ true) hpos (PD.unskip c₀ c hcc')
      rw [← D.resolve_resolve_comm hcc' false false, ← D.resolve_resolve_comm hcc' true false]
        at q'F
      rw [← D.resolve_resolve_comm hcc' false true, ← D.resolve_resolve_comm hcc' true true]
        at q'T
      linear_combination e0 + κ * e1 - κ * e2 - z * qF + κ * z * qT + z * q'F - κ * z * q'T

/-- **The relation at every crossing.**  Let `Q` satisfy the relation
`Q(D₊) - κ Q(D₋) = z (Q(D₀) - κ Q(D∞))` on the planar diagrams with one crossing less than `D`.
Then the value of `D` computed towards any target satisfies the relation at every crossing of
`D`, with the smoothed diagrams evaluated by `Q`. -/
theorem descent_skein (κ : R) (hκ : κ * κ = 1) (a : Rˣ) (z d : R) (Q : PD → R) (n : ℕ)
    (hQ : ∀ E : PD, E.IsPlanar → E.numCrossings + 1 = n → ∀ c : E.Crossing,
      Q E = κ * Q (switch E c) + z * (Q (E.resolve c false) - κ * Q (E.resolve c true)))
    (D : PD) (hD : D.IsPlanar) (hn : D.numCrossings = n) (g : D.Crossing → Bool)
    (c : D.Crossing) :
    descent κ a z d Q D g = κ * descent κ a z d Q (switch D c) g +
      z * (Q (D.resolve c false) - κ * Q (D.resolve c true)) := by
  by_cases hc : c ∈ badSet D g
  · exact descent_skein_of_mem κ a z d Q n hQ _ D hD hn g rfl c hc
  · have hc' : c ∈ badSet (switch D c) g := by
      rw [mem_badSet, oddOver_switch, if_pos rfl]
      have h0 : ¬ D.oddOver c ≠ g c := fun h => hc (mem_badSet.mpr h)
      have key : ∀ p q : Bool, ¬ p ≠ q → (!p) ≠ q := by decide
      exact key _ _ h0
    have e := descent_skein_of_mem κ a z d Q n hQ _ (switch D c) (switch_isPlanar hD c) hn g rfl
      c hc'
    rw [descent_switch_switch, resolve_switch_self, resolve_switch_self] at e
    simp only [Bool.not_false, Bool.not_true] at e
    linear_combination (-κ) * e - (descent κ a z d Q D g - z * Q (D.resolve c false)) * hκ

/-- The function `h` on the darts is a stacking of the diagram `D`: it gives a height to every
passage of a strand through a crossing (the two darts of a passage have the same height, and
different passages have different heights); along every component the height has one local
minimum, that is, every passage other than the lowest of its component has a neighbouring
passage of smaller height; and the passages of one component are all lower or all higher than
those of another component. -/
structure IsStacking (D : PD) (h : D.Dart → ℕ) : Prop where
  /-- The two darts of a passage have the same height. -/
  opp : ∀ d, h (D.opp d) = h d
  /-- Different passages have different heights. -/
  injective : ∀ d d', h d = h d' → d' = d ∨ d' = D.opp d
  /-- A passage has a neighbouring passage of smaller height, or is the lowest of its
  component. -/
  unimodal : ∀ d, h (D.edge d) < h d ∨ h (D.edge (D.opp d)) < h d ∨
    ∀ d', D.componentOf d' = D.componentOf d → h d ≤ h d'
  /-- Two components occupy disjoint intervals of heights. -/
  separated : ∀ d₁ d₂ d', D.componentOf d₂ = D.componentOf d₁ →
    D.componentOf d' ≠ D.componentOf d₁ → h d₁ < h d' → h d₂ < h d'

/-- The target of the heights `h`: at every crossing the strand of smaller height is to lie on
top; the value at a crossing says whether this is the strand through the darts `1` and `3`. -/
def target (D : PD) (h : D.Dart → ℕ) (c : D.Crossing) : Bool :=
  decide (h (c, 1) < h (c, 0))

/-- A stacking of a diagram is a stacking of the diagram with a crossing changed. -/
theorem IsStacking.switch {D : PD} {h : D.Dart → ℕ} (hh : IsStacking D h) (c : D.Crossing) :
    IsStacking (switch D c) h :=
  ⟨hh.opp, hh.injective, hh.unimodal, hh.separated⟩

/-- Adding a circle without crossings does not change which darts lie on one component. -/
theorem componentOf_addLoop_eq_iff (D : PD) (d d' : D.Dart) :
    D.addLoop.componentOf d = D.addLoop.componentOf d' ↔ D.componentOf d = D.componentOf d' :=
  (D.addLoop.componentOf_eq_iff_rel d d').trans (D.componentOf_eq_iff_rel d d').symm

/-- The stackings of a diagram are the stackings of the diagram with a circle added. -/
theorem isStacking_addLoop_iff {D : PD} {h : D.Dart → ℕ} :
    IsStacking D.addLoop h ↔ IsStacking D h := by
  constructor
  · intro hh
    refine ⟨hh.opp, hh.injective, fun d => ?_, fun d₁ d₂ d' h2 h' => ?_⟩
    · rcases hh.unimodal d with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr fun d' hd' => h1 d' ((componentOf_addLoop_eq_iff D d' d).2 hd'))
    · exact hh.separated d₁ d₂ d' ((componentOf_addLoop_eq_iff D d₂ d₁).2 h2)
        fun hc => h' ((componentOf_addLoop_eq_iff D d' d₁).1 hc)
  · intro hh
    refine ⟨hh.opp, hh.injective, fun d => ?_, fun d₁ d₂ d' h2 h' => ?_⟩
    · rcases hh.unimodal d with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr fun d' hd' => h1 d' ((componentOf_addLoop_eq_iff D d' d).1 hd'))
    · exact hh.separated d₁ d₂ d' ((componentOf_addLoop_eq_iff D d₂ d₁).1 h2)
        fun hc => h' ((componentOf_addLoop_eq_iff D d' d₁).2 hc)

/-- The two passages through the crossing `c` are neighbours in height: every passage is at most
as high as both of them, or at least as high as both of them. -/
def IsAdjacent (D : PD) (h : D.Dart → ℕ) (c : D.Crossing) : Prop :=
  ∀ d : D.Dart, (h d ≤ h (c, 0) ∧ h d ≤ h (c, 1)) ∨ (h (c, 0) ≤ h d ∧ h (c, 1) ≤ h d)

/-- The two passages through a crossing have different heights. -/
theorem IsStacking.ne_of_crossing {D : PD} {h : D.Dart → ℕ} (hh : IsStacking D h)
    (c : D.Crossing) : h (c, 0) ≠ h (c, 1) := by
  intro he
  rcases hh.injective (c, 0) (c, 1) he with h1 | h1
  · have h2 : (1 : ZMod 4) = 0 := congrArg Prod.snd h1
    exact absurd h2 (by decide)
  · have h2 : (1 : ZMod 4) = 0 + 2 := congrArg Prod.snd h1
    exact absurd h2 (by decide)

/-- In a diagram that agrees with the target of a stacking, the upper strand at every crossing
is the one of smaller height. -/
theorem IsStacking.over_lt_under {D : PD} {h : D.Dart → ℕ} (hh : IsStacking D h)
    (hstd : ∀ c, D.oddOver c = target D h c) (c : D.Crossing) :
    h (c, if D.oddOver c then 1 else 0) < h (c, if D.oddOver c then 0 else 1) := by
  have hne := hh.ne_of_crossing c
  have hs := hstd c
  unfold target at hs
  cases ho : D.oddOver c
  · rw [ho] at hs
    have : ¬ h (c, 1) < h (c, 0) := by
      intro hlt
      rw [decide_eq_true hlt] at hs
      exact absurd hs (by decide)
    simp only [Bool.false_eq_true, if_false]
    omega
  · rw [ho] at hs
    have : h (c, 1) < h (c, 0) := of_decide_eq_true hs.symm
    simpa using this

/-- **The writhe of a layered diagram.**  In a planar diagram that agrees with the target of a
stacking, the signs of the crossings between two different components add up to zero: the writhe,
for every choice of directions, is the sum of the signs of the crossings of a component with
itself. -/
theorem writhe_eq_selfWrithe_of_standard {D : PD} (hD : D.IsPlanar) {h : D.Dart → ℕ}
    (hh : IsStacking D h) (hstd : ∀ c, D.oddOver c = target D h c) (o : D.Orientation) :
    D.writhe o = selfWrithe D := by
  classical
  have key : ∑ c : D.Crossing,
      (if D.componentOf (c, 0) = D.componentOf (c, 1) then 0 else D.sign o c) = 0 := by
    rw [← Finset.sum_fiberwise (s := Finset.univ)
      (g := fun c : D.Crossing => D.componentOf (c, if D.oddOver c then 1 else 0))]
    refine Finset.sum_eq_zero fun k _ => ?_
    -- the darts of the component `k`, and the darts of the components above it
    have hsep : ∀ d₀ d, D.componentOf d ≠ D.componentOf d₀ → h d₀ < h d →
        h d₀ < h (D.edge d) ∧ h d₀ < h (D.opp d) := by
      intro d₀ d hne hlt
      refine ⟨?_, by rw [hh.opp]; exact hlt⟩
      by_contra hcon
      have hle : h (D.edge d) ≤ h d₀ := Nat.le_of_not_lt hcon
      have hne' : h (D.edge d) ≠ h d₀ := by
        intro he
        rcases hh.injective _ _ he with h1 | h1
        · exact hne (by rw [h1, D.componentOf_edge])
        · exact hne (by rw [h1, D.componentOf_opp, D.componentOf_edge])
      have hlt' : h (D.edge d) < h d₀ := lt_of_le_of_ne hle hne'
      have := hh.separated (D.edge d) d d₀ (D.componentOf_edge d).symm
        (by rw [D.componentOf_edge]; exact fun e => hne e.symm) hlt'
      omega
    have hself : ∀ c : D.Crossing, D.componentOf (c, 0) = D.componentOf (c, 1) ↔
        D.componentOf (c, if D.oddOver c then 1 else 0) =
          D.componentOf (c, if D.oddOver c then 0 else 1) := by
      intro c
      cases D.oddOver c
      · simp
      · simp only [if_true]
        exact eq_comm
    have hcomm := hD.sum_sign_comm o (fun d => D.componentOf d = k)
      (fun d => D.componentOf d ≠ k ∧ ∃ d₀, D.componentOf d₀ = k ∧ h d₀ < h d)
      (fun d => by rw [D.componentOf_edge]) (fun d => by rw [D.componentOf_opp])
      (fun d => by
        constructor
        · rintro ⟨h1, d₀, h2, h3⟩
          rw [D.componentOf_edge] at h1
          refine ⟨h1, d₀, h2, ?_⟩
          have := (hsep d₀ (D.edge d) (by rw [D.componentOf_edge, h2]; exact h1) h3).1
          rwa [D.edge_edge] at this
        · rintro ⟨h1, d₀, h2, h3⟩
          exact ⟨by rw [D.componentOf_edge]; exact h1, d₀, h2,
            (hsep d₀ d (by rw [h2]; exact h1) h3).1⟩)
      (fun d => by
        constructor
        · rintro ⟨h1, d₀, h2, h3⟩
          rw [D.componentOf_opp] at h1
          exact ⟨h1, d₀, h2, by rwa [hh.opp] at h3⟩
        · rintro ⟨h1, d₀, h2, h3⟩
          exact ⟨by rw [D.componentOf_opp]; exact h1, d₀, h2, by rwa [hh.opp]⟩)
    have hempty : (Finset.univ.filter fun c : D.Crossing =>
        (D.componentOf (c, if D.oddOver c then 1 else 0) ≠ k ∧
          ∃ d₀, D.componentOf d₀ = k ∧ h d₀ < h (c, if D.oddOver c then 1 else 0)) ∧
        D.componentOf (c, if D.oddOver c then 0 else 1) = k) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun c _ => ?_
      rintro ⟨⟨h1, d₀, h2, h3⟩, h4⟩
      have h5 := hh.over_lt_under hstd c
      have := hh.separated d₀ (c, if D.oddOver c then 0 else 1)
        (c, if D.oddOver c then 1 else 0) (h4.trans h2.symm) (by rw [h2]; exact h1) h3
      omega
    rw [hempty, Finset.sum_empty] at hcomm
    refine Eq.trans ?_ hcomm
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hk : D.componentOf (c, if D.oddOver c then 1 else 0) = k
    · rw [if_pos hk]
      by_cases hs : D.componentOf (c, 0) = D.componentOf (c, 1)
      · rw [if_pos hs, if_neg]
        rintro ⟨-, h1, -⟩
        exact h1 (((hself c).1 hs).symm.trans hk)
      · rw [if_neg hs, if_pos]
        refine ⟨hk, fun e => hs ((hself c).2 (hk.trans e.symm)), (c, if D.oddOver c then 1 else 0),
          hk, hh.over_lt_under hstd c⟩
    · rw [if_neg hk, if_neg]
      exact fun e => hk e.1
  have hsplit : ∀ c : D.Crossing, D.sign o c =
      (if D.componentOf (c, 0) = D.componentOf (c, 1) then D.sign o c else 0) +
        (if D.componentOf (c, 0) = D.componentOf (c, 1) then 0 else D.sign o c) := by
    intro c
    by_cases hs : D.componentOf (c, 0) = D.componentOf (c, 1)
    · rw [if_pos hs, if_pos hs, add_zero]
    · rw [if_neg hs, if_neg hs, zero_add]
  rw [selfWrithe_eq D o, PD.writhe, Finset.sum_congr rfl fun c _ => hsplit c,
    Finset.sum_add_distrib, key, add_zero]

/-- A stacking of the diagram `D`, chosen once and for all. -/
noncomputable def chosenStacking (D : PD) : D.Dart → ℕ :=
  Classical.epsilon (IsStacking D)

/-- The chosen stacking is a stacking, as soon as the diagram has one. -/
theorem isStacking_chosenStacking {D : PD} (h : ∃ h, IsStacking D h) :
    IsStacking D (chosenStacking D) :=
  Classical.epsilon_spec h

/-- The values of the diagrams computed level by level: at level `0` every diagram gets
`a ^ w * d ^ (c - 1)`, and at level `n + 1` a diagram is computed towards the target of its
chosen stacking, the smoothed diagrams being evaluated at level `n`. -/
noncomputable def level (κ : R) (a : Rˣ) (z d : R) : ℕ → PD → R
  | 0, D => ((a ^ selfWrithe D : Rˣ) : R) * d ^ (D.numComponentsB - 1)
  | n + 1, D => descent κ a z d (level κ a z d n) D (target D (chosenStacking D))

/-- The value of a diagram: the diagram is computed, towards the target of its chosen stacking,
at the level of its number of crossings. -/
noncomputable def value (κ : R) (a : Rˣ) (z d : R) (D : PD) : R :=
  level κ a z d D.numCrossings D

/-- The computation uses the function `Q` only on diagrams with one crossing less. -/
theorem descent_congr (κ : R) (a : Rˣ) (z d : R) (Q Q' : PD → R) (n : ℕ)
    (hQ : ∀ E : PD, E.numCrossings + 1 = n → Q E = Q' E) (m : ℕ) :
    ∀ (D : PD), D.numCrossings = n → ∀ (g : D.Crossing → Bool), (badSet D g).card = m →
      descent κ a z d Q D g = descent κ a z d Q' D g := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro D hn g hm
    by_cases hne : (badSet D g).Nonempty
    · have hpos : D.numCrossings - 1 + 1 = n := by
        have := ((badSet D g).min' hne).pos
        omega
      rw [descent_of_nonempty κ a z d Q D g hne, descent_of_nonempty κ a z d Q' D g hne,
        ih _ (hm ▸ card_badSet_switch (Finset.min'_mem _ hne)) (switch D _) hn g rfl,
        hQ (D.resolve _ false) hpos, hQ (D.resolve _ true) hpos]
    · have he : badSet D g = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [descent_of_empty κ a z d Q D g he, descent_of_empty κ a z d Q' D g he]

/-- The value of a diagram is computed towards the target of its chosen stacking, the smoothed
diagrams being evaluated by the values themselves. -/
theorem value_eq_descent (κ : R) (a : Rˣ) (z d : R) (D : PD) :
    value κ a z d D =
      descent κ a z d (value κ a z d) D (target D (chosenStacking D)) := by
  have key : ∀ m, D.numCrossings = m → level κ a z d m D =
      descent κ a z d (value κ a z d) D (target D (chosenStacking D)) := by
    intro m hm
    cases m with
    | zero =>
      have hE : IsEmpty D.Crossing := ⟨fun c => by have := c.pos; omega⟩
      rw [descent_of_empty κ a z d _ D _ (Finset.eq_empty_of_isEmpty _)]
      rfl
    | succ m =>
      refine descent_congr κ a z d _ _ (m + 1) (fun E hE => ?_) _ D hm _ rfl
      have hE' : E.numCrossings = m := by omega
      unfold value
      rw [hE']
  exact key _ rfl

/-- The values of the planar diagrams with at most `n` crossings have the properties of the
invariant: the value does not depend on the stacking towards whose target it is computed, it is
the same for two diagrams that differ by a relabelling, by the second or by the third Reidemeister
move, it is multiplied by `a` or by `a⁻¹` when a curl is added, and by `d` when a circle without
crossings is added to a diagram that is not empty. -/
structure Good (κ : R) (a : Rˣ) (z d : R) (n : ℕ) : Prop where
  /-- The value computed towards the target of any stacking is the value. -/
  indep : ∀ D : PD, D.IsPlanar → D.numCrossings ≤ n → ∀ h, IsStacking D h →
    descent κ a z d (value κ a z d) D (target D h) = value κ a z d D
  /-- Relabellings. -/
  iso : ∀ D D' : PD, D.IsPlanar → D.numCrossings ≤ n → D.Iso D' →
    value κ a z d D = value κ a z d D'
  /-- Curls. -/
  curl : ∀ (ε : Bool) (D D' : PD), D.IsPlanar → D'.IsPlanar → D'.numCrossings ≤ n →
    PD.AddsCurl ε D D' →
    value κ a z d D' = (if ε then (a : R) else ((a⁻¹ : Rˣ) : R)) * value κ a z d D
  /-- The second Reidemeister move. -/
  bigon : ∀ D D' : PD, D.IsPlanar → D'.IsPlanar → D'.numCrossings ≤ n → PD.AddsBigon D D' →
    value κ a z d D' = value κ a z d D
  /-- The third Reidemeister move. -/
  triangle : ∀ D D' : PD, D.IsPlanar → D.numCrossings ≤ n → PD.FlipsTriangle D D' →
    value κ a z d D = value κ a z d D'
  /-- A circle without crossings, added to a diagram that is not empty. -/
  loop : ∀ D : PD, D.IsPlanar → D.numCrossings ≤ n → 0 < D.numComponentsB →
    value κ a z d D.addLoop = d * value κ a z d D

/-- **The relation between the values.**  For planar diagrams with at most `n` crossings, the
values satisfy `Λ(D₊) = κ Λ(D₋) + z (Λ(D₀) - κ Λ(D∞))` at every crossing. -/
theorem Good.skein {κ : R} (hκ : κ * κ = 1) {a : Rˣ} {z d : R} {n : ℕ} (hG : Good κ a z d n)
    (hex : ∀ D : PD, ∃ h, IsStacking D h) (m : ℕ) :
    ∀ (D : PD), D.IsPlanar → D.numCrossings = m → m ≤ n → ∀ c : D.Crossing,
      value κ a z d D = κ * value κ a z d (switch D c) +
        z * (value κ a z d (D.resolve c false) - κ * value κ a z d (D.resolve c true)) := by
  induction m with
  | zero =>
    intro D _ hm _ c
    have := c.pos
    omega
  | succ m ih =>
    intro D hD hm hmn c
    obtain ⟨h, hh⟩ := hex D
    have e1 := hG.indep D hD (hm.trans_le hmn) h hh
    have e2 := hG.indep (switch D c) (switch_isPlanar hD c) (hm.trans_le hmn) h (hh.switch c)
    have e3 := descent_skein κ hκ a z d (value κ a z d) (m + 1)
      (fun E hE hEn c' => ih E hE (by omega) (by omega) c') D hD hm (target D h) c
    rw [← e1, e3]
    exact congrArg (fun x => κ * x + _) e2

/-! ### The values under a ring homomorphism, and at `z = 0`

The values are computed by a recursion in the ring.  So a ring homomorphism sends the value of a
diagram to its value for the images of the parameters, and for `z = 0`, where the recursion has
no smoothing terms, the value of a diagram with `c` components is a product of a power of `κ`, a
power of `a` and `d ^ (c - 1)`. -/

section Map

variable {S : Type*} [CommRing S]

/-- The image of the value of a diagram that agrees with its target. -/
theorem map_zpow_mul_pow (f : R →+* S) (a : Rˣ) (d : R) (w : ℤ) (k : ℕ) :
    f (((a ^ w : Rˣ) : R) * d ^ k) =
      ((Units.map (f : R →* S) a ^ w : Sˣ) : S) * f d ^ k := by
  rw [map_mul, map_pow, ← map_zpow, Units.coe_map]
  rfl

/-- A ring homomorphism sends the value computed towards a target to the value computed towards
the same target for the images of the parameters, the smoothed diagrams being evaluated by
functions that correspond under the homomorphism. -/
theorem descent_map (f : R →+* S) (κ : R) (a : Rˣ) (z d : R) {Q : PD → R} {Q' : PD → S}
    (hQ : ∀ E, f (Q E) = Q' E) (m : ℕ) :
    ∀ (D : PD) (g : D.Crossing → Bool), (badSet D g).card = m →
      f (descent κ a z d Q D g) =
        descent (f κ) (Units.map (f : R →* S) a) (f z) (f d) Q' D g := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro D g hm
    by_cases hne : (badSet D g).Nonempty
    · rw [descent_of_nonempty κ a z d Q D g hne, descent_of_nonempty _ _ _ _ Q' D g hne,
        map_add, map_mul, map_mul, map_sub, map_mul,
        ih _ (hm ▸ card_badSet_switch (Finset.min'_mem _ hne)) (switch D _) g rfl, hQ, hQ]
    · have he : badSet D g = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [descent_of_empty κ a z d Q D g he, descent_of_empty _ _ _ _ Q' D g he,
        map_zpow_mul_pow]

/-- A ring homomorphism sends the value of a diagram at a level to its value at the same level
for the images of the parameters. -/
theorem level_map (f : R →+* S) (κ : R) (a : Rˣ) (z d : R) (n : ℕ) (D : PD) :
    f (level κ a z d n D) = level (f κ) (Units.map (f : R →* S) a) (f z) (f d) n D := by
  induction n generalizing D with
  | zero => exact map_zpow_mul_pow f a d _ _
  | succ n ih => exact descent_map f κ a z d ih _ D _ rfl

/-- **The values commute with ring homomorphisms.** -/
theorem value_map (f : R →+* S) (κ : R) (a : Rˣ) (z d : R) (D : PD) :
    f (value κ a z d D) = value (f κ) (Units.map (f : R →* S) a) (f z) (f d) D :=
  level_map f κ a z d _ D

/-- For `z = 0` the value computed towards a target is a power of `κ`, whose exponent is the
number of crossings at which the diagram differs from the target, times a power of `a` times
`d ^ (c - 1)`, where `c` is the number of components. -/
theorem exists_descent_zero_eq (κ : R) (a : Rˣ) (d : R) (Q : PD → R) (m : ℕ) :
    ∀ (D : PD) (g : D.Crossing → Bool), (badSet D g).card = m →
      ∃ w : ℤ, descent κ a 0 d Q D g =
        κ ^ m * ((a ^ w : Rˣ) : R) * d ^ (D.numComponentsB - 1) := by
  induction m with
  | zero =>
    intro D g hm
    refine ⟨selfWrithe D, ?_⟩
    rw [descent_of_empty κ a 0 d Q D g (Finset.card_eq_zero.mp hm), pow_zero, one_mul]
  | succ m ih =>
    intro D g hm
    have hne : (badSet D g).Nonempty := Finset.card_pos.mp (by omega)
    have hc : (badSet (switch D ((badSet D g).min' hne)) g).card = m := by
      rw [badSet_switch (Finset.min'_mem _ hne), Finset.card_erase_of_mem (Finset.min'_mem _ hne),
        hm]
      rfl
    obtain ⟨w, hw⟩ := ih (switch D ((badSet D g).min' hne)) g hc
    refine ⟨w, ?_⟩
    rw [descent_of_nonempty κ a 0 d Q D g hne, hw, zero_mul, add_zero, pow_succ']
    have e : (switch D ((badSet D g).min' hne)).numComponentsB = D.numComponentsB := rfl
    rw [e]
    ring

/-- **The values at `z = 0`.**  For `z = 0` the value of a diagram with `c` components is a power
of `κ` times a power of `a` times `d ^ (c - 1)`. -/
theorem exists_value_zero_eq (κ : R) (a : Rˣ) (d : R) (D : PD) :
    ∃ (k : ℕ) (w : ℤ), value κ a 0 d D =
      κ ^ k * ((a ^ w : Rˣ) : R) * d ^ (D.numComponentsB - 1) := by
  unfold value
  cases D.numCrossings with
  | zero => exact ⟨0, selfWrithe D, by rw [pow_zero, one_mul]; rfl⟩
  | succ n =>
    obtain ⟨w, hw⟩ := exists_descent_zero_eq κ a d (level κ a 0 d n) _ D
      (target D (chosenStacking D)) rfl
    exact ⟨_, w, hw⟩

end Map

end KauffmanDescent

end LinkPoly
