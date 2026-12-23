/-
Exchanges of two neighbouring heights in a stacking of a link diagram.
-/
import Canon.Lemmas.LinkPoly.KauffmanLevels
import Canon.Lemmas.LinkPoly.KauffmanStacking
import Canon.Lemmas.LinkPoly.KauffmanWrithe
import Canon.Lemmas.LinkPoly.SmoothingComponents
import Canon.Lemmas.Diagram.CrossingChanges

/-!
# Exchanges of neighbouring heights

The construction of Kauffman's invariant of regular isotopy in
`Canon.Lemmas.LinkPoly.KauffmanDescent` computes a diagram towards the target of a stacking, a
height function on the passages of the strands through the crossings.  This file studies the
passage from one stacking to another by *exchanges*
(`LinkPoly.KauffmanDescent.Exchange` in `Canon.Lemmas.LinkPoly.KauffmanLevels`): the heights of
two passages between which no passage lies are exchanged, and the result is again a stacking.

## Main statements

* `LinkPoly.KauffmanDescent.descent_eq_of_crossingChanges`: the values of a diagram computed
  towards two targets agree as soon as they agree after some crossings are changed.
* `LinkPoly.KauffmanDescent.target_exchange_of_ne`, `target_exchange_self`: an exchange changes
  the target only when the two passages belong to one crossing, and then it exchanges the two
  strands at that crossing.
* `LinkPoly.KauffmanDescent.componentOf_eq_of_exchange`: the two passages of a crossing can be
  exchanged only when the crossing is a crossing of a component with itself.
* `LinkPoly.KauffmanDescent.descent_update_of_isAdjacent`: at a crossing of a component with
  itself whose two passages are neighbours in height, the value computed towards the target of
  the stacking is the value computed towards the target with the two strands exchanged.
* `LinkPoly.KauffmanDescent.descent_eq_of_exchange_chain`: the values computed towards the
  targets of two stackings joined by a chain of exchanges are the same.

## Implementation notes

For a standard diagram, one that agrees with the target of its stacking, the claim at a crossing
`x` of a component with itself is an identity between the values `a ^ w * d ^ (c - 1)` of four
standard diagrams: the diagram, the diagram with `x` changed and the two smoothings of `x`, which
inherit the stacking.  The smoothing that respects an orientation has one component more, both
smoothings have the sum `w` of the signs of the self-crossings lowered by the sign of `x`, and the
identity is `z (d - κ) = a - κ a⁻¹`.  A diagram that is not standard is reduced to the standard
one with the same arcs by `descent_eq_of_crossingChanges`.
-/

namespace Diagram

namespace PD

/-- Changing no crossing gives back the diagram. -/
theorem crossingChanges_empty_eq (D : PD) : D.crossingChanges ∅ = D := by
  refine ext' rfl (fun _ => rfl) (fun (d : D.Dart) => ?_) rfl
  show D.isOver d = if d.1 ∈ (∅ : Finset D.Crossing) then !D.isOver d else D.isOver d
  simp

end PD

end Diagram

namespace LinkPoly

namespace KauffmanDescent

open Diagram

/-! ### Two targets -/

variable {R : Type*} [CommRing R]

/-- The difference between the values computed towards two targets is multiplied by `κ` when a
crossing is changed. -/
theorem descent_sub_switch {κ : R} (hκ : κ * κ = 1) (a : Rˣ) (z d : R) (Q : PD → R) (n : ℕ)
    (hQ : ∀ E : PD, E.IsPlanar → E.numCrossings + 1 = n → ∀ c : E.Crossing,
      Q E = κ * Q (switch E c) + z * (Q (E.resolve c false) - κ * Q (E.resolve c true)))
    (D : PD) (hD : D.IsPlanar) (hn : D.numCrossings = n) (g g' : D.Crossing → Bool)
    (c : D.Crossing) :
    descent κ a z d Q D g - descent κ a z d Q D g' =
      κ * (descent κ a z d Q (switch D c) g - descent κ a z d Q (switch D c) g') := by
  have e1 := descent_skein κ hκ a z d Q n hQ D hD hn g c
  have e2 := descent_skein κ hκ a z d Q n hQ D hD hn g' c
  linear_combination e1 - e2

/-- **Two targets.**  Let `Q` satisfy the relation on the planar diagrams with one crossing less
than `D`.  If the values computed towards two targets agree on the diagram `D` with the crossings
of some set changed, then they agree on `D`. -/
theorem descent_eq_of_crossingChanges {κ : R} (hκ : κ * κ = 1) (a : Rˣ) (z d : R) (Q : PD → R)
    (n : ℕ)
    (hQ : ∀ E : PD, E.IsPlanar → E.numCrossings + 1 = n → ∀ c : E.Crossing,
      Q E = κ * Q (switch E c) + z * (Q (E.resolve c false) - κ * Q (E.resolve c true)))
    (D : PD) (hD : D.IsPlanar) (hn : D.numCrossings = n) (g g' : D.Crossing → Bool)
    (S : Finset D.Crossing)
    (h₀ : descent κ a z d Q (D.crossingChanges S) g = descent κ a z d Q (D.crossingChanges S) g') :
    descent κ a z d Q D g = descent κ a z d Q D g' := by
  induction S using Finset.induction_on with
  | empty =>
    rw [descent_congr_code κ a z d Q D.crossingChanges_empty_eq g g HEq.rfl,
      descent_congr_code κ a z d Q D.crossingChanges_empty_eq g' g' HEq.rfl] at h₀
    exact h₀
  | insert c S hc ih =>
    apply ih
    have hpl : (D.crossingChanges S).IsPlanar := (PD.crossingChanges_isPlanar_iff D S).2 hD
    have e := descent_sub_switch hκ a z d Q n hQ (D.crossingChanges S) hpl hn g g' c
    have e1 : descent κ a z d Q (switch (D.crossingChanges S) c) g =
        descent κ a z d Q (D.crossingChanges (insert c S)) g :=
      descent_congr_code κ a z d Q (PD.crossingChanges_insert_eq D S hc).symm g g HEq.rfl
    have e2 : descent κ a z d Q (switch (D.crossingChanges S) c) g' =
        descent κ a z d Q (D.crossingChanges (insert c S)) g' :=
      descent_congr_code κ a z d Q (PD.crossingChanges_insert_eq D S hc).symm g' g' HEq.rfl
    rw [e1, e2, h₀, sub_self, mul_zero] at e
    exact sub_eq_zero.mp e

/-! ### The target after an exchange -/

/-- The target does not change when the heights of two passages of different crossings between
which no passage lies are exchanged. -/
theorem target_exchange_of_ne {D : PD} {h : D.Dart → ℕ}
    (hinj : ∀ d d', h d = h d' → d' = d ∨ d' = D.opp d) {p q : D.Dart}
    (hadj : ∀ d, ¬ (h p < h d ∧ h d < h q) ∧ ¬ (h q < h d ∧ h d < h p)) (hpq : p.1 ≠ q.1) :
    target D (exchange h (h p) (h q)) = target D h := by
  funext c
  have hfst : ∀ u v : D.Dart, h u = h v → v.1 = u.1 := by
    intro u v huv
    rcases hinj u v huv with rfl | rfl
    · rfl
    · rfl
  have h01 : h (c, 0) ≠ h (c, 1) := by
    intro h'
    rcases hinj _ _ h' with h'' | h''
    · exact absurd (congrArg Prod.snd h'') (show (1 : ZMod 4) ≠ 0 by decide)
    · exact absurd (congrArg Prod.snd h'') (show (1 : ZMod 4) ≠ 0 + 2 by decide)
  have hnot1 : ¬ (h (c, 0) = h p ∧ h (c, 1) = h q) := fun ⟨h1, h2⟩ =>
    hpq ((hfst _ _ h1).trans (hfst _ _ h2).symm)
  have hnot2 : ¬ (h (c, 0) = h q ∧ h (c, 1) = h p) := fun ⟨h1, h2⟩ =>
    hpq ((hfst _ _ h2).trans (hfst _ _ h1).symm)
  have a0 := hadj (c, 0)
  have a1 := hadj (c, 1)
  unfold target exchange
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
  congr 1
  apply propext
  split_ifs <;> omega

/-- The target after the heights of the two passages of a crossing are exchanged: the two
strands at this crossing are exchanged. -/
theorem target_exchange_self {D : PD} {h : D.Dart → ℕ}
    (hinj : ∀ d d', h d = h d' → d' = d ∨ d' = D.opp d) (x : D.Crossing) :
    target D (exchange h (h (x, 0)) (h (x, 1))) =
      Function.update (target D h) x (!target D h x) := by
  funext c
  have hfst : ∀ u v : D.Dart, h u = h v → v.1 = u.1 := by
    intro u v huv
    rcases hinj u v huv with rfl | rfl
    · rfl
    · rfl
  by_cases hc : c = x
  · rw [hc, Function.update_self]
    have h01 : h (x, 0) ≠ h (x, 1) := by
      intro h'
      rcases hinj _ _ h' with h'' | h''
      · exact absurd (congrArg Prod.snd h'') (show (1 : ZMod 4) ≠ 0 by decide)
      · exact absurd (congrArg Prod.snd h'') (show (1 : ZMod 4) ≠ 0 + 2 by decide)
    unfold target exchange
    rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
    rcases lt_or_gt_of_ne h01 with h' | h'
    · simp [h', h'.le]
    · simp [h', h'.le]
  · rw [Function.update_of_ne hc]
    have n0 : ∀ i j, h (c, i) ≠ h (x, j) := fun i j h' => hc (hfst _ _ h').symm
    unfold target exchange
    rw [Equiv.swap_apply_of_ne_of_ne (n0 1 0) (n0 1 1),
      Equiv.swap_apply_of_ne_of_ne (n0 0 0) (n0 0 1)]

/-- In a stacking, two components lie in the same order at any two pairs of their passages. -/
theorem IsStacking.lt_of_lt {D : PD} {k : D.Dart → ℕ} (hk : IsStacking D k) {d₁ d₂ e₁ e₂ : D.Dart}
    (hd : D.componentOf d₂ = D.componentOf d₁) (he : D.componentOf e₂ = D.componentOf e₁)
    (hne : D.componentOf e₁ ≠ D.componentOf d₁) (hlt : k d₁ < k e₁) : k d₂ < k e₂ := by
  have h1 : k d₂ < k e₁ := hk.separated d₁ d₂ e₁ hd hne hlt
  by_contra hcon
  have hne' : k d₂ ≠ k e₂ := by
    intro h'
    rcases hk.injective _ _ h' with h'' | h''
    · rw [h''] at he
      exact hne (he.symm.trans hd)
    · rw [h'', PD.componentOf_opp] at he
      exact hne (he.symm.trans hd)
  have h2 : k e₂ < k d₂ := by omega
  have h3 : k e₁ < k d₂ := hk.separated e₂ e₁ d₂ he.symm
    (fun h' => hne (he.symm.trans (h'.symm.trans hd))) h2
  omega

/-- If the heights of a stacking with the two passages of a crossing exchanged are again a
stacking, then the crossing is a crossing of a component with itself. -/
theorem componentOf_eq_of_exchange {D : PD} {h : D.Dart → ℕ} (hne : ∀ d, D.edge d ≠ D.opp d)
    {x : D.Crossing} (hh : IsStacking D h)
    (hh' : IsStacking D (exchange h (h (x, 0)) (h (x, 1)))) :
    D.componentOf (x, 0) = D.componentOf (x, 1) := by
  by_contra hC
  have hfst : ∀ u v : D.Dart, h u = h v → D.componentOf v = D.componentOf u := by
    intro u v huv
    rcases hh.injective u v huv with rfl | rfl
    · rfl
    · exact PD.componentOf_opp _ _
  have hself : ∀ u : D.Dart, h (D.edge u) ≠ h u := by
    intro u h'
    rcases hh.injective _ _ h' with h'' | h''
    · exact D.edge_ne u h''.symm
    · exact hne (D.edge u) (by rw [D.edge_edge]; exact h'')
  -- the heights of the neighbours of the two passages do not move
  have hf0 : h (D.edge (x, 0)) ≠ h (x, 0) := hself _
  have hf1 : h (D.edge (x, 0)) ≠ h (x, 1) := fun h' =>
    hC ((hfst _ _ h').trans (PD.componentOf_edge D (x, 0))).symm
  have he1 : h (D.edge (x, 1)) ≠ h (x, 1) := hself _
  have he0 : h (D.edge (x, 1)) ≠ h (x, 0) := fun h' =>
    hC ((hfst _ _ h').trans (PD.componentOf_edge D (x, 1)))
  have ef : exchange h (h (x, 0)) (h (x, 1)) (D.edge (x, 0)) = h (D.edge (x, 0)) :=
    Equiv.swap_apply_of_ne_of_ne hf0 hf1
  have ee : exchange h (h (x, 0)) (h (x, 1)) (D.edge (x, 1)) = h (D.edge (x, 1)) :=
    Equiv.swap_apply_of_ne_of_ne he0 he1
  have ep : exchange h (h (x, 0)) (h (x, 1)) (x, 0) = h (x, 1) := Equiv.swap_apply_left _ _
  have eq : exchange h (h (x, 0)) (h (x, 1)) (x, 1) = h (x, 0) := Equiv.swap_apply_right _ _
  have h01 : h (x, 0) ≠ h (x, 1) := fun h' => hC (hfst _ _ h').symm
  rcases lt_or_gt_of_ne h01 with hlt | hlt
  · have k1 := hh.lt_of_lt (PD.componentOf_edge D (x, 0)) (PD.componentOf_edge D (x, 1))
      (fun h' => hC h'.symm) hlt
    have k2 := hh'.lt_of_lt (PD.componentOf_edge D (x, 1)) (PD.componentOf_edge D (x, 0)) hC
      (by rw [ep, eq]; exact hlt)
    rw [ef, ee] at k2
    omega
  · have k1 := hh.lt_of_lt (PD.componentOf_edge D (x, 1)) (PD.componentOf_edge D (x, 0)) hC hlt
    have k2 := hh'.lt_of_lt (PD.componentOf_edge D (x, 0)) (PD.componentOf_edge D (x, 1))
      (fun h' => hC h'.symm) (by rw [ep, eq]; exact hlt)
    rw [ef, ee] at k2
    omega

/-! ### The exchange of the two strands of a crossing -/

/-- The identity between the values of the four diagrams at a crossing of a component with
itself: the smoothing that respects the directions has one component more, and the sum of the
signs of the crossings of a component with itself drops by the sign of the crossing in both
smoothings. -/
theorem anchor_identity {κ : R} (hκ : κ * κ = 1) {a : Rˣ} {z d : R}
    (hz : z * (d - κ) = (a : R) - κ * ((a⁻¹ : Rˣ) : R)) (w : ℤ) (k : ℕ) (hk : 0 < k)
    (s : ℤ) (b₁ : Bool) (hs : (s = 1 ∧ b₁ = false) ∨ (s = -1 ∧ b₁ = true))
    (wsw wF wT : ℤ) (kF kT : ℕ) (hwsw : wsw = w - 2 * s) (hwF : wF = w - s) (hwT : wT = w - s)
    (hkF : kF = if b₁ = false then k + 1 else k) (hkT : kT = if b₁ = true then k + 1 else k) :
    ((a ^ w : Rˣ) : R) * d ^ (k - 1) =
      κ * (((a ^ wsw : Rˣ) : R) * d ^ (k - 1)) +
        z * (((a ^ wF : Rˣ) : R) * d ^ (kF - 1) - κ * (((a ^ wT : Rˣ) : R) * d ^ (kT - 1))) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have haa : (a : R) * ((a⁻¹ : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · subst hwsw hwF hwT hkF hkT
    have e1 : ((a ^ (w - 2 * 1) : Rˣ) : R) = ((a ^ w : Rˣ) : R) * ((a⁻¹ : Rˣ) : R) *
        ((a⁻¹ : Rˣ) : R) := by
      rw [← Units.val_mul, ← Units.val_mul]
      congr 1
      rw [show w - 2 * 1 = w + (-1) + (-1) by ring, zpow_add, zpow_add, zpow_neg_one]
    have e2 : ((a ^ (w - 1) : Rˣ) : R) = ((a ^ w : Rˣ) : R) * ((a⁻¹ : Rˣ) : R) := by
      rw [← Units.val_mul]
      congr 1
      rw [show w - 1 = w + (-1) by ring, zpow_add, zpow_neg_one]
    simp only [if_true, Bool.false_eq_true, if_false, Nat.add_sub_cancel]
    rw [e1, e2, pow_succ]
    linear_combination (-(((a ^ w : Rˣ) : R) * ((a⁻¹ : Rˣ) : R) * d ^ k)) * hz -
      (((a ^ w : Rˣ) : R) * d ^ k) * haa
  · subst hwsw hwF hwT hkF hkT
    have e1 : ((a ^ (w - 2 * -1) : Rˣ) : R) = ((a ^ w : Rˣ) : R) * (a : R) * (a : R) := by
      rw [← Units.val_mul, ← Units.val_mul]
      congr 1
      rw [show w - 2 * -1 = w + 1 + 1 by ring, zpow_add, zpow_add, zpow_one]
    have e2 : ((a ^ (w - -1) : Rˣ) : R) = ((a ^ w : Rˣ) : R) * (a : R) := by
      rw [← Units.val_mul]
      congr 1
      rw [show w - -1 = w + 1 by ring, zpow_add, zpow_one]
    simp only [if_true, Bool.true_eq_false, if_false, Nat.add_sub_cancel]
    rw [e1, e2, pow_succ]
    linear_combination (κ * ((a ^ w : Rˣ) : R) * (a : R) * d ^ k) * hz -
      (κ * κ * ((a ^ w : Rˣ) : R) * d ^ k) * haa -
      (((a ^ w : Rˣ) : R) * d ^ k - z * ((a ^ w : Rˣ) : R) * (a : R) * d ^ k) * hκ

/-- **The exchange of the two strands of a crossing of a standard diagram.**  Let the diagram
`E`, with `n + 1` crossings, agree at every crossing with the target of a stacking `h`, and let
`x` be a crossing of a component with itself whose two passages are neighbours in height.  Then
the value of `E` computed towards the target with the strands at `x` exchanged is the value of
`E` computed towards the target. -/
theorem descent_update_of_standard {κ : R} (hκ : κ * κ = 1) {a : Rˣ} {z d : R}
    (hz : z * (d - κ) = (a : R) - κ * ((a⁻¹ : Rˣ) : R)) {n : ℕ} (hG : Good κ a z d n)
    {E : PD} (hE : E.IsPlanar) (hn : E.numCrossings = n + 1) {h : E.Dart → ℕ}
    (hh : IsStacking E h) (hstd : ∀ c, E.oddOver c = target E h c) {x : E.Crossing}
    (hself : E.componentOf (x, 0) = E.componentOf (x, 1)) (hadj : IsAdjacent E h x) :
    descent κ a z d (value κ a z d) E (target E h) =
      descent κ a z d (value κ a z d) E (Function.update (target E h) x (!target E h x)) := by
  have hQ : ∀ F : PD, F.IsPlanar → F.numCrossings + 1 = n + 1 → ∀ c : F.Crossing,
      value κ a z d F = κ * value κ a z d (switch F c) +
        z * (value κ a z d (F.resolve c false) - κ * value κ a z d (F.resolve c true)) :=
    fun F hF hFn c => hG.skein hκ exists_isStacking F.numCrossings F hF rfl (by omega) c
  have hbad : badSet E (target E h) = ∅ := by
    ext c
    simp [mem_badSet, hstd c]
  have hbad' : badSet (switch E x) (Function.update (target E h) x (!target E h x)) = ∅ := by
    ext c
    rw [mem_badSet, oddOver_switch]
    by_cases hc : c = x
    · rw [hc]
      simp [hstd x]
    · simp [hc, hstd c]
  have hres : ∀ b, value κ a z d (E.resolve x b) =
      ((a ^ selfWrithe (E.resolve x b) : Rˣ) : R) * d ^ ((E.resolve x b).numComponentsB - 1) := by
    intro b
    have hnb : (E.resolve x b).numCrossings ≤ n := by
      show E.numCrossings - 1 ≤ n
      omega
    rw [← hG.indep (E.resolve x b) (hE.resolve x b) hnb _ (hh.resolve hE hadj b)]
    apply descent_of_empty
    ext c
    rw [mem_badSet, target_resolve]
    have : (E.resolve x b).oddOver c = E.oddOver (PD.skip x c) := rfl
    simp [this, hstd]
  rw [descent_of_empty κ a z d _ E _ hbad,
    descent_skein κ hκ a z d _ (n + 1) hQ E hE hn _ x,
    descent_of_empty κ a z d _ (switch E x) _ hbad', hres false, hres true]
  obtain ⟨o⟩ := E.nonempty_orientation
  have hN := And.intro (Descent.numComponents_resolve_orientedState_of_componentOf_eq o hself)
    (Descent.numComponents_resolve_not_orientedState_of_componentOf_eq o hself)
  have hk : 0 < E.numComponentsB := by
    rw [← E.card_component]
    exact Fintype.card_pos_iff.mpr ⟨E.componentOf (x, 0)⟩
  refine anchor_identity hκ hz (selfWrithe E) E.numComponentsB hk
    (E.sign o x) (E.orientedState o x) ?_ _ _ _ _ _ (selfWrithe_switch hself o)
    (selfWrithe_resolve hE hh hstd hself (fun b => hh.resolve hE hadj b) o false)
    (selfWrithe_resolve hE hh hstd hself (fun b => hh.resolve hE hadj b) o true) ?_ ?_
  · unfold PD.sign
    rw [E.orientedState_apply o x]
    cases o.out (x, 0) <;> cases o.out (x, 1) <;> cases E.oddOver x <;> simp
  · cases hb : E.orientedState o x
    · rw [hb] at hN
      simpa using hN.1
    · rw [hb] at hN
      simpa using hN.2
  · cases hb : E.orientedState o x
    · rw [hb] at hN
      simpa using hN.2
    · rw [hb] at hN
      simpa using hN.1

/-- **The exchange of the two strands of a crossing.**  Let `h` be a stacking of a planar
diagram `D` with `n + 1` crossings and `x` a crossing of a component with itself whose two
passages are neighbours in height.  Then the value of `D` computed towards the target of `h`
is its value computed towards that target with the two strands at `x` exchanged. -/
theorem descent_update_of_isAdjacent {κ : R} (hκ : κ * κ = 1) {a : Rˣ} {z d : R}
    (hz : z * (d - κ) = (a : R) - κ * ((a⁻¹ : Rˣ) : R)) {n : ℕ} (hG : Good κ a z d n)
    {D : PD} (hD : D.IsPlanar) (hn : D.numCrossings = n + 1) {h : D.Dart → ℕ}
    (hh : IsStacking D h) {x : D.Crossing}
    (hself : D.componentOf (x, 0) = D.componentOf (x, 1)) (hadj : IsAdjacent D h x) :
    descent κ a z d (value κ a z d) D (target D h) =
      descent κ a z d (value κ a z d) D (Function.update (target D h) x (!target D h x)) := by
  have hQ : ∀ F : PD, F.IsPlanar → F.numCrossings + 1 = n + 1 → ∀ c : F.Crossing,
      value κ a z d F = κ * value κ a z d (switch F c) +
        z * (value κ a z d (F.resolve c false) - κ * value κ a z d (F.resolve c true)) :=
    fun F hF hFn c => hG.skein hκ exists_isStacking F.numCrossings F hF rfl (by omega) c
  refine descent_eq_of_crossingChanges hκ a z d _ (n + 1) hQ D hD hn _ _
    (badSet D (target D h)) ?_
  have hst : IsStacking (D.crossingChanges (badSet D (target D h))) h :=
    ⟨hh.opp, hh.injective, hh.unimodal, hh.separated⟩
  refine descent_update_of_standard hκ hz hG ((PD.crossingChanges_isPlanar_iff D _).2 hD) hn hst
    (fun c => ?_) hself hadj
  rw [PD.oddOver_crossingChanges]
  have hc : c ∈ badSet D (target D h) ↔ D.oddOver c ≠ target D h c := mem_badSet
  by_cases hm : c ∈ badSet D (target D h)
  · rw [if_pos hm]
    have h1 := hc.1 hm
    revert h1
    show D.oddOver c ≠ target D h c → (!D.oddOver c) = target D h c
    cases D.oddOver c <;> cases target D h c <;> simp
  · rw [if_neg hm]
    have h1 : ¬ D.oddOver c ≠ target D h c := fun h' => hm (hc.2 h')
    exact not_not.mp h1

/-- The values computed towards the targets of two stackings that differ by one exchange of the
heights of two passages between which no passage lies are the same. -/
theorem descent_eq_of_exchange {κ : R} (hκ : κ * κ = 1) {a : Rˣ} {z d : R}
    (hz : z * (d - κ) = (a : R) - κ * ((a⁻¹ : Rˣ) : R)) {n : ℕ} (hG : Good κ a z d n)
    {D : PD} (hD : D.IsPlanar) (hn : D.numCrossings = n + 1) {h h' : D.Dart → ℕ}
    (hex : Exchange D h h') :
    descent κ a z d (value κ a z d) D (target D h) =
      descent κ a z d (value κ a z d) D (target D h') := by
  obtain ⟨hh, hh', p, q, hadj, rfl⟩ := hex
  change IsStacking D (exchange h (h p) (h q)) at hh'
  change descent κ a z d (value κ a z d) D (target D h) =
    descent κ a z d (value κ a z d) D (target D (exchange h (h p) (h q)))
  by_cases hpq : p.1 = q.1
  · by_cases hheq : h p = h q
    · rw [hheq]
      unfold exchange
      simp [Equiv.swap_self]
    · obtain ⟨x, i⟩ := p
      obtain ⟨x', j⟩ := q
      obtain rfl : x = x' := hpq
      have h2 : h (x, 2) = h (x, 0) := hh.opp (x, 0)
      have h3 : h (x, 3) = h (x, 1) := hh.opp (x, 1)
      have hcases : ∀ k : ZMod 4, h (x, k) = h (x, 0) ∨ h (x, k) = h (x, 1) := by
        intro k
        have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by revert k; decide
        rcases hk with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inl h2
        · exact Or.inr h3
      have hsw : exchange h (h (x, i)) (h (x, j)) = exchange h (h (x, 0)) (h (x, 1)) := by
        rcases hcases i with hi | hi <;> rcases hcases j with hj | hj
        · exact absurd (hi.trans hj.symm) hheq
        · rw [hi, hj]
        · rw [hi, hj]
          unfold exchange
          rw [Equiv.swap_comm]
        · exact absurd (hi.trans hj.symm) hheq
      have hadj' : IsAdjacent D h x := by
        intro d'
        have := hadj d'
        rcases hcases i with hi | hi <;> rcases hcases j with hj | hj
        · exact absurd (hi.trans hj.symm) hheq
        · rw [hi, hj] at this hheq
          omega
        · rw [hi, hj] at this hheq
          omega
        · exact absurd (hi.trans hj.symm) hheq
      rw [hsw] at hh' ⊢
      have hself := componentOf_eq_of_exchange (fun d' => hD.edge_ne_opp d') hh hh'
      rw [target_exchange_self hh.injective x]
      exact descent_update_of_isAdjacent hκ hz hG hD hn hh hself hadj'
  · rw [target_exchange_of_ne hh.injective hadj hpq]

/-- **Exchanges do not change the value.**  The values of a planar diagram with `n + 1`
crossings computed towards the targets of two stackings that are joined by a chain of exchanges
of the heights of two passages between which no passage lies are the same. -/
theorem descent_eq_of_exchange_chain {κ : R} (hκ : κ * κ = 1) {a : Rˣ} {z d : R}
    (hz : z * (d - κ) = (a : R) - κ * ((a⁻¹ : Rˣ) : R)) {n : ℕ} (hG : Good κ a z d n)
    {D : PD} (hD : D.IsPlanar) (hn : D.numCrossings = n + 1) {h h' : D.Dart → ℕ}
    (hch : Relation.ReflTransGen (Exchange D) h h') :
    descent κ a z d (value κ a z d) D (target D h) =
      descent κ a z d (value κ a z d) D (target D h') := by
  induction hch with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (descent_eq_of_exchange hκ hz hG hD hn hstep)
end KauffmanDescent

end LinkPoly
