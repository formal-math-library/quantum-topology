/-
The heights of the alternating enhanced states of a diagram in terms of linking numbers.
-/
import Canon.Lemmas.Diagram.ComponentEquiv
import Canon.Lemmas.Diagram.PresentsLinking
import Canon.Lemmas.Lee.Oriented
import Canon.Lemmas.Lee.Pattern

/-!
# Heights of Lee's generators

The alternating enhanced states of an oriented planar diagram of a link `L` with `k` components are
in bijection with the subsets `S` of the components: reversing the components in `S` changes the
oriented state at the crossings between `S` and its complement.  Hence the homological degree of
such a state is `∑ lk(i, j)` over the ordered pairs `(i, j)` separated by `S`, that is
`2 * lk(S, Sᶜ)`.  So the number of Lee's generators in each homological degree depends only on the
linking numbers.

## Main results

* `KhovanovB.EnhancedState.IsAlternating.state_eq_bne_altDiff`: the state of an alternating
  enhanced state from another one and the components on which they differ;
* `KhovanovB.exists_alternatingEquiv_height`: the bijection and the heights;
* `KhovanovB.card_alternating_height_eq`: the generators of a degree and the sublinks of a
  linking number with the complement;
* `KhovanovB.card_alternating_height_congr`: links with as many sublinks of each linking number
  with the complement have as many generators in each homological degree.
-/

open scoped Manifold

namespace KhovanovB

open Diagram Diagram.PD

variable {D : PD}

/-- Two alternating enhanced states have different states at a crossing exactly when the set of
components on which their colours differ contains one of the two strands there and not the
other. -/
theorem EnhancedState.IsAlternating.state_eq_bne_altDiff
    (x y : {x : EnhancedState D // x.IsAlternating}) (c : D.Crossing) :
    y.1.state c = (x.1.state c != decide
      (altDiff D.isNumbering_edgeComponent x y (D.componentOf (c, 0)) ≠
        altDiff D.isNumbering_edgeComponent x y (D.componentOf (c, 1)))) := by
  have h0 : D.edgeComponent (D.edgeOf (c, 0)) = D.componentOf (c, 0) := rfl
  have h1 : D.edgeComponent (D.edgeOf (c, 1)) = D.componentOf (c, 1) := rfl
  rw [x.2.state_apply c, y.2.state_apply c, ← h0, ← h1, altDiff_comp, altDiff_comp]
  cases x.1.colour (D.edgeOf (c, 0)) <;> cases x.1.colour (D.edgeOf (c, 1)) <;>
    cases y.1.colour (D.edgeOf (c, 0)) <;> cases y.1.colour (D.edgeOf (c, 1)) <;>
      cases D.isOver (c, 0) <;> decide

/-- The oriented state gives the smoothing `1` exactly to the negative crossings. -/
theorem sign_eq_ite_orientedState (o : D.Orientation) (c : D.Crossing) :
    D.sign o c = if D.orientedState o c = true then -1 else 1 := by
  rw [D.orientedState_apply o c]
  unfold PD.sign
  cases o.out (c, 0) <;> cases o.out (c, 1) <;> cases D.oddOver c <;> rfl

/-- The height of an alternating enhanced state, less the number of negative crossings, is the sum
of the signs of the crossings at which its set of reversed components meets the complement. -/
theorem height_sub_negative_eq_sum_sign (o : D.Orientation)
    (x y : {x : EnhancedState D // x.IsAlternating}) (hx : x.1.state = D.orientedState o) :
    y.1.height - ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) =
      ∑ c : D.Crossing, if altDiff D.isNumbering_edgeComponent x y (D.componentOf (c, 0)) ≠
        altDiff D.isNumbering_edgeComponent x y (D.componentOf (c, 1)) then D.sign o c else 0 := by
  classical
  unfold EnhancedState.height
  rw [← Finset.sum_boole, ← Finset.sum_boole, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [EnhancedState.IsAlternating.state_eq_bne_altDiff x y c, hx, sign_eq_ite_orientedState o c]
  by_cases h : altDiff D.isNumbering_edgeComponent x y (D.componentOf (c, 0)) ≠
      altDiff D.isNumbering_edgeComponent x y (D.componentOf (c, 1))
  · rw [if_pos h, decide_eq_true h]
    cases D.orientedState o c <;> simp
  · rw [if_neg h, decide_eq_false h]
    cases D.orientedState o c <;> simp

/-- **Lee's generators of a diagram of a link.**  For an oriented planar diagram of a link with `k`
components the alternating enhanced states correspond to the functions `ι : Fin k → ZMod 2`, and
the homological degree of a state is the sum of the linking numbers over the ordered pairs of
components that `ι` tells apart. -/
theorem exists_alternatingEquiv_height (hD : D.IsPlanar) {o : D.Orientation} {k : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (h : D.IsDiagramOf o L) :
    ∃ Φ : {x : EnhancedState D // x.IsAlternating} ≃ (Fin k → ZMod 2),
      ∀ x, x.1.height - ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) =
        ∑ i, ∑ j, if Φ x i ≠ Φ x j then L.linkingNumber i j else 0 := by
  classical
  obtain ⟨P, ⟨comp, par, hm⟩, L', hiso, hproj⟩ := h
  obtain ⟨e, he⟩ := hm.exists_componentEquiv
  obtain ⟨x₀, hx₀⟩ := exists_isAlternating_orientedState hD o
  have hbij : Function.Bijective fun y : {x : EnhancedState D // x.IsAlternating} =>
      fun i => altDiff D.isNumbering_edgeComponent x₀ y (e.symm i) := by
    constructor
    · intro y y' hyy
      refine eq_of_altDiff_eq_zero D.isNumbering_edgeComponent ?_
      funext a
      have h1 := congrFun hyy (e a)
      simp only [e.symm_apply_apply] at h1
      have h2 := congrFun (altDiff_add D.isNumbering_edgeComponent x₀ y y') a
      rw [Pi.add_apply, ← h1] at h2
      simpa using h2
    · intro ι
      obtain ⟨y, hy⟩ := exists_altDiff_eq D.isNumbering_edgeComponent x₀ (fun a => ι (e a))
      exact ⟨y, funext fun i => by simp [hy]⟩
  refine ⟨Equiv.ofBijective _ hbij, fun y => ?_⟩
  rw [height_sub_negative_eq_sum_sign o x₀ y hx₀]
  simp only [Equiv.ofBijective_apply]
  let f : Fin k → ZMod 2 := fun i => altDiff D.isNumbering_edgeComponent x₀ y (e.symm i)
  have hf : ∀ d, altDiff D.isNumbering_edgeComponent x₀ y (D.componentOf d) = f (comp d) := by
    intro d
    simp only [f, ← he d, e.symm_apply_apply]
  have hlk : ∀ i j : Fin k, (if f i ≠ f j then L.linkingNumber i j else 0) =
      ∑ c : D.Crossing, if comp (c, if D.oddOver c then 1 else 0) = i ∧
        comp (c, if D.oddOver c then 0 else 1) = j then
          (if f i ≠ f j then D.sign o c else 0) else 0 := by
    intro i j
    by_cases hij : f i ≠ f j
    · rw [if_pos hij, hiso.linkingNumber_eq, ← hm.sum_sign_over_eq hproj
        (fun h' => hij (congrArg f h')), Finset.sum_filter]
      exact Finset.sum_congr rfl fun c _ => by rw [if_pos hij]
    · rw [if_neg hij]
      refine (Finset.sum_eq_zero fun c _ => ?_).symm
      simp [hij]
  show _ = ∑ i, ∑ j, if f i ≠ f j then L.linkingNumber i j else 0
  simp only [hlk]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single (comp (c, if D.oddOver c then 1 else 0))
      (fun i _ hi => Finset.sum_eq_zero fun j _ => if_neg fun hc => hi hc.1.symm)
      (fun hi => absurd (Finset.mem_univ _) hi),
    Finset.sum_eq_single (comp (c, if D.oddOver c then 0 else 1))
      (fun j _ hj => if_neg fun hc => hj hc.2.symm) (fun hj => absurd (Finset.mem_univ _) hj),
    hf, hf, if_pos (And.intro (Eq.refl (comp (c, if D.oddOver c then 1 else 0)))
      (Eq.refl (comp (c, if D.oddOver c then 0 else 1))))]
  by_cases ho : D.oddOver c = true
  · rw [if_pos ho, if_pos ho]
    exact if_congr ne_comm rfl rfl
  · rw [if_neg ho, if_neg ho]

/-- The alternating enhanced states of homological degree `i` correspond to the sublinks whose
linking number with the complement is half of `i`. -/
theorem card_alternating_height_eq (hD : D.IsPlanar) {o : D.Orientation} {k : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (h : D.IsDiagramOf o L) (i : ℤ) :
    Nat.card {x : {x : EnhancedState D // x.IsAlternating} //
        x.1.height - ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) = i} =
      Nat.card {S : Finset (Fin k) // 2 * ∑ a ∈ S, ∑ b ∈ Sᶜ, L.linkingNumber a b = i} := by
  classical
  obtain ⟨Φ, hΦ⟩ := exists_alternatingEquiv_height hD h
  let E : (Fin k → ZMod 2) ≃ Finset (Fin k) :=
    { toFun := fun f => Finset.univ.filter fun a => f a = 1
      invFun := fun S a => if a ∈ S then 1 else 0
      left_inv := fun f => funext fun a => by
        rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (f a) with h | h <;> simp [h]
      right_inv := fun S => Finset.ext fun a => by
        by_cases ha : a ∈ S <;> simp [ha] }
  refine Nat.card_congr ((Φ.trans E).subtypeEquiv fun x => ?_)
  suffices hsum : ∀ f : Fin k → ZMod 2, (∑ a, ∑ b, if f a ≠ f b then L.linkingNumber a b else 0) =
      2 * ∑ a ∈ E f, ∑ b ∈ (E f)ᶜ, L.linkingNumber a b by
    rw [hΦ, hsum]
    rfl
  intro f
  set S := E f with hS
  have hne : ∀ a b, f a ≠ f b ↔ (a ∈ S ↔ b ∉ S) := fun a b => by
    simp only [hS, E, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (f a) with ha | ha <;>
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (f b) with hb | hb <;> simp [ha, hb]
  have e1 : ∀ a ∈ S, (∑ b, if f a ≠ f b then L.linkingNumber a b else 0) =
      ∑ b ∈ Sᶜ, L.linkingNumber a b := fun a ha => by
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (Finset.ext fun b => by simp [hne, ha]) fun _ _ => rfl
  have e2 : ∀ a ∈ Sᶜ, (∑ b, if f a ≠ f b then L.linkingNumber a b else 0) =
      ∑ b ∈ S, L.linkingNumber a b := fun a ha => by
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (Finset.ext fun b => by simp [hne, Finset.mem_compl.1 ha]) fun _ _ => rfl
  rw [← Finset.sum_add_sum_compl S, Finset.sum_congr rfl e1, Finset.sum_congr rfl e2,
    Finset.sum_comm (s := Sᶜ), two_mul]
  exact congrArg _ (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    L.linkingNumber_symm b a)

/-- **The linking numbers determine the degrees of Lee's generators.**  Oriented planar diagrams of
two links with, for each integer, as many sublinks of that linking number with the complement have
the same number of alternating enhanced states in every homological degree. -/
theorem card_alternating_height_congr {D' : PD} (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    {o : D.Orientation} {o' : D'.Orientation} {k k' : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
    {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k'}
    (h : D.IsDiagramOf o L) (h' : D'.IsDiagramOf o' L')
    (hlk : ∀ c : ℤ, Nat.card {S : Finset (Fin k) // ∑ a ∈ S, ∑ b ∈ Sᶜ, L.linkingNumber a b = c} =
      Nat.card {S : Finset (Fin k') // ∑ a ∈ S, ∑ b ∈ Sᶜ, L'.linkingNumber a b = c}) (i : ℤ) :
    Nat.card {x : {x : EnhancedState D // x.IsAlternating} //
        x.1.height - ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) = i} =
      Nat.card {x : {x : EnhancedState D' // x.IsAlternating} //
        x.1.height - ((Finset.univ.filter fun c => D'.sign o' c = -1).card : ℤ) = i} := by
  rw [card_alternating_height_eq hD h, card_alternating_height_eq hD' h']
  rcases Int.even_or_odd i with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · simp only [← two_mul, mul_right_inj' (two_ne_zero' ℤ)]
    exact hlk c
  · rw [Nat.card_eq_zero.2 (Or.inl ⟨fun S => by omega⟩),
      Nat.card_eq_zero.2 (Or.inl ⟨fun S => by omega⟩)]

end KhovanovB
