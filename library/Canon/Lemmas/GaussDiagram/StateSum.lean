/-
The state sum of a Gauss diagram and the Jones state sum of a code of the same plane diagram.
-/
import Canon.GaussDiagram.States
import Canon.LinkPoly.Jones
import Canon.Lemmas.GaussDiagram.ReadOff
import Canon.Lemmas.Diagram.CircleCount
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Khovanov.JonesStateSum
import Canon.Lemmas.LinkPoly.StateSumBridge

/-!
# The state sum of a Gauss diagram is the Jones state sum

Let `(P, o)` be an oriented code and `G` a Gauss diagram whose arrows are the crossings of `P`,
through a bijection `e` that respects the signs, the step from a passage to the next one along
the curves, and the number of curves without crossings.  Then the doubling of the chords of `G`
prescribed by a state is the smoothing of `P` in which a crossing gets the smoothing that
respects the directions exactly when the state is `1` on its arrow, so that the numbers of closed
curves agree and the two state sums are the same.

* `GaussDiagramB.dartSide`: the bijection from the darts of the code to the sides of the arrow
  ends.
* `GaussDiagramB.numCircles_eq_stateCircles`: the circles of corresponding states.
* `GaussDiagramB.jones_eq_sum_states_of_equiv`: the Jones polynomial of the code as the state sum
  of the Gauss diagram.
* `GaussDiagramB.jones_eq_sum_states_of_presents`: the same for a Gauss diagram and a code of one
  plane diagram.
-/

open scoped Manifold

namespace GaussDiagramB

open Diagram Reidemeister LaurentPolynomial

variable {n : ℕ} {P : PD} {o : P.Orientation} {G : GaussDiagramB n}
  {e : P.Crossing ≃ Fin G.arrows}

/-- The side of an arrow end at which a dart of an oriented code sits, when the arrows of the
Gauss diagram `G` are the crossings of the code through `e`: a dart of the upper strand at a
crossing sits at the tail of its arrow and a dart of the lower strand at the head, after the end
if the strand leaves the crossing along the dart and before it otherwise. -/
def dartSide (P : PD) (o : P.Orientation) (G : GaussDiagramB n) (e : P.Crossing ≃ Fin G.arrows) :
    P.Dart ≃ (Fin G.arrows × Bool) × Bool where
  toFun d := ((e d.1, !P.isOver d), o.out d)
  invFun x :=
    if x.2 then pdOutDart P o (e.symm x.1.1, !x.1.2) else pdInDart P o (e.symm x.1.1, !x.1.2)
  left_inv d := by
    cases h : o.out d
    · have h1 := pdInDart_pdPassage P o d h
      simpa [pdPassage, h] using h1
    · have h1 := pdOutDart_pdPassage P o d h
      simpa [pdPassage, h] using h1
  right_inv x := by
    obtain ⟨⟨a, b⟩, b'⟩ := x
    cases b'
    · have h1 := pdPassage_pdInDart P o (e.symm a, !b)
      have h2 := out_pdInDart P o (e.symm a, !b)
      have h3 : (pdInDart P o (e.symm a, !b)).1 = e.symm a := congrArg Prod.fst h1
      have h4 : P.isOver (pdInDart P o (e.symm a, !b)) = !b := congrArg Prod.snd h1
      simp [h2, h3, h4]
    · have h1 := pdPassage_pdOutDart P o (e.symm a, !b)
      have h2 := out_pdOutDart P o (e.symm a, !b)
      have h3 : (pdOutDart P o (e.symm a, !b)).1 = e.symm a := congrArg Prod.fst h1
      have h4 : P.isOver (pdOutDart P o (e.symm a, !b)) = !b := congrArg Prod.snd h1
      simp [h2, h3, h4]

/-- The arc of the code that leaves a crossing along a dart is the arc of the circle after the
arrow end of that dart. -/
theorem arcPerm_dartSide_of_out
    (hnxt : ∀ q : P.Crossing × Bool, G.next (e q.1, !q.2) =
      (e ((gaussOfPD P o).nxt q).1, !((gaussOfPD P o).nxt q).2))
    (d : P.Dart) (h : o.out d = true) :
    G.arcPerm (dartSide P o G e d) = dartSide P o G e (P.edge d) := by
  have h1 := hnxt (pdPassage P d)
  rw [gaussOfPD_nxt_pdPassage P o d h] at h1
  have h2 : o.out (P.edge d) = false := by rw [o.out_edge, h]; rfl
  show G.arcPerm ((e d.1, !P.isOver d), o.out d) =
    ((e (P.edge d).1, !P.isOver (P.edge d)), o.out (P.edge d))
  rw [h, h2]
  show (G.next (e d.1, !P.isOver d), false) = _
  rw [show G.next (e d.1, !P.isOver d) = (e (P.edge d).1, !P.isOver (P.edge d)) from h1]

/-- The arcs of the code are the arcs of the circles between consecutive arrow ends. -/
theorem arcPerm_dartSide
    (hnxt : ∀ q : P.Crossing × Bool, G.next (e q.1, !q.2) =
      (e ((gaussOfPD P o).nxt q).1, !((gaussOfPD P o).nxt q).2))
    (d : P.Dart) : G.arcPerm (dartSide P o G e d) = dartSide P o G e (P.edge d) := by
  cases h : o.out d
  · have h' : o.out (P.edge d) = true := by rw [o.out_edge, h]; rfl
    have h1 := arcPerm_dartSide_of_out hnxt (P.edge d) h'
    rw [P.edge_edge] at h1
    rw [← h1]
    exact G.arcPerm.left_inv _
  · exact arcPerm_dartSide_of_out hnxt d h

/-- The doubling of the chords prescribed by a state of the Gauss diagram is the smoothing of the
code that gives a crossing the `B`-smoothing exactly when the state differs from the sign on its
arrow. -/
theorem doublePerm_dartSide (hsgn : ∀ c, G.sign (e c) = 1 ↔ (gaussOfPD P o).sgn c = true)
    (s : G.State) (d : P.Dart) :
    G.doublePerm s (dartSide P o G e d) =
      dartSide P o G e (P.smooth (fun c => decide (s (e c) ≠ G.sign (e c))) d) := by
  obtain ⟨c, i⟩ := d
  have h2 : (P.smooth (fun c => decide (s (e c) ≠ G.sign (e c))) (c, i)).1 = c :=
    P.smooth_fst _ (c, i)
  have h3 : P.isOver (P.smooth (fun c => decide (s (e c) ≠ G.sign (e c))) (c, i)) =
      !P.isOver (c, i) := by
    unfold PD.smooth
    split_ifs
    · exact P.isOver_rot c i
    · exact P.isOver_sub_one c i
  have h4 : o.out (P.smooth (fun c => decide (s (e c) ≠ G.sign (e c))) (c, i)) =
      (o.out (c, i) == (((o.out (c, 0) == o.out (c, 1)) != P.oddOver c) ==
        decide (s (e c) ≠ G.sign (e c)))) :=
    PD.out_smooth P o c (decide (s (e c) ≠ G.sign (e c))) i
  have hs := hsgn c
  rw [gaussOfPD_sgn] at hs
  show ((e c, !!P.isOver (c, i)), if s (e c) = 1 then !o.out (c, i) else o.out (c, i)) =
    ((e (P.smooth _ (c, i)).1, !P.isOver (P.smooth _ (c, i))), o.out (P.smooth _ (c, i)))
  rw [h2, h3, h4]
  refine Prod.ext rfl ?_
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  show (if s (e c) = 1 then !o.out (c, i) else o.out (c, i)) = _
  rcases Int.units_eq_one_or (s (e c)) with h5 | h5 <;>
    rcases Int.units_eq_one_or (G.sign (e c)) with h6 | h6
  · have hb := hs.1 h6
    rw [h5, h6, hb]
    cases o.out (c, i) <;> rfl
  · have hb : ((o.out (c, 0) == o.out (c, 1)) != P.oddOver c) = false := by
      by_contra hcon
      exact hne (h6 ▸ hs.2 (by simpa using hcon))
    rw [h5, h6, hb]
    cases o.out (c, i) <;> rfl
  · have hb := hs.1 h6
    rw [h5, h6, hb]
    cases o.out (c, i) <;> rfl
  · have hb : ((o.out (c, 0) == o.out (c, 1)) != P.oddOver c) = false := by
      by_contra hcon
      exact hne (h6 ▸ hs.2 (by simpa using hcon))
    rw [h5, h6, hb]
    cases o.out (c, i) <;> rfl

/-- **Corresponding states have the same number of closed curves.**  If the arrows of the Gauss
diagram `G` are the crossings of the oriented code `(P, o)`, with the same signs, the same
successor of every passage and as many circles without arrow ends as the code has curves without
crossings, then doubling the chords of `G` as a state `s` prescribes gives as many closed curves
as the smoothing of `P` with the `B`-smoothing at the crossings where `s` differs from the
sign. -/
theorem numCircles_eq_stateCircles (hsgn : ∀ c, G.sign (e c) = 1 ↔ (gaussOfPD P o).sgn c = true)
    (hnxt : ∀ q : P.Crossing × Bool, G.next (e q.1, !q.2) =
      (e ((gaussOfPD P o).nxt q).1, !((gaussOfPD P o).nxt q).2))
    (hloops : P.loops = (Finset.univ.filter fun i => (G.circle i).length = 0).card)
    (s : G.State) :
    P.numCircles (fun c => decide (s (e c) ≠ G.sign (e c))) = G.stateCircles s := by
  have h : numCycles (P.smoothPerm (fun c => decide (s (e c) ≠ G.sign (e c))) * P.edgePerm) =
      numCycles (G.doublePerm s * G.arcPerm) := by
    refine numCycles_eq_of_conj (dartSide P o G e) _ _ fun d => ?_
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    show G.doublePerm s (G.arcPerm (dartSide P o G e d)) =
      dartSide P o G e (P.smooth _ (P.edge d))
    rw [arcPerm_dartSide hnxt, doublePerm_dartSide hsgn]
  unfold PD.numCircles stateCircles
  rw [hloops, h]

/-- The states of a Gauss diagram and the states of a code whose crossings are its arrows: a
crossing gets the `B`-smoothing exactly when the state of the Gauss diagram differs from the sign
on its arrow. -/
def codeStateEquiv (G : GaussDiagramB n) {C : Type*} (e : C ≃ Fin G.arrows) :
    G.State ≃ (C → Bool) where
  toFun s c := decide (s (e c) ≠ G.sign (e c))
  invFun s' a := if s' (e.symm a) then -G.sign a else G.sign a
  left_inv s := by
    funext a
    simp only [Equiv.apply_symm_apply]
    rcases Int.units_eq_one_or (s a) with h | h <;>
      rcases Int.units_eq_one_or (G.sign a) with h' | h' <;> simp [h, h']
  right_inv s' := by
    funext c
    simp only [Equiv.symm_apply_apply]
    cases s' c <;> rcases Int.units_eq_one_or (G.sign (e c)) with h' | h' <;> simp [h']

/-- **The Jones polynomial of a code as the state sum of a Gauss diagram.**  Let the arrows of the
Gauss diagram `G` be the crossings of the oriented code `(P, o)`, with the same signs, the same
successor of every passage and as many circles without arrow ends as the code has curves without
crossings.  Then the Jones polynomial of `(P, o)`, with `T ^ 2` substituted for its variable
`t ^ (1 / 2)`, is `(-1) ^ w * T ^ (3 * w)` times the sum over the states `s` of `G` of
`T ^ (-p s) * (-T ^ (-2) - T ^ 2) ^ (|s| - 1)`, where `w` is the writhe of `G`, `p s` the weight
of the state and `|s|` its number of closed curves. -/
theorem jones_eq_sum_states_of_equiv
    (hsgn : ∀ c, G.sign (e c) = 1 ↔ (gaussOfPD P o).sgn c = true)
    (hnxt : ∀ q : P.Crossing × Bool, G.next (e q.1, !q.2) =
      (e ((gaussOfPD P o).nxt q).1, !((gaussOfPD P o).nxt q).2))
    (hloops : P.loops = (Finset.univ.filter fun i => (G.circle i).length = 0).card) :
    eval₂ (C : ℤ →+* ℤ[T;T⁻¹]) (isUnit_T 2).unit (LinkPoly.jones P o) =
      (((-1 : ℤˣ) ^ G.writhe : ℤˣ) : ℤ) • (T (3 * G.writhe) *
        ∑ s : G.State, T (-G.stateWeight s) * (-T (-2) - T 2) ^ (G.stateCircles s - 1)) := by
  classical
  rw [LinkPoly.eval₂_jones]
  unfold LinkPoly.jonesAt
  set p := (Finset.univ.filter fun c => P.sign o c = 1).card with hp
  set m := (Finset.univ.filter fun c => P.sign o c = -1).card with hm
  have hn : P.numCrossings = p + m := (LinkPoly.card_sign_add_card_sign P o).symm
  have hx : (((isUnit_T (R := ℤ) 2).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T 2 := IsUnit.unit_spec _
  have hx' : ((((isUnit_T (R := ℤ) 2).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-2) := by
    rw [Units.inv_eq_of_mul_eq_one_right]
    rw [hx, ← T_add]
    simp
  rw [hx, hx']
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  -- the signs of the crossings are the signs of the arrows
  have hsign : ∀ c, P.sign o c = (G.sign (e c) : ℤ) := by
    intro c
    have hs := hsgn c
    rw [gaussOfPD_sgn] at hs
    unfold PD.sign
    rcases Int.units_eq_one_or (G.sign (e c)) with h | h
    · rw [if_pos (hs.1 h), h]
      rfl
    · rw [if_neg (fun hb => hne (h ▸ hs.2 hb)), h]
      rfl
  have hw : G.writhe = (p : ℤ) - m := by
    rw [hp, hm, ← LinkPoly.writhe_eq_sub P o]
    unfold writhe PD.writhe
    rw [← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun c _ => (hsign c).symm
  have hε : (((-1 : ℤˣ) ^ G.writhe : ℤˣ) : ℤ) = (-1) ^ (p + m) := by
    rw [hw, zpow_sub, zpow_natCast, zpow_natCast, Int.units_inv_eq_self, ← pow_add]
    simp
  -- the weight of a state
  have hweight : ∀ s : G.State, G.stateWeight s = (P.numCrossings : ℤ) -
      2 * (Finset.univ.filter fun c => codeStateEquiv G e s c = true).card := by
    intro s
    unfold stateWeight
    rw [← Equiv.sum_comp e]
    have h1 : ∀ c, ((s (e c) : ℤˣ) : ℤ) * ((G.sign (e c) : ℤˣ) : ℤ) =
        1 - 2 * (if codeStateEquiv G e s c = true then 1 else 0) := by
      intro c
      show _ = 1 - 2 * (if decide (s (e c) ≠ G.sign (e c)) = true then 1 else 0)
      rcases Int.units_eq_one_or (s (e c)) with h | h <;>
        rcases Int.units_eq_one_or (G.sign (e c)) with h' | h' <;> simp [h, h']
    rw [Finset.sum_congr rfl fun c _ => h1 c, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_boole]
    simp
  rw [← (codeStateEquiv G e).sum_comp, zsmul_eq_mul, hε, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hc : P.numCircles (codeStateEquiv G e s) = G.stateCircles s :=
    numCircles_eq_stateCircles hsgn hnxt hloops s
  have hn' : (P.numCrossings : ℤ) = ((p + m : ℕ) : ℤ) := congrArg Nat.cast hn
  have hpow : (-1 : ℤ[T;T⁻¹]) ^ P.numCrossings = (-1) ^ (p + m) := congrArg _ hn
  rw [hc, hweight s, hw, hn', hpow, T_pow, T_pow, T_pow]
  have hX : (-T 2 - T (-2) : ℤ[T;T⁻¹]) = -T (-2) - T 2 := by ring
  rw [hX]
  set b := (Finset.univ.filter fun c => codeStateEquiv G e s c = true).card with hb
  have hexp : (3 * ((p : ℤ) - m)) + (-(((p + m : ℕ) : ℤ) - 2 * b)) =
      (p : ℤ) * 2 + ((2 * m : ℕ) : ℤ) * (-2) + (b : ℤ) * 2 := by
    push_cast
    ring
  have hT : T (3 * ((p : ℤ) - m)) * T (-(((p + m : ℕ) : ℤ) - 2 * b)) =
      (T ((p : ℤ) * 2) * T (((2 * m : ℕ) : ℤ) * (-2)) * T ((b : ℤ) * 2) : ℤ[T;T⁻¹]) := by
    rw [← T_add, ← T_add, ← T_add, hexp]
  have hcast : (((-1 : ℤ) ^ (p + m) : ℤ) : ℤ[T;T⁻¹]) = (-1) ^ (p + m) := by
    push_cast
    rfl
  rw [hcast]
  calc (-1 : ℤ[T;T⁻¹]) ^ (p + m) * T ((p : ℤ) * 2) * T (((2 * m : ℕ) : ℤ) * (-2)) *
        (T ((b : ℤ) * 2) * (-T (-2) - T 2) ^ (G.stateCircles s - 1))
      = (-1) ^ (p + m) * ((T ((p : ℤ) * 2) * T (((2 * m : ℕ) : ℤ) * (-2)) * T ((b : ℤ) * 2)) *
          (-T (-2) - T 2) ^ (G.stateCircles s - 1)) := by ring
    _ = (-1) ^ (p + m) * (T (3 * ((p : ℤ) - m)) *
          (T (-(((p + m : ℕ) : ℤ) - 2 * b)) * (-T (-2) - T 2) ^ (G.stateCircles s - 1))) := by
        rw [← hT]
        ring

/-- **The Jones polynomial through a Gauss diagram of the same plane diagram.**  Let the oriented
code `(P, o)` present the plane diagram `D`, let `G` be a Gauss diagram of `D`, and let `D` be
the vertical projection of a link.  Then the Jones polynomial of `(P, o)`, with `T ^ 2`
substituted for `t ^ (1 / 2)`, is `(-1) ^ w * T ^ (3 * w)` times the sum over the states `s` of
`G` of `T ^ (-p s) * (-T ^ (-2) - T ^ 2) ^ (|s| - 1)`. -/
theorem jones_eq_sum_states_of_presents {D : PlaneDiagram n} (hG : D.HasGaussDiagram G)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hD : D.IsProjectionOf L) (hP : P.Presents o D) :
    eval₂ (C : ℤ →+* ℤ[T;T⁻¹]) (isUnit_T 2).unit (LinkPoly.jones P o) =
      (((-1 : ℤˣ) ^ G.writhe : ℤˣ) : ℤ) • (T (3 * G.writhe) *
        ∑ s : G.State, T (-G.stateWeight s) * (-T (-2) - T 2) ^ (G.stateCircles s - 1)) := by
  obtain ⟨comp, par, hm⟩ := hP
  have h₁ := gaussReadOff_of_isMarking hm hD
  obtain ⟨pt, h₂⟩ := exists_gaussReadOff hG hD
  obtain ⟨e, -, he_sgn, he_nxt, he_loops⟩ := h₁.exists_equiv (fun i => L.periodic i) h₂
  refine jones_eq_sum_states_of_equiv (e := e) (fun c => ?_) (fun q => ?_) he_loops.symm
  · have := he_sgn c
    rw [← this]
    simp
  · have := he_nxt q
    simp only [otherEnd] at this
    have h2 := congrArg otherEnd this
    simp only [otherEnd, Bool.not_not] at h2
    exact h2

end GaussDiagramB
