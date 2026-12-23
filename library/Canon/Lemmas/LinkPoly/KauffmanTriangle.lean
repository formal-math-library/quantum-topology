/-
The third Reidemeister move for the values that define Kauffman's two-variable polynomial.
-/
import Canon.Lemmas.LinkPoly.SkeinCube
import Canon.Lemmas.LinkPoly.KauffmanCorner
import Canon.Lemmas.LinkPoly.KauffmanExchange
import Canon.Lemmas.LinkPoly.KauffmanStacking
import Canon.Lemmas.Diagram.MoveComponents
import Canon.Lemmas.Diagram.BigonSmoothings

/-!
# The third Reidemeister move in the construction of Kauffman's polynomial

In the construction of Kauffman's two-variable polynomial the value of a diagram is computed by
changing crossings towards the target of a stacking (`LinkPoly.KauffmanDescent.descent`).  This
file proves the step of the induction on the number of crossings for the move of a strand across
a triangle: if the values of the planar diagrams with at most `n` crossings have the properties
`LinkPoly.KauffmanDescent.Good`, then for a planar diagram with `n + 1` crossings and a triangle
whose three strands lie in three layers, every stacking of the diagram has a partner stacking of
the moved diagram such that both computations give the same value.

The codes with the shadow of a diagram are the vertices of a cube (`Diagram.PD.withOver`), and
the values computed towards a fixed target satisfy Kauffman's relation along every edge of it
(`LinkPoly.KauffmanDescent.cubeVal_rel`).  For a diagram and the moved diagram the contributions
of the smoothings agree along the edges at the vertices where the three strands of the triangle
lie in three layers: a smoothing away from the triangle differs by the same move, and a smoothing
of a corner by a relabelling or by two moves of the second kind.  The two systems agree at the
target, so they agree at all such vertices (`LinkPoly.SkeinCube.eq_of_hexagon`).  For a general
stacking the three sides of the triangle are first made flat by exchanges of passages of
neighbouring heights, which does not change the computed value; then the strands lie in three
layers for the target, and the heights are carried along by the exchange of passages at the
triangle.

## Main results

* `LinkPoly.KauffmanDescent.cubeVal_rel`: Kauffman's relation on the cube of a shadow.
* `LinkPoly.KauffmanDescent.descent_flipTriangle`: the value computed towards a target that is
  layered at the triangle is the same before and after the move.
* `LinkPoly.KauffmanDescent.IsStacking.flipTriangle`: a stacking is carried across a triangle.
* `LinkPoly.KauffmanDescent.descent_of_flipTriangle`: the move, for every stacking.
-/

namespace Diagram

namespace PD

/-- The code `D` with its over and under strands replaced: the strand through the darts `1` and
`3` of the crossing `c` is the over strand exactly if `ε c` is true. -/
@[reducible]
def withOver (D : PD) (ε : D.Crossing → Bool) : PD :=
  { D with
    isOver := overOfOdd ε
    isOver_rot := overOfOdd_rot ε }

/-- The over strands of the code with prescribed over strands. -/
theorem oddOver_withOver (D : PD) (ε : D.Crossing → Bool) : (D.withOver ε).oddOver = ε := by
  funext c
  show (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == ε c) = ε c
  cases ε c <;> decide

/-- Prescribing the over strands that a code has gives back the code. -/
theorem withOver_oddOver (D : PD) : D.withOver D.oddOver = D := by
  obtain ⟨n, e, h1, h2, io, h3, l⟩ := D
  refine mk_eq_mk rfl ?_ rfl _ _ _ _ _ _
  funext d
  exact ((PD.mk n e h1 h2 io h3 l).isOver_eq d.1 d.2).symm

/-- Changing a crossing of a code with prescribed over strands changes the prescription at that
crossing. -/
theorem crossingChange_withOver (D : PD) (ε : D.Crossing → Bool) (c : D.Crossing) :
    (D.withOver ε).crossingChange c = D.withOver (Function.update ε c (!ε c)) := by
  refine mk_eq_mk rfl ?_ rfl _ _ _ _ _ _
  funext d
  show (if d.1 = c then !overOfOdd ε d else overOfOdd ε d) = overOfOdd _ d
  unfold overOfOdd
  by_cases hd : d.1 = c
  · rw [if_pos hd, hd, Function.update_self]
    cases decide (d.2 = 1 ∨ d.2 = 3) <;> cases ε c <;> rfl
  · rw [if_neg hd, Function.update_of_ne hd]

/-- The connected pieces of a code do not depend on the over strands. -/
theorem ball_withOver (D : PD) (ε : D.Crossing → Bool) (c : D.Crossing) (k : ℕ) :
    (D.withOver ε).ball c k = D.ball c k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (D.withOver ε).ball c k ∪ ((D.withOver ε).ball c k).biUnion _ =
      D.ball c k ∪ (D.ball c k).biUnion _
    rw [ih]

/-- Planarity does not depend on the over strands. -/
theorem isPlanar_withOver (D : PD) (ε : D.Crossing → Bool) :
    (D.withOver ε).IsPlanar ↔ D.IsPlanar := by
  have h : (D.withOver ε).numPieces = D.numPieces :=
    congrArg (fun f : D.Crossing → Finset D.Crossing => (Finset.univ.image f).card)
      (funext fun c' => D.ball_withOver ε c' D.numCrossings)
  unfold IsPlanar
  rw [h]
  rfl

/-- Moving a strand across a triangle commutes with prescribing the over strands. -/
theorem withOver_flipTriangle (D : PD) (p q r : D.Dart) (ε : D.Crossing → Bool) :
    (D.flipTriangle p q r).withOver ε = (D.withOver ε).flipTriangle p q r := rfl

/-- The over strand at a dart of another crossing does not see a change of the prescription. -/
theorem overOfOdd_update_of_ne {n : ℕ} (ε : Fin n → Bool) {x : Fin n} (b : Bool)
    {u : Fin n × ZMod 4} (h : u.1 ≠ x) :
    overOfOdd (Function.update ε x b) u = overOfOdd ε u := by
  unfold overOfOdd
  rw [Function.update_of_ne h]

/-- The prescription at a crossing is determined by the over strand at one of its darts. -/
theorem eq_of_overOfOdd_eq {n : ℕ} {g g' : Fin n → Bool} (u : Fin n × ZMod 4)
    (h : overOfOdd g u = overOfOdd g' u) : g u.1 = g' u.1 := by
  unfold overOfOdd at h
  revert h
  cases decide (u.2 = 1 ∨ u.2 = 3) <;> cases g u.1 <;> cases g' u.1 <;> simp

/-- The exchange of passages at a triangle, at a corner and at the next dart: the two passages
of the first corner go to the passages of the same strands at the other two corners. -/
theorem trianglePerm_corner {D : PD} {a b c : D.Dart} (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1)
    (hac : a.1 ≠ c.1) :
    D.trianglePerm a b c a = D.opp (D.rot c) ∧ D.trianglePerm a b c (D.rot a) = D.opp b := by
  have hτ := Goeritz.triDart_injective (D := D) hab hbc hac
  have e0 : Goeritz.triDart D a b c (0, 0) = a := Goeritz.triDart_zero D a b c
  have e1 : Goeritz.triDart D a b c (0, 1) = D.rot a := rfl
  have e2 : Goeritz.triDart D a b c (2, 3) = D.opp (D.rot c) :=
    (Goeritz.opp_triDart D a b c (2, 1)).symm
  have e3 : Goeritz.triDart D a b c (1, 2) = D.opp b := rfl
  have s0 : Goeritz.triSwap (0, 0) = (2, 3) := by decide
  have s1 : Goeritz.triSwap (0, 1) = (1, 2) := by decide
  have t0 := Goeritz.trianglePerm_triDart hτ (0, 0)
  have t1 := Goeritz.trianglePerm_triDart hτ (0, 1)
  rw [s0, e2, e0] at t0
  rw [s1, e3, e1] at t1
  exact ⟨t0, t1⟩

end PD

end Diagram

namespace LinkPoly

namespace KauffmanDescent

open Diagram PD Function

variable {R : Type*} [CommRing R]

/-! ### Kauffman's relation on the cube of a shadow -/

/-- The value, computed towards the target `g`, of the code with the shadow of `D` and the over
strands `ε`. -/
noncomputable def cubeVal (κ : R) (a : Rˣ) (z d : R) (Q : PD → R) (D : PD)
    (g : D.Crossing → Bool) (ε : D.Crossing → Bool) : R :=
  descent κ a z d Q (D.withOver ε) g

/-- The contribution of the two smoothings of the crossing `x` to the relation along the edge in
the direction `x` of the cube of the codes with the shadow of `D`. -/
def smoothTerm (κ : R) (Q : PD → R) (D : PD) (x : D.Crossing) (ε : D.Crossing → Bool) : R :=
  Q ((D.withOver (update ε x true)).resolve x false) -
    κ * Q ((D.withOver (update ε x true)).resolve x true)

/-- The value at the over strands of the code itself is the value of the code. -/
theorem cubeVal_oddOver (κ : R) (a : Rˣ) (z d : R) (Q : PD → R) (D : PD)
    (g : D.Crossing → Bool) : cubeVal κ a z d Q D g D.oddOver = descent κ a z d Q D g :=
  descent_congr_code κ a z d Q D.withOver_oddOver g g HEq.rfl

/-- The value at the target is the value of a diagram that agrees with the target. -/
theorem cubeVal_target (κ : R) (a : Rˣ) (z d : R) (Q : PD → R) (D : PD)
    (g : D.Crossing → Bool) :
    cubeVal κ a z d Q D g g =
      ((a ^ selfWrithe (D.withOver g) : Rˣ) : R) * d ^ (D.numComponentsB - 1) := by
  have h : badSet (D.withOver g) g = ∅ := by
    ext c
    rw [mem_badSet, D.oddOver_withOver g]
    simp
  exact descent_of_empty κ a z d Q (D.withOver g) g h

/-- **The relation on the cube.**  If `Q` satisfies the relation on the planar diagrams with one
crossing less, the values computed towards a target satisfy the relation along every edge of the
cube of the codes with a given planar shadow. -/
theorem cubeVal_rel {κ : R} (hκ : κ * κ = 1) (a : Rˣ) (z d : R) (Q : PD → R) (n : ℕ)
    (hQ : ∀ E : PD, E.IsPlanar → E.numCrossings + 1 = n → ∀ c : E.Crossing,
      Q E = κ * Q (switch E c) + z * (Q (E.resolve c false) - κ * Q (E.resolve c true)))
    (D : PD) (hD : D.IsPlanar) (hn : D.numCrossings = n) (g : D.Crossing → Bool)
    (x : D.Crossing) (ε : D.Crossing → Bool) :
    SkeinCube.Rel 1 (Units.mkOfMulEqOne κ κ hκ) z (fun _ => true) (smoothTerm κ Q D)
      (cubeVal κ a z d Q D g) x ε := by
  have e := descent_skein κ hκ a z d Q n hQ (D.withOver (update ε x true))
    ((D.isPlanar_withOver _).2 hD) hn g x
  have e2 : descent κ a z d Q (switch (D.withOver (update ε x true)) x) g =
      descent κ a z d Q (D.withOver (update ε x false)) g := by
    refine descent_congr_code κ a z d Q (D := switch (D.withOver (update ε x true)) x)
      (D' := D.withOver (update ε x false)) ?_ g g HEq.rfl
    rw [switch_eq, D.crossingChange_withOver, update_self, update_idem]
    rfl
  rw [e2] at e
  show ((1 : Rˣ) : R) * descent κ a z d Q (D.withOver (update ε x true)) g -
    κ * descent κ a z d Q (D.withOver (update ε x false)) g = z * smoothTerm κ Q D x ε
  rw [Units.val_one, one_mul, e]
  unfold smoothTerm
  ring

/-! ### The move across a triangle on the cube -/

/-- **The move across a triangle on the cube.**  Let the values of the planar diagrams with at
most `n` crossings have the properties of the invariant.  For a planar shadow with `n + 1`
crossings and a triangle, the values computed towards a target for which the three strands of
the triangle lie in three layers are the same before and after the move of a strand across the
triangle, for all over strands for which the three strands lie in three layers. -/
theorem cubeVal_flipTriangle {κ : R} (hκ : κ * κ = 1) {a : Rˣ} {z d : R} {n : ℕ}
    (hG : Good κ a z d n) {D : PD} (hD : D.IsPlanar) (hn : D.numCrossings = n + 1) {p q r : D.Dart}
    (hpq : p.1 ≠ q.1) (hqr : q.1 ≠ r.1) (hpr : p.1 ≠ r.1) (h₁ : D.edge (D.rot p) = q)
    (h₂ : D.edge (D.rot q) = r) (h₃ : D.edge (D.rot r) = p) (g : D.Crossing → Bool)
    (hg : ¬ (overOfOdd g p = overOfOdd g q ∧ overOfOdd g q = overOfOdd g r))
    (ε : D.Crossing → Bool)
    (hε : ¬ (overOfOdd ε p = overOfOdd ε q ∧ overOfOdd ε q = overOfOdd ε r)) :
    cubeVal κ a z d (value κ a z d) D g ε =
      cubeVal κ a z d (value κ a z d) (D.flipTriangle p q r) g ε := by
  have hD' : (D.flipTriangle p q r).IsPlanar :=
    (isPlanar_flipTriangle_iff hpq hqr hpr h₁ h₂ h₃).2 hD
  -- the relation one level down
  have hQ : ∀ E : PD, E.IsPlanar → E.numCrossings + 1 = n + 1 → ∀ c : E.Crossing,
      value κ a z d E = κ * value κ a z d (switch E c) +
        z * (value κ a z d (E.resolve c false) - κ * value κ a z d (E.resolve c true)) :=
    fun E hE hEn c => hG.skein hκ exists_isStacking n E hE (by omega) le_rfl c
  -- the smoothings of the moved diagram, as smoothings of a moved diagram
  have hres : ∀ (ε₁ : D.Crossing → Bool) (x : D.Crossing) (s : Bool),
      value κ a z d (((D.flipTriangle p q r).withOver ε₁).resolve x s) =
        value κ a z d (((D.withOver ε₁).flipTriangle p q r).resolve x s) := fun ε₁ x s =>
    congrArg (value κ a z d) (resolve_congr (D.withOver_flipTriangle p q r ε₁) rfl s)
  have hP : ∀ ε₁ : D.Crossing → Bool, (D.withOver ε₁).IsPlanar := fun ε₁ =>
    (D.isPlanar_withOver ε₁).2 hD
  refine SkeinCube.eq_of_hexagon
    (fun x ε => cubeVal_rel hκ a z d (value κ a z d) (n + 1) hQ D hD hn g x ε)
    (fun x ε => cubeVal_rel hκ a z d (value κ a z d) (n + 1) hQ (D.flipTriangle p q r) hD' hn g
      x ε) hpq hqr hpr (decide (p.2 = 1 ∨ p.2 = 3)) (decide (q.2 = 1 ∨ q.2 = 3))
    (decide (r.2 = 1 ∨ r.2 = 3)) ?_ ?_ ?_ ?_ (ε₀ := g) hg ?_ ε hε
  · -- a crossing away from the triangle
    intro x hxp hxq hxr ε₁ hlay
    have hlay' : ¬ ((D.withOver (update ε₁ x true)).isOver p =
        (D.withOver (update ε₁ x true)).isOver q ∧ (D.withOver (update ε₁ x true)).isOver q =
        (D.withOver (update ε₁ x true)).isOver r) := by
      show ¬ (overOfOdd (update ε₁ x true) p = overOfOdd (update ε₁ x true) q ∧
        overOfOdd (update ε₁ x true) q = overOfOdd (update ε₁ x true) r)
      rw [overOfOdd_update_of_ne ε₁ true (Ne.symm hxp),
        overOfOdd_update_of_ne ε₁ true (Ne.symm hxq),
        overOfOdd_update_of_ne ε₁ true (Ne.symm hxr)]
      exact hlay
    have e := fun s => value_resolve_flipTriangle_of_ne hG (hP (update ε₁ x true)) hn hpq hqr
      hpr h₁ h₂ h₃ hlay' hxp hxq hxr s
    unfold smoothTerm
    rw [hres, hres, ← e, ← e]
  · -- the corner `p`
    intro ε₁ hov
    have hov' : (D.withOver (update ε₁ p.1 true)).isOver q ≠
        (D.withOver (update ε₁ p.1 true)).isOver r := by
      show overOfOdd (update ε₁ p.1 true) q ≠ overOfOdd (update ε₁ p.1 true) r
      rw [overOfOdd_update_of_ne ε₁ true (Ne.symm hpq),
        overOfOdd_update_of_ne ε₁ true (Ne.symm hpr)]
      exact hov
    have e := fun s => value_resolve_flipTriangle hG (hP (update ε₁ p.1 true)) hn hpq hqr hpr
      h₁ h₂ h₃ hov' s
    unfold smoothTerm
    rw [hres, hres, ← e, ← e]
  · -- the corner `q`
    intro ε₁ hov
    have hov' : (D.withOver (update ε₁ q.1 true)).isOver r ≠
        (D.withOver (update ε₁ q.1 true)).isOver p := by
      show overOfOdd (update ε₁ q.1 true) r ≠ overOfOdd (update ε₁ q.1 true) p
      rw [overOfOdd_update_of_ne ε₁ true hqr.symm, overOfOdd_update_of_ne ε₁ true hpq]
      exact hov
    have e := fun s => value_resolve_flipTriangle_snd hG (hP (update ε₁ q.1 true)) hn hpq hqr
      hpr h₁ h₂ h₃ hov' s
    unfold smoothTerm
    rw [hres, hres, ← e, ← e]
  · -- the corner `r`
    intro ε₁ hov
    have hov' : (D.withOver (update ε₁ r.1 true)).isOver p ≠
        (D.withOver (update ε₁ r.1 true)).isOver q := by
      show overOfOdd (update ε₁ r.1 true) p ≠ overOfOdd (update ε₁ r.1 true) q
      rw [overOfOdd_update_of_ne ε₁ true hpr, overOfOdd_update_of_ne ε₁ true hqr]
      exact hov
    have e := fun s => value_resolve_flipTriangle_trd hG (hP (update ε₁ r.1 true)) hn hpq hqr
      hpr h₁ h₂ h₃ hov' s
    unfold smoothTerm
    rw [hres, hres, ← e, ← e]
  · -- the diagrams that agree with the target
    rw [cubeVal_target, cubeVal_target, D.numComponents_flipTriangle hpq hqr hpr]
    have hsw : selfWrithe ((D.flipTriangle p q r).withOver g) = selfWrithe (D.withOver g) := by
      rw [D.withOver_flipTriangle p q r g]
      exact selfWrithe_flipTriangle (D := D.withOver g) hpq hqr hpr h₁ h₂ h₃
    rw [hsw]

/-- **The move of a strand across a triangle, towards a layered target.**  Let the values of the
planar diagrams with at most `n` crossings have the properties of the invariant, and let `D` be
a planar diagram with `n + 1` crossings and a triangle whose three strands lie in three layers.
The value of `D` computed towards a target for which the three strands lie in three layers is
the value, computed towards the same target, of `D` with a strand moved across the triangle. -/
theorem descent_flipTriangle {κ : R} (hκ : κ * κ = 1) {a : Rˣ} {z d : R} {n : ℕ}
    (hG : Good κ a z d n) {D : PD} (hD : D.IsPlanar) (hn : D.numCrossings = n + 1) {p q r : D.Dart}
    (hpq : p.1 ≠ q.1) (hqr : q.1 ≠ r.1) (hpr : p.1 ≠ r.1) (h₁ : D.edge (D.rot p) = q)
    (h₂ : D.edge (D.rot q) = r) (h₃ : D.edge (D.rot r) = p)
    (hlay : ¬ (D.isOver p = D.isOver q ∧ D.isOver q = D.isOver r)) (g : D.Crossing → Bool)
    (hg : ¬ (overOfOdd g p = overOfOdd g q ∧ overOfOdd g q = overOfOdd g r)) :
    descent κ a z d (value κ a z d) D g =
      descent κ a z d (value κ a z d) (D.flipTriangle p q r) g := by
  have hε : ¬ (overOfOdd D.oddOver p = overOfOdd D.oddOver q ∧
      overOfOdd D.oddOver q = overOfOdd D.oddOver r) := by
    have e : ∀ u : D.Dart, overOfOdd D.oddOver u = D.isOver u := fun u =>
      (D.isOver_eq u.1 u.2).symm
    rw [e, e, e]
    exact hlay
  have key := cubeVal_flipTriangle hκ hG hD hn hpq hqr hpr h₁ h₂ h₃ g hg D.oddOver hε
  rw [cubeVal_oddOver] at key
  exact key.trans (cubeVal_oddOver κ a z d (value κ a z d) (D.flipTriangle p q r) g)

/-! ### Stackings at a triangle -/

/-- In the target of a stacking, a dart lies on the over strand exactly if its passage is the
lower one of its crossing. -/
theorem overOfOdd_target {D : PD} {k : D.Dart → ℕ} (hk : IsStacking D k) (u : D.Dart) :
    overOfOdd (target D k) u = decide (k u < k (D.rot u)) := by
  obtain ⟨c, i⟩ := u
  have h2 : ∀ j : ZMod 4, k (c, j + 2) = k (c, j) := fun j => hk.opp (c, j)
  have hn : k (c, 0) ≠ k (c, 1) := hk.apply_ne_apply_rot (c, 0)
  have key : ∀ (t : ZMod 4 → ℕ), (∀ j, t (j + 2) = t j) → t 0 ≠ t 1 → ∀ i : ZMod 4,
      (decide (i = 1 ∨ i = 3) == decide (t 1 < t 0)) = decide (t i < t (i + 1)) := by
    intro t h2 hn i
    have h02 : t 2 = t 0 := h2 0
    have h13 : t 3 = t 1 := h2 1
    have hcases : ∀ ρ : ZMod 4, ρ = 0 ∨ ρ = 1 ∨ ρ = 2 ∨ ρ = 3 := by decide
    rcases hcases i with h | h | h | h <;> subst h
    · show (false == decide (t 1 < t 0)) = decide (t 0 < t 1)
      by_cases hlt : t 1 < t 0
      · have : ¬ t 0 < t 1 := by omega
        simp [hlt, this]
      · have : t 0 < t 1 := by omega
        simp [hlt, this]
    · show (true == decide (t 1 < t 0)) = decide (t 1 < t 2)
      rw [h02]
      simp
    · show (false == decide (t 1 < t 0)) = decide (t 2 < t 3)
      rw [h02, h13]
      by_cases hlt : t 1 < t 0
      · have : ¬ t 0 < t 1 := by omega
        simp [hlt, this]
      · have : t 0 < t 1 := by omega
        simp [hlt, this]
    · show (true == decide (t 1 < t 0)) = decide (t 3 < t 0)
      rw [h13]
      simp
  exact key (fun j => k (c, j)) h2 hn i

/-- An arc whose two ends have neighbouring heights keeps this property when another arc is
flattened by moving a passage that is not one of its ends: `x` is the fixed end and `m` the
moved end of the flattened arc, and `k`, `k'` are the heights before and after. -/
theorem flat_of_flat {D : PD} {k k' : D.Dart → ℕ} (hk : IsStacking D k) (hk' : IsStacking D k')
    {x m u v : D.Dart}
    (huv : ∀ d, ¬ (k u < k d ∧ k d < k v) ∧ ¬ (k v < k d ∧ k d < k u))
    (hxm : ∀ d, ¬ (k' x < k' d ∧ k' d < k' m) ∧ ¬ (k' m < k' d ∧ k' d < k' x))
    (hord : ∀ d d', k d ≠ k m → k d' ≠ k m → (k' d < k' d' ↔ k d < k d'))
    (hu : k u ≠ k m) (hv : k v ≠ k m) (hx : k x ≠ k m)
    (hxu : k' x ≠ k' u) (hxv : k' x ≠ k' v) :
    ∀ d, ¬ (k' u < k' d ∧ k' d < k' v) ∧ ¬ (k' v < k' d ∧ k' d < k' u) := by
  intro d
  by_cases hd : k d = k m
  · have hd' : k' d = k' m := by
      rcases hk.injective m d hd.symm with h' | h'
      · rw [h']
      · rw [h', hk'.opp]
    rw [hd']
    have a1 := hxm u
    have a2 := hxm v
    have b1 := hord x u hx hu
    have b2 := hord x v hx hv
    have b3 := hord u v hu hv
    have b4 := hord u x hu hx
    have b5 := hord v x hv hx
    have b6 := hord v u hv hu
    have c1 := huv x
    omega
  · have b1 := hord u d hu hd
    have b2 := hord d v hd hv
    have b3 := hord v d hv hd
    have b4 := hord d u hd hu
    have c1 := huv d
    omega

/-- A stacking is carried along by an involution of the darts that keeps the diagram on the
sphere and commutes with the passage across the crossings, to a stacking of the diagram with its
arcs carried along, when no arc of the latter joins the two sides of one passage. -/
theorem IsStacking.conjEdge {D : PD} {k : D.Dart → ℕ} (hk : IsStacking D k)
    (ρ : Equiv.Perm D.Dart) (hp : D.ConjPlanar ρ) (hρ : ∀ d, ρ (D.opp d) = D.opp (ρ d))
    (hinv : ∀ d, ρ (ρ d) = d)
    (hne : ∀ d, (D.conjEdge ρ).edge d ≠ (D.conjEdge ρ).opp d) :
    IsStacking (D.conjEdge ρ) (k ∘ ρ) := by
  have hsymm : ∀ d, ρ.symm d = ρ d := fun d => by rw [Equiv.symm_apply_eq, hinv]
  refine isStacking_of_card_cutSet_le hne (fun (d : D.Dart) => ?_)
    (fun (d d' : D.Dart) e => ?_) (fun t => ?_)
  · exact (congrArg k (hρ d)).trans (hk.opp (ρ d))
  · rcases hk.injective (ρ d) (ρ d') e with h' | h'
    · exact Or.inl (ρ.injective h')
    · exact Or.inr (ρ.injective (h'.trans (hρ d).symm))
  · refine le_trans (Finset.card_le_card_of_injOn (fun d => ρ d) ?_ (ρ.injective.injOn))
      (hk.card_cutSet_le t)
    intro d hd
    have hd' : (k ∘ ρ) ((D.conjEdge ρ).edge d) < t ∧ t ≤ (k ∘ ρ) d :=
      mem_cutSet.mp (Finset.mem_coe.mp hd)
    refine Finset.mem_coe.mpr (mem_cutSet.mpr ?_)
    have e : ρ ((D.conjEdge ρ).edge d) = D.edge (ρ d) := by
      rw [D.conjEdge_edge hp]
      exact (hinv (D.edge (ρ.symm d))).trans (congrArg D.edge (hsymm d))
    exact ⟨(congrArg k e).symm.trans_lt hd'.1, hd'.2⟩

/-- **A stacking passes across a triangle.**  The heights of a stacking of a planar diagram,
carried along by the exchange of passages at a triangle, are a stacking of the diagram with a
strand moved across the triangle. -/
theorem IsStacking.flipTriangle {D : PD} (hD : D.IsPlanar) {k : D.Dart → ℕ}
    (hk : IsStacking D k) {a b c : D.Dart} (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c) (h₃ : D.edge (D.rot c) = a) :
    IsStacking (D.flipTriangle a b c) (k ∘ D.trianglePerm a b c) := by
  have hτ := Goeritz.triDart_injective (D := D) hab hbc hac
  have hD' : (D.flipTriangle a b c).IsPlanar :=
    (isPlanar_flipTriangle_iff hab hbc hac h₁ h₂ h₃).2 hD
  exact hk.conjEdge (D.trianglePerm a b c) (conjPlanar_trianglePerm hab hbc hac h₁ h₂ h₃)
    (Descent.trianglePerm_opp_apply hab hbc hac) (Goeritz.trianglePerm_trianglePerm hτ)
    hD'.edge_ne_opp

/-- A passage compares in the same way with the two ends of an arc whose ends have neighbouring
heights. -/
theorem lt_iff_lt_of_flat {D : PD} {k : D.Dart → ℕ} {u v : D.Dart}
    (huv : ∀ d, ¬ (k u < k d ∧ k d < k v) ∧ ¬ (k v < k d ∧ k d < k u)) {w : D.Dart}
    (hu : k w ≠ k u) (hv : k w ≠ k v) : k w < k u ↔ k w < k v := by
  have := huv w
  omega

/-- Three pairs of neighbouring heights cannot be ordered cyclically: if each of the heights
`P`, `Q`, `S` compares with its partner as with the next of the three, the three comparisons
with the partners are not all the same. -/
theorem not_cyclic_of_iff {P P' Q Q' S S' : ℕ} (i1 : P < P' ↔ P < Q) (i2 : Q < Q' ↔ Q < S)
    (i3 : S < S' ↔ S < P) (n1 : P' ≠ P) (n2 : Q' ≠ Q) (n3 : S' ≠ S) (n4 : P ≠ Q) (n5 : Q ≠ S)
    (n6 : P ≠ S) : ¬ ((P < P' ↔ Q < Q') ∧ (Q < Q' ↔ S < S')) := by
  omega

/-- The order of the two passages of a corner of a triangle whose sides have ends of
neighbouring heights, before and after the exchange of passages. -/
theorem corner_iff {P P' Q S' : ℕ} (j : Q < S' ↔ Q < P) (i : P < P' ↔ P < Q) (n1 : Q ≠ S')
    (n2 : P ≠ Q) : S' < Q ↔ P < P' := by
  omega

/-- **The third Reidemeister move, for every stacking.**  Let the values of the planar diagrams
with at most `n` crossings have the properties of the invariant, and let `D` be a planar diagram
with `n + 1` crossings and a triangle whose three strands lie in three layers.  For every
stacking of `D` there is a stacking of `D` with a strand moved across the triangle such that the
two diagrams, computed towards the targets of these stackings, have the same value. -/
theorem descent_of_flipTriangle {κ : R} (hκ : κ * κ = 1) {a : Rˣ} {z d : R}
    (hz : z * (d - κ) = (a : R) - κ * ((a⁻¹ : Rˣ) : R)) {n : ℕ} (hG : Good κ a z d n)
    {D : PD} (hD : D.IsPlanar) (hn : D.numCrossings = n + 1) {p q r : D.Dart}
    (hpq : p.1 ≠ q.1) (hqr : q.1 ≠ r.1) (hpr : p.1 ≠ r.1) (h₁ : D.edge (D.rot p) = q)
    (h₂ : D.edge (D.rot q) = r) (h₃ : D.edge (D.rot r) = p)
    (hlay : ¬ (D.isOver p = D.isOver q ∧ D.isOver q = D.isOver r))
    {h : D.Dart → ℕ} (hh : IsStacking D h) :
    ∃ h', IsStacking (D.flipTriangle p q r) h' ∧
      descent κ a z d (value κ a z d) D (target D h) =
        descent κ a z d (value κ a z d) (D.flipTriangle p q r)
          (target (D.flipTriangle p q r) h') := by
  -- the three sides are flattened one after the other
  obtain ⟨k₁, c₁, f₁, o₁⟩ := hh.exists_flat hD (D.rot p)
  rw [h₁] at f₁ o₁
  have s₁ := isStacking_of_reflTransGen_exchange hh c₁
  obtain ⟨k₂, c₂, f₂, o₂⟩ := s₁.exists_flat hD (D.rot q)
  rw [h₂] at f₂ o₂
  have s₂ := isStacking_of_reflTransGen_exchange s₁ c₂
  obtain ⟨k₃, c₃, f₃, o₃⟩ := s₂.exists_flat hD (D.rot r)
  rw [h₃] at f₃ o₃
  have s₃ := isStacking_of_reflTransGen_exchange s₂ c₃
  have F1₂ := flat_of_flat s₁ s₂ (x := D.rot q) (m := r) (u := D.rot p) (v := q) f₁ f₂ o₂
    (s₁.apply_ne_of_fst_ne hpr) (s₁.apply_ne_of_fst_ne hqr) (s₁.apply_ne_of_fst_ne hqr)
    (s₂.apply_ne_of_fst_ne hpq.symm) (s₂.apply_ne_apply_rot q).symm
  have F1 := flat_of_flat s₂ s₃ (x := D.rot r) (m := p) (u := D.rot p) (v := q) F1₂ f₃ o₃
    (s₂.apply_ne_apply_rot p).symm (s₂.apply_ne_of_fst_ne hpq.symm)
    (s₂.apply_ne_of_fst_ne hpr.symm) (s₃.apply_ne_of_fst_ne hpr.symm)
    (s₃.apply_ne_of_fst_ne hqr.symm)
  have F2 := flat_of_flat s₂ s₃ (x := D.rot r) (m := p) (u := D.rot q) (v := r) f₂ f₃ o₃
    (s₂.apply_ne_of_fst_ne hpq.symm) (s₂.apply_ne_of_fst_ne hpr.symm)
    (s₂.apply_ne_of_fst_ne hpr.symm) (s₃.apply_ne_of_fst_ne hqr.symm)
    (s₃.apply_ne_apply_rot r).symm
  -- the heights of the six passages of the triangle
  have i1 : k₃ p < k₃ (D.rot p) ↔ k₃ p < k₃ q :=
    lt_iff_lt_of_flat F1 (s₃.apply_ne_apply_rot p) (s₃.apply_ne_of_fst_ne hpq)
  have i2 : k₃ q < k₃ (D.rot q) ↔ k₃ q < k₃ r :=
    lt_iff_lt_of_flat F2 (s₃.apply_ne_apply_rot q) (s₃.apply_ne_of_fst_ne hqr)
  have i3 : k₃ r < k₃ (D.rot r) ↔ k₃ r < k₃ p :=
    lt_iff_lt_of_flat f₃ (s₃.apply_ne_apply_rot r) (s₃.apply_ne_of_fst_ne hpr.symm)
  have j1 : k₃ q < k₃ (D.rot r) ↔ k₃ q < k₃ p :=
    lt_iff_lt_of_flat f₃ (s₃.apply_ne_of_fst_ne hqr) (s₃.apply_ne_of_fst_ne hpq.symm)
  have j2 : k₃ r < k₃ (D.rot p) ↔ k₃ r < k₃ q :=
    lt_iff_lt_of_flat F1 (s₃.apply_ne_of_fst_ne hpr.symm) (s₃.apply_ne_of_fst_ne hqr.symm)
  have j3 : k₃ p < k₃ (D.rot q) ↔ k₃ p < k₃ r :=
    lt_iff_lt_of_flat F2 (s₃.apply_ne_of_fst_ne hpq) (s₃.apply_ne_of_fst_ne hpr)
  -- the three strands lie in three layers for the target
  have hg : ¬ (overOfOdd (target D k₃) p = overOfOdd (target D k₃) q ∧
      overOfOdd (target D k₃) q = overOfOdd (target D k₃) r) := by
    rw [overOfOdd_target s₃, overOfOdd_target s₃, overOfOdd_target s₃, decide_eq_decide,
      decide_eq_decide]
    exact not_cyclic_of_iff i1 i2 i3 (s₃.apply_ne_apply_rot p).symm
      (s₃.apply_ne_apply_rot q).symm (s₃.apply_ne_apply_rot r).symm
      (s₃.apply_ne_of_fst_ne hpq) (s₃.apply_ne_of_fst_ne hqr) (s₃.apply_ne_of_fst_ne hpr)
  -- the stacking of the moved diagram and its target
  have hst : IsStacking (D.flipTriangle p q r) (k₃ ∘ D.trianglePerm p q r) :=
    s₃.flipTriangle hD hpq hqr hpr h₁ h₂ h₃
  have cp := trianglePerm_corner (D := D) hpq hqr hpr
  have cq := trianglePerm_corner (D := D) hqr hpr.symm hpq.symm
  have cr := trianglePerm_corner (D := D) hpr.symm hpq hqr.symm
  rw [D.trianglePerm_rotate hpq hqr hpr] at cq
  rw [D.trianglePerm_rotate hqr hpr.symm hpq.symm, D.trianglePerm_rotate hpq hqr hpr] at cr
  have htar : target (D.flipTriangle p q r) (k₃ ∘ D.trianglePerm p q r) = target D k₃ := by
    funext x
    have corner : ∀ u : D.Dart,
        (k₃ (D.trianglePerm p q r u) < k₃ (D.trianglePerm p q r (D.rot u)) ↔
          k₃ u < k₃ (D.rot u)) → u.1 = x →
        target (D.flipTriangle p q r) (k₃ ∘ D.trianglePerm p q r) x = target D k₃ x := by
      intro u hu hux
      subst hux
      refine eq_of_overOfOdd_eq u ?_
      rw [overOfOdd_target s₃]
      refine (overOfOdd_target hst u).trans ?_
      show decide (k₃ (D.trianglePerm p q r u) < k₃ (D.trianglePerm p q r (D.rot u))) = _
      rw [decide_eq_decide]
      exact hu
    by_cases hxp : p.1 = x
    · refine corner p ?_ hxp
      rw [cp.1, cp.2, s₃.opp, s₃.opp]
      exact corner_iff j1 i1 (s₃.apply_ne_of_fst_ne hqr) (s₃.apply_ne_of_fst_ne hpq)
    by_cases hxq : q.1 = x
    · refine corner q ?_ hxq
      rw [cq.1, cq.2, s₃.opp, s₃.opp]
      exact corner_iff j2 i2 (s₃.apply_ne_of_fst_ne hpr.symm) (s₃.apply_ne_of_fst_ne hqr)
    by_cases hxr : r.1 = x
    · refine corner r ?_ hxr
      rw [cr.1, cr.2, s₃.opp, s₃.opp]
      exact corner_iff j3 i3 (s₃.apply_ne_of_fst_ne hpq) (s₃.apply_ne_of_fst_ne hpr.symm)
    · show decide (k₃ (D.trianglePerm p q r (x, 1)) < k₃ (D.trianglePerm p q r (x, 0))) =
        decide (k₃ (x, 1) < k₃ (x, 0))
      rw [Descent.trianglePerm_apply_of_fst_ne (Ne.symm hxp) (Ne.symm hxq) (Ne.symm hxr)
        (d := (x, 1)) rfl, Descent.trianglePerm_apply_of_fst_ne (Ne.symm hxp) (Ne.symm hxq)
        (Ne.symm hxr) (d := (x, 0)) rfl]
  refine ⟨k₃ ∘ D.trianglePerm p q r, hst, ?_⟩
  rw [htar]
  exact (descent_eq_of_exchange_chain hκ hz hG hD hn (c₁.trans (c₂.trans c₃))).trans
    (descent_flipTriangle hκ hG hD hn hpq hqr hpr h₁ h₂ h₃ hlay (target D k₃) hg)

end KauffmanDescent

end LinkPoly
