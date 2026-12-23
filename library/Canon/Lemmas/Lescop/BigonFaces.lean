/-
The faces of a diagram with one strand pushed across another inside a face.
-/
import Canon.Lemmas.Diagram.InsertBigon
import Canon.LinkPoly.ConwayPotential

/-!
# The faces after pushing a strand across another

Let `D` be a diagram and `x`, `y` darts such that `x` and `e = D.edge y` see one face `F`.  In the
diagram with the strand of `x` pushed across that of `y`, the face `F` is cut in two halves, one
through the new corner next to `x` and `y`, the other through the new corner next to their
partners; one more face has two sides, and the other faces keep their darts.  This is recorded by
the code `Lescop.faceCode`, with values in `Option (Option Q)` for the faces `Q` of `D`: `none`
for the face with two sides, `some none` for the half at `x` and `some (some q)` otherwise.

## Main results

* `Lescop.sameFace_insertBigon_iff`: two darts see one face exactly if their codes agree.
* `Lescop.faceCode_surjective`: every code occurs.
-/

namespace Lescop

open Diagram Diagram.PD LinkPoly

variable (D : PD)

/-- The relation of seeing one face, as a setoid. -/
abbrev faceSetoid : Setoid D.Dart := Equiv.Perm.SameCycle.setoid (D.rotPerm * D.edgePerm)

/-- The face that a dart sees. -/
def faceOf (d : D.Dart) : Quotient (faceSetoid D) := Quotient.mk _ d

theorem faceOf_eq_iff {d d' : D.Dart} : faceOf D d = faceOf D d' ↔ SameFace D d d' :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

theorem faceOf_facePerm (d : D.Dart) : faceOf D (D.rot (D.edge d)) = faceOf D d :=
  (faceOf_eq_iff D).2 (Equiv.Perm.SameCycle.symm ⟨1, rfl⟩)

variable (x y : D.Dart) (ov : Bool)

/-- The walk around the face from `d` meets `x` before it meets the other side of the arc of `y`. -/
def ReachesFirst (d : D.Dart) : Prop :=
  ∃ j : ℕ, ((D.rotPerm * D.edgePerm) ^ j) d = x ∧
    ∀ i < j, ((D.rotPerm * D.edgePerm) ^ i) d ≠ D.edge y

open Classical in
/-- The code of the face that a dart of `D` sees after the move. -/
noncomputable def halfCode (d : D.Dart) : Option (Quotient (faceSetoid D)) :=
  if ReachesFirst D x y d then none else some (faceOf D d)

/-- The dart of `D` that stands for the face of a new dart; none for the face with two sides. -/
def bigonProj (d : Fin (D.numCrossings + 1 + 1) × ZMod 4) : Option D.Dart :=
  Fin.lastCases (motive := fun _ => Option D.Dart)
    (if d.2 = 0 then some (D.edge x) else if d.2 = 1 then some x
      else if d.2 = 2 then some y else none)
    (fun c => Fin.lastCases (motive := fun _ => Option D.Dart)
      (if d.2 = 0 then some (D.edge x) else if d.2 = 1 then none
        else if d.2 = 2 then some y else some (D.edge y))
      (fun c' => some (c', d.2)) c) d.1

/-- The code of the face that a dart of the diagram after the move sees. -/
noncomputable def faceCode (d : Fin (D.numCrossings + 1 + 1) × ZMod 4) :
    Option (Option (Quotient (faceSetoid D))) :=
  (bigonProj D x y d).map (halfCode D x y)

variable {D x y}

theorem bigonProj_lift (d : D.Dart) : bigonProj D x y (liftDart (liftDart d)) = some d := by
  simp [bigonProj, liftDart]

theorem bigonProj_last (i : ZMod 4) :
    bigonProj D x y (Fin.last (D.numCrossings + 1), i) =
      if i = 0 then some (D.edge x) else if i = 1 then some x
      else if i = 2 then some y else none := by
  simp [bigonProj]

theorem bigonProj_inner (i : ZMod 4) :
    bigonProj D x y (liftDart (Fin.last D.numCrossings, i)) =
      if i = 0 then some (D.edge x) else if i = 1 then none
      else if i = 2 then some y else some (D.edge y) := by
  unfold bigonProj liftDart
  rw [Fin.lastCases_castSucc, Fin.lastCases_last]

theorem faceCode_lift (d : D.Dart) :
    faceCode D x y (liftDart (liftDart d)) = some (halfCode D x y d) := by
  simp [faceCode, bigonProj_lift]

variable (hne : x ≠ D.edge y) (hsame : SameFace D x (D.edge y))

theorem reachesFirst_self : ReachesFirst D x y x :=
  ⟨0, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem ReachesFirst.sameFace {d : D.Dart} (h : ReachesFirst D x y d) : SameFace D d x := by
  obtain ⟨j, hj, -⟩ := h
  exact ⟨j, by rw [zpow_natCast]; exact hj⟩

include hne in
theorem not_reachesFirst_edge : ¬ ReachesFirst D x y (D.edge y) := by
  rintro ⟨j, hj, hlt⟩
  cases j with
  | zero => exact hne hj.symm
  | succ j => exact hlt 0 (Nat.succ_pos _) rfl

theorem reachesFirst_step {d : D.Dart} (hx : d ≠ x) (he : d ≠ D.edge y) :
    ReachesFirst D x y (D.rot (D.edge d)) ↔ ReachesFirst D x y d := by
  constructor
  · rintro ⟨j, hj, hlt⟩
    refine ⟨j + 1, ?_, fun i hi => ?_⟩
    · rw [pow_succ, Equiv.Perm.mul_apply]
      exact hj
    · cases i with
      | zero => exact he
      | succ i =>
        rw [pow_succ, Equiv.Perm.mul_apply]
        exact hlt i (by omega)
  · rintro ⟨j, hj, hlt⟩
    cases j with
    | zero => exact absurd hj hx
    | succ j =>
      rw [pow_succ, Equiv.Perm.mul_apply] at hj
      refine ⟨j, hj, fun i hi => ?_⟩
      have := hlt (i + 1) (by omega)
      rwa [pow_succ, Equiv.Perm.mul_apply] at this

include hne hsame in
theorem reachesFirst_rot : ReachesFirst D x y (D.rot y) := by
  classical
  obtain ⟨k, hk⟩ := (Equiv.Perm.SameCycle.symm hsame).exists_nat_pow_eq
  have hP : ∃ j, ((D.rotPerm * D.edgePerm) ^ (j + 1)) (D.edge y) = x := by
    cases k with
    | zero => exact absurd hk hne.symm
    | succ k => exact ⟨k, hk⟩
  have hstep : ∀ i, ((D.rotPerm * D.edgePerm) ^ (i + 1)) (D.edge y) =
      ((D.rotPerm * D.edgePerm) ^ i) (D.rot y) := fun i => by
    rw [pow_succ, Equiv.Perm.mul_apply]
    congr 1
    show D.rot (D.edge (D.edge y)) = D.rot y
    rw [D.edge_edge]
  refine ⟨Nat.find hP, (hstep _).symm.trans (Nat.find_spec hP), fun i hi h => ?_⟩
  have h2 : ((D.rotPerm * D.edgePerm) ^ (Nat.find hP - i)) (D.edge y) = x := by
    have h3 := Nat.find_spec hP
    rw [show Nat.find hP + 1 = (Nat.find hP - i) + (i + 1) by omega, pow_add,
      Equiv.Perm.mul_apply, hstep, h] at h3
    exact h3
  obtain ⟨t, ht⟩ : ∃ t, Nat.find hP - i = t + 1 := ⟨Nat.find hP - i - 1, by omega⟩
  rw [ht] at h2
  exact Nat.find_min hP (by omega) h2

include hne hsame in
theorem not_reachesFirst_rot : ¬ ReachesFirst D x y (D.rot (D.edge x)) := by
  rintro ⟨j, hj, hlt⟩
  obtain ⟨k, hk⟩ := hsame.exists_nat_pow_eq
  have hper : ((D.rotPerm * D.edgePerm) ^ (j + 1)) x = x := by
    rw [pow_succ, Equiv.Perm.mul_apply]
    exact hj
  have hmod : ((D.rotPerm * D.edgePerm) ^ (k % (j + 1))) x = D.edge y := by
    have hfix : ∀ t, (((D.rotPerm * D.edgePerm) ^ (j + 1)) ^ t) x = x := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih => rw [pow_succ, Equiv.Perm.mul_apply, hper, ih]
    rw [← Nat.mod_add_div k (j + 1), pow_add, pow_mul, Equiv.Perm.mul_apply, hfix] at hk
    exact hk
  cases h : k % (j + 1) with
  | zero => rw [h] at hmod; exact hne hmod
  | succ i =>
    rw [h, pow_succ, Equiv.Perm.mul_apply] at hmod
    exact hlt i (by have h' : k % (j + 1) < j + 1 := Nat.mod_lt k (Nat.succ_pos j); omega) hmod

theorem halfCode_eq_none {d : D.Dart} : halfCode D x y d = none ↔ ReachesFirst D x y d := by
  by_cases h : ReachesFirst D x y d <;> simp [halfCode, h]

/-- A code determines the old face. -/
theorem halfCode_getD (d : D.Dart) : (halfCode D x y d).getD (faceOf D x) = faceOf D d := by
  by_cases h : ReachesFirst D x y d
  · simp [halfCode, h, (faceOf_eq_iff D).2 h.sameFace]
  · simp [halfCode, h]

theorem halfCode_self : halfCode D x y x = none := halfCode_eq_none.2 reachesFirst_self

include hne hsame in
theorem halfCode_edge : halfCode D x y (D.edge y) = some (faceOf D x) := by
  rw [halfCode, if_neg (not_reachesFirst_edge hne)]
  exact congrArg some ((faceOf_eq_iff D).2 hsame.symm)

theorem halfCode_step {d : D.Dart} (hx : d ≠ x) (he : d ≠ D.edge y) :
    halfCode D x y (D.rot (D.edge d)) = halfCode D x y d := by
  by_cases h : ReachesFirst D x y d
  · simp [halfCode, h, (reachesFirst_step hx he).2 h]
  · rw [halfCode, halfCode, if_neg h, if_neg fun hc => h ((reachesFirst_step hx he).1 hc),
      faceOf_facePerm]

include hne hsame in
theorem halfCode_rot : halfCode D x y (D.rot y) = none :=
  halfCode_eq_none.2 (reachesFirst_rot hne hsame)

include hne hsame in
theorem halfCode_rot_edge : halfCode D x y (D.rot (D.edge x)) = some (faceOf D x) := by
  rw [halfCode, if_neg (not_reachesFirst_rot hne hsame), faceOf_facePerm]

variable (hxy : x ≠ y)
  (hface : ∀ g : D.Dart → ℚ, (∀ d, g (D.rot (D.edge d)) = g d) → g x = g (D.edge y))

/-- The face step of the diagram after the move. -/
abbrev bigonFace : Equiv.Perm (D.insertBigon x y ov hxy hface).Dart :=
  (D.insertBigon x y ov hxy hface).rotPerm * (D.insertBigon x y ov hxy hface).edgePerm

/-- The face steps of the new diagram. -/
theorem bigonFace_values (hne : x ≠ D.edge y) :
    let f := bigonFace ov hxy hface
    let q : ZMod 4 → (D.insertBigon x y ov hxy hface).Dart := fun i =>
      (Fin.last (D.numCrossings + 1), i)
    let p : ZMod 4 → (D.insertBigon x y ov hxy hface).Dart := fun i =>
      liftDart (Fin.last D.numCrossings, i)
    let L : D.Dart → (D.insertBigon x y ov hxy hface).Dart := fun d => liftDart (liftDart d)
    (f (L x) = q 1 ∧ f (L y) = q 2 ∧ f (L (D.edge y)) = p 3 ∧ f (L (D.edge x)) = p 0) ∧
    (f (q 0) = L (D.rot x) ∧ f (q 1) = L (D.rot y) ∧ f (q 2) = p 2 ∧ f (q 3) = p 1) ∧
    (f (p 0) = q 0 ∧ f (p 1) = q 3 ∧ f (p 2) = L (D.rot (D.edge y)) ∧
      f (p 3) = L (D.rot (D.edge x))) ∧
    ∀ d, d ≠ x → d ≠ y → d ≠ D.edge x → d ≠ D.edge y → f (L d) = L (D.rot (D.edge d)) := by
  have hex : D.edge x ≠ y := fun h => hne (by rw [← h, D.edge_edge])
  have hey : D.edge y ≠ x := Ne.symm hne
  intro f q p L
  have hf : ∀ a, f a = (D.insertBigon x y ov hxy hface).rot
      ((D.insertBigon x y ov hxy hface).edge a) := fun a => rfl
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact congrArg (D.insertBigon x y ov hxy hface).rot
      (insertBigon_edge_left D x y ov hxy hface)
  · exact congrArg (D.insertBigon x y ov hxy hface).rot
      (insertBigon_edge_right D x y ov hxy hface)
  · exact congrArg (D.insertBigon x y ov hxy hface).rot
      ((insertBigon_edge_liftDart D x y ov hxy hface hey (D.edge_ne y)).trans
        (by rw [D.edge_edge, if_neg hxy.symm, if_pos rfl]))
  · refine (congrArg (D.insertBigon x y ov hxy hface).rot
      ((insertBigon_edge_liftDart D x y ov hxy hface (D.edge_ne x) hex).trans
        (by rw [D.edge_edge, if_pos rfl]))).trans ?_
    exact Prod.ext rfl (show (3 + 1 : ZMod 4) = 0 by decide)
  · exact congrArg (D.insertBigon x y ov hxy hface).rot
      (insertBigon_edge_last_zero D x y ov hxy hface)
  · exact congrArg (D.insertBigon x y ov hxy hface).rot
      (insertBigon_edge_last_one D x y ov hxy hface)
  · exact congrArg (D.insertBigon x y ov hxy hface).rot
      (insertBigon_edge_last_two D x y ov hxy hface)
  · exact congrArg (D.insertBigon x y ov hxy hface).rot
      (insertBigon_edge_last_three D x y ov hxy hface)
  · exact congrArg (D.insertBigon x y ov hxy hface).rot
      (insertBigon_edge_inner_zero D x y ov hxy hface)
  · exact congrArg (D.insertBigon x y ov hxy hface).rot
      (insertBigon_edge_inner_one D x y ov hxy hface)
  · exact congrArg (D.insertBigon x y ov hxy hface).rot
      ((insertBigon_edge_inner_two D x y ov hxy hface).trans (if_neg hey))
  · exact congrArg (D.insertBigon x y ov hxy hface).rot
      ((insertBigon_edge_inner_three D x y ov hxy hface).trans (if_neg hex))
  · intro d h1 h2 h3 h4
    exact congrArg (D.insertBigon x y ov hxy hface).rot
      (insertBigon_edge_liftDart_of_ne D x y ov hxy hface h1 h2
        (fun h => h3 (by rw [← h, D.edge_edge])) (fun h => h4 (by rw [← h, D.edge_edge])))

include hne hsame in
theorem faceCode_bigonFace (a : (D.insertBigon x y ov hxy hface).Dart) :
    faceCode D x y (bigonFace ov hxy hface a) = faceCode D x y a := by
  obtain ⟨⟨hx, hy, he, he'⟩, ⟨q0, q1, q2, q3⟩, ⟨p0, p1, p2, p3⟩, hd⟩ :=
    bigonFace_values ov hxy hface hne
  dsimp only at hx hy he he' q0 q1 q2 q3 p0 p1 p2 p3 hd
  have h4 : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases exists_liftDart_or_last a with ⟨b, rfl⟩ | ⟨i, rfl⟩
  · rcases exists_liftDart_or_last b with ⟨d, rfl⟩ | ⟨i, rfl⟩
    · by_cases d1 : d = x
      · subst d1; rw [hx]
        simp [faceCode, bigonProj_last, bigonProj_lift, show (1 : ZMod 4) ≠ 0 by decide]
      by_cases d2 : d = y
      · subst d2; rw [hy]
        simp [faceCode, bigonProj_last, bigonProj_lift, show (2 : ZMod 4) ≠ 0 by decide,
          show (2 : ZMod 4) ≠ 1 by decide]
      by_cases d3 : d = D.edge x
      · subst d3; rw [he']
        simp [faceCode, bigonProj_inner, bigonProj_lift]
      by_cases d4 : d = D.edge y
      · subst d4; rw [he]
        simp [faceCode, bigonProj_inner, bigonProj_lift, show (3 : ZMod 4) ≠ 0 by decide,
          show (3 : ZMod 4) ≠ 1 by decide, show (3 : ZMod 4) ≠ 2 by decide]
      rw [hd d d1 d2 d3 d4, faceCode_lift, faceCode_lift, halfCode_step d1 d4]
    · rcases h4 i with rfl | rfl | rfl | rfl
      · rw [p0]; simp [faceCode, bigonProj_inner, bigonProj_last]
      · rw [p1]; simp [faceCode, bigonProj_inner, bigonProj_last,
          show (1 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 0 by decide,
          show (3 : ZMod 4) ≠ 1 by decide, show (3 : ZMod 4) ≠ 2 by decide]
      · rw [p2, faceCode_lift]
        have := halfCode_step (x := x) (y := y) hxy.symm (D.edge_ne y).symm
        simp [faceCode, bigonProj_inner, this, show (2 : ZMod 4) ≠ 0 by decide,
          show (2 : ZMod 4) ≠ 1 by decide]
      · rw [p3, faceCode_lift, halfCode_rot_edge hne hsame]
        simp [faceCode, bigonProj_inner, halfCode_edge hne hsame, show (3 : ZMod 4) ≠ 0 by decide,
          show (3 : ZMod 4) ≠ 1 by decide, show (3 : ZMod 4) ≠ 2 by decide]
  · rcases h4 i with rfl | rfl | rfl | rfl
    · rw [q0, faceCode_lift]
      have := halfCode_step (x := x) (y := y) (d := D.edge x) (D.edge_ne x)
        (fun h => hxy (by rw [← D.edge_edge x, h, D.edge_edge]))
      rw [D.edge_edge] at this
      simp [faceCode, bigonProj_last, this]
    · rw [q1, faceCode_lift, halfCode_rot hne hsame]
      simp [faceCode, bigonProj_last, halfCode_self, show (1 : ZMod 4) ≠ 0 by decide]
    · rw [q2]; simp [faceCode, bigonProj_inner, bigonProj_last, show (2 : ZMod 4) ≠ 0 by decide,
        show (2 : ZMod 4) ≠ 1 by decide]
    · rw [q3]; simp [faceCode, bigonProj_inner, bigonProj_last, show (1 : ZMod 4) ≠ 0 by decide,
        show (3 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 1 by decide,
        show (3 : ZMod 4) ≠ 2 by decide]

include hne in
theorem sameFace_lift_step {d : D.Dart} (hx : d ≠ x) (he : d ≠ D.edge y) :
    SameFace (D.insertBigon x y ov hxy hface) (liftDart (liftDart d))
      (liftDart (liftDart (D.rot (D.edge d)))) := by
  obtain ⟨⟨-, hy, -, he'⟩, ⟨q0, -, q2, -⟩, ⟨p0, -, p2, -⟩, hd⟩ :=
    bigonFace_values ov hxy hface hne
  have one : ∀ a b, bigonFace ov hxy hface a = b →
      SameFace (D.insertBigon x y ov hxy hface) a b := fun a b h => ⟨1, by rw [zpow_one]; exact h⟩
  by_cases d2 : d = y
  · subst d2
    exact (one _ _ hy).trans ((one _ _ q2).trans (one _ _ p2))
  by_cases d3 : d = D.edge x
  · subst d3
    rw [D.edge_edge]
    exact (one _ _ he').trans ((one _ _ p0).trans (one _ _ q0))
  exact one _ _ (hd d hx d2 d3 he)

include hne in
theorem sameFace_lift_sound (k : ℕ) : ∀ d : D.Dart,
    ((D.rotPerm * D.edgePerm) ^ k) d = x ∨ ((D.rotPerm * D.edgePerm) ^ k) d = D.edge y →
    (ReachesFirst D x y d ∧
        SameFace (D.insertBigon x y ov hxy hface) (liftDart (liftDart d))
          (liftDart (liftDart x))) ∨
      (¬ ReachesFirst D x y d ∧
        SameFace (D.insertBigon x y ov hxy hface) (liftDart (liftDart d))
          (liftDart (liftDart (D.edge y)))) := by
  induction k with
  | zero =>
    rintro d (h | h) <;> obtain rfl : d = _ := h
    · exact Or.inl ⟨reachesFirst_self, Equiv.Perm.SameCycle.refl _ _⟩
    · exact Or.inr ⟨not_reachesFirst_edge hne, Equiv.Perm.SameCycle.refl _ _⟩
  | succ k ih =>
    intro d h
    by_cases hx : d = x
    · subst hx
      exact Or.inl ⟨reachesFirst_self, Equiv.Perm.SameCycle.refl _ _⟩
    by_cases he : d = D.edge y
    · subst he
      exact Or.inr ⟨not_reachesFirst_edge hne, Equiv.Perm.SameCycle.refl _ _⟩
    rw [pow_succ, Equiv.Perm.mul_apply] at h
    have hs := sameFace_lift_step (x := x) (y := y) ov hne hxy hface hx he
    rcases ih _ h with ⟨hw, h'⟩ | ⟨hw, h'⟩
    · exact Or.inl ⟨(reachesFirst_step hx he).1 hw, hs.trans h'⟩
    · exact Or.inr ⟨fun hc => hw ((reachesFirst_step hx he).2 hc), hs.trans h'⟩

include hne hsame in
theorem sameFace_lift_of_halfCode_eq {d d' : D.Dart} (h : halfCode D x y d = halfCode D x y d') :
    SameFace (D.insertBigon x y ov hxy hface) (liftDart (liftDart d))
      (liftDart (liftDart d')) := by
  have hX : SameFace D d d' := by
    rw [← faceOf_eq_iff, ← halfCode_getD (x := x) (y := y) d, h, halfCode_getD]
  by_cases hF : SameFace D d x
  · obtain ⟨k, hk⟩ := hF.exists_nat_pow_eq
    obtain ⟨k', hk'⟩ := ((hX.symm).trans hF).exists_nat_pow_eq
    have hiff : ReachesFirst D x y d ↔ ReachesFirst D x y d' := by
      rw [← halfCode_eq_none, ← halfCode_eq_none, h]
    rcases sameFace_lift_sound ov hne hxy hface k d (Or.inl hk) with ⟨hw, h1⟩ | ⟨hw, h1⟩ <;>
      rcases sameFace_lift_sound ov hne hxy hface k' d' (Or.inl hk') with ⟨hw', h2⟩ | ⟨hw', h2⟩
    · exact h1.trans h2.symm
    · exact absurd (hiff.1 hw) hw'
    · exact absurd (hiff.2 hw') hw
    · exact h1.trans h2.symm
  · obtain ⟨k, hk⟩ := hX.exists_nat_pow_eq
    clear h hX
    induction k generalizing d with
    | zero => obtain rfl : d = d' := hk; exact Equiv.Perm.SameCycle.refl _ _
    | succ k ih =>
      rw [pow_succ, Equiv.Perm.mul_apply] at hk
      have hx : d ≠ x := fun h => hF (h ▸ Equiv.Perm.SameCycle.refl _ _)
      have he : d ≠ D.edge y := fun h => hF (h ▸ hsame.symm)
      exact (sameFace_lift_step ov hne hxy hface hx he).trans
        (ih (fun h => hF (Equiv.Perm.SameCycle.trans ⟨1, rfl⟩ h)) hk)

include hne in
theorem sameFace_proj (a : (D.insertBigon x y ov hxy hface).Dart) :
    (∀ d, bigonProj D x y a = some d →
        SameFace (D.insertBigon x y ov hxy hface) a (liftDart (liftDart d))) ∧
      (bigonProj D x y a = none → SameFace (D.insertBigon x y ov hxy hface) a
        (Fin.last (D.numCrossings + 1), 3)) := by
  obtain ⟨⟨hx, hy, he, he'⟩, ⟨q0, q1, q2, q3⟩, ⟨p0, p1, p2, p3⟩, hd⟩ :=
    bigonFace_values ov hxy hface hne
  have one : ∀ a b, bigonFace ov hxy hface a = b →
      SameFace (D.insertBigon x y ov hxy hface) b a :=
    fun a b h => Equiv.Perm.SameCycle.symm ⟨1, by rw [zpow_one]; exact h⟩
  have h4 : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases exists_liftDart_or_last a with ⟨b, rfl⟩ | ⟨i, rfl⟩
  · rcases exists_liftDart_or_last b with ⟨d, rfl⟩ | ⟨i, rfl⟩
    · refine ⟨fun d' h => ?_, fun h => by simp [bigonProj_lift] at h⟩
      rw [bigonProj_lift] at h
      obtain rfl := Option.some.inj h
      exact Equiv.Perm.SameCycle.refl _ _
    · rcases h4 i with rfl | rfl | rfl | rfl
      · refine ⟨fun d h => ?_, fun h => by simp [bigonProj_inner] at h⟩
        obtain rfl : D.edge x = d := by simpa [bigonProj_inner] using h
        exact one _ _ he'
      · refine ⟨fun d h => by simp [bigonProj_inner, show (1 : ZMod 4) ≠ 0 by decide] at h,
          fun _ => one _ _ q3⟩
      · refine ⟨fun d h => ?_, fun h => by
          simp [bigonProj_inner, show (2 : ZMod 4) ≠ 0 by decide,
            show (2 : ZMod 4) ≠ 1 by decide] at h⟩
        obtain rfl : y = d := by
          simpa [bigonProj_inner, show (2 : ZMod 4) ≠ 0 by decide,
            show (2 : ZMod 4) ≠ 1 by decide] using h
        exact (one _ _ q2).trans (one _ _ hy)
      · refine ⟨fun d h => ?_, fun h => by
          simp [bigonProj_inner, show (3 : ZMod 4) ≠ 0 by decide,
            show (3 : ZMod 4) ≠ 1 by decide, show (3 : ZMod 4) ≠ 2 by decide] at h⟩
        obtain rfl : D.edge y = d := by
          simpa [bigonProj_inner, show (3 : ZMod 4) ≠ 0 by decide,
            show (3 : ZMod 4) ≠ 1 by decide, show (3 : ZMod 4) ≠ 2 by decide] using h
        exact one _ _ he
  · rcases h4 i with rfl | rfl | rfl | rfl
    · refine ⟨fun d h => ?_, fun h => by simp [bigonProj_last] at h⟩
      obtain rfl : D.edge x = d := by simpa [bigonProj_last] using h
      exact (one _ _ p0).trans (one _ _ he')
    · refine ⟨fun d h => ?_, fun h => by
        simp [bigonProj_last, show (1 : ZMod 4) ≠ 0 by decide] at h⟩
      obtain rfl : x = d := by simpa [bigonProj_last, show (1 : ZMod 4) ≠ 0 by decide] using h
      exact one _ _ hx
    · refine ⟨fun d h => ?_, fun h => by
        simp [bigonProj_last, show (2 : ZMod 4) ≠ 0 by decide,
          show (2 : ZMod 4) ≠ 1 by decide] at h⟩
      obtain rfl : y = d := by
        simpa [bigonProj_last, show (2 : ZMod 4) ≠ 0 by decide,
          show (2 : ZMod 4) ≠ 1 by decide] using h
      exact one _ _ hy
    · exact ⟨fun d h => by simp [bigonProj_last, show (3 : ZMod 4) ≠ 0 by decide,
          show (3 : ZMod 4) ≠ 1 by decide, show (3 : ZMod 4) ≠ 2 by decide] at h,
        fun _ => Equiv.Perm.SameCycle.refl _ _⟩

include hne hsame in
/-- Two darts of the diagram after the move see one face exactly if their codes agree. -/
theorem sameFace_insertBigon_iff (a b : (D.insertBigon x y ov hxy hface).Dart) :
    SameFace (D.insertBigon x y ov hxy hface) a b ↔ faceCode D x y a = faceCode D x y b := by
  constructor
  · intro h
    obtain ⟨k, rfl⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq h
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih ⟨k, by rw [zpow_natCast]⟩]
      exact (faceCode_bigonFace ov hne hsame hxy hface _).symm
  · intro h
    obtain ⟨ha, ha'⟩ := sameFace_proj ov hne hxy hface a
    obtain ⟨hb, hb'⟩ := sameFace_proj ov hne hxy hface b
    unfold faceCode at h
    cases hpa : bigonProj D x y a with
    | none =>
      cases hpb : bigonProj D x y b with
      | none => exact (ha' hpa).trans (hb' hpb).symm
      | some d => simp [hpa, hpb] at h
    | some d =>
      cases hpb : bigonProj D x y b with
      | none => simp [hpa, hpb] at h
      | some d' =>
        have h' : halfCode D x y d = halfCode D x y d' := by simpa [hpa, hpb] using h
        exact (ha d hpa).trans
          ((sameFace_lift_of_halfCode_eq ov hne hsame hxy hface h').trans (hb d' hpb).symm)

include hne hsame in
/-- Every code is the code of a face. -/
theorem faceCode_surjective : Function.Surjective (faceCode D x y) := by
  rintro (_ | _ | f)
  · exact ⟨(Fin.last _, 3), by simp [faceCode, bigonProj_last, show (3 : ZMod 4) ≠ 0 by decide,
      show (3 : ZMod 4) ≠ 1 by decide, show (3 : ZMod 4) ≠ 2 by decide]⟩
  · exact ⟨_, (faceCode_lift x).trans (by rw [halfCode_self])⟩
  · induction f using Quotient.inductionOn with
    | _ d =>
      by_cases hw : ReachesFirst D x y d
      · refine ⟨_, (faceCode_lift (D.edge y)).trans ?_⟩
        rw [halfCode_edge hne hsame, ← (faceOf_eq_iff D).2 hw.sameFace]
        rfl
      · exact ⟨_, (faceCode_lift d).trans (by rw [halfCode, if_neg hw]; rfl)⟩

end Lescop
