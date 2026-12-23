/-
The value of an oriented link diagram computed by switching crossings, at `a = 1` and `δ = 0`:
the relations of the Conway polynomial.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.LinkPoly.DescentInvariance

/-!
# The value computed by switching crossings, at `a = 1` and `δ = 0`

For `a = 1` and `δ = 0` the value `LinkPoly.Descent.homflyValue 1 z 0` of an oriented diagram,
computed by switching crossings towards a descending diagram, satisfies the relations of the
Conway polynomial in the variable `z`: at every crossing of a planar code, of sign `ε`, the value
is the value of the code with the crossing changed plus `ε z` times the value of the code with
the crossing smoothed; a descending diagram has the value `1` if it has one component and `0`
otherwise; and a diagram with a crossing and a circle without crossings has the value `0`.

## Main statements

* `LinkPoly.conway.homflyValue_skein`: the relation at a crossing.
* `LinkPoly.conway.homflyValue_of_badSet_eq_empty`: the value of a descending diagram.
* `LinkPoly.conway.homflyValue_of_loops_pos`: the value of a diagram with a crossing and a circle
  without crossings.
-/

namespace FurtherProofs.RationalSurgery.Diagram

open _root_.Diagram

namespace PD

/-- A diagram with a crossing has more components than circles without crossings. -/
theorem loops_lt_numComponents (D : PD) (c : D.Crossing) : D.loops < D.numComponentsB := by
  have h := Fintype.card_lt_of_injective_of_notMem D.loopComponent D.loopComponent_injective
    (b := D.componentOf (c, 0)) (fun ⟨k, hk⟩ => D.componentOf_ne_loopComponent _ k hk.symm)
  rwa [Fintype.card_fin, D.card_component] at h

/-- Smoothing the only crossing of a diagram closes up a circle without crossings. -/
theorem resolveLoops_pos_of_numCrossings_eq_one (D : PD) (h : D.numCrossings = 1) (c : D.Crossing)
    (b : Bool) : 0 < D.resolveLoops c b := by
  have hsub : ∀ d : D.Dart, d.1 = c := fun d => by
    have : Subsingleton D.Crossing := by
      unfold PD.Crossing
      rw [h]
      infer_instance
    exact Subsingleton.elim _ _
  unfold PD.resolveLoops
  by_cases h0 : D.edge (c, 0) = D.smooth (fun _ => b) (c, 0)
  · rw [if_pos h0]
    omega
  · have h3 : (D.edge (c, 0)).1 = c ∧ (D.edge (D.smooth (fun _ => b) (c, 0))).1 = c ∧
        D.edge (c, 0) ≠ D.smooth (fun _ => b) (c, 0) := ⟨hsub _, hsub _, h0⟩
    rw [if_pos h3]
    omega

end PD

end FurtherProofs.RationalSurgery.Diagram

namespace FurtherProofs.RationalSurgery.LinkPoly

open FurtherProofs.RationalSurgery

namespace conway

open _root_.Diagram PD FurtherProofs.RationalSurgery.Diagram.PD Descent

variable {R : Type*} [CommRing R]

/-- **The relation at a crossing.**  At `a = 1` and `δ = 0` the value of a planar code is the
value of the code with a crossing changed plus the sign of the crossing times `z` times the
value of the code with the crossing smoothed. -/
theorem homflyValue_skein (z : R) (X : Σ D : PD, D.Orientation) (hX : X.1.IsPlanar)
    (c : X.1.Crossing) :
    homflyValue 1 z 0 X = homflyValue 1 z 0 (switched X c) +
      (X.1.sign X.2 c : R) * z * homflyValue 1 z 0 (smoothed X c) := by
  have hδ : z * 0 = ((1 : Rˣ) : R) - (((1 : Rˣ)⁻¹ : Rˣ) : R) := by simp
  rw [(invariantUpTo hδ _).skein X hX le_rfl c]
  simp [coeffSwitch, coeffSmooth]

/-- **The value of a descending diagram.**  At `a = 1` and `δ = 0` a planar code with a
component, without bad crossings for some marking, has the value `1` if it has one component
and `0` otherwise. -/
theorem homflyValue_of_badSet_eq_empty (z : R) (X : Σ D : PD, D.Orientation) (hX : X.1.IsPlanar)
    (hne : 0 < X.1.numCrossings + X.1.loops) (t : X.1.Dart → ℕ) (ht : IsMarking X t)
    (hbad : badSet X t = ∅) :
    homflyValue 1 z 0 X = if X.1.numComponentsB = 1 then 1 else 0 := by
  have hδ : z * 0 = ((1 : Rˣ) : R) - (((1 : Rˣ)⁻¹ : Rˣ) : R) := by simp
  rw [← (invariantUpTo hδ _).marking X hX le_rfl t ht, descentValue_of_empty _ _ _ _ X t hbad]
  have hpos : 0 < X.1.numComponentsB := by
    by_cases h0 : X.1.numCrossings = 0
    · rw [numComponents_of_numCrossings_eq_zero _ h0]
      omega
    · exact numComponents_pos_of_crossing X.1 ⟨0, Nat.pos_of_ne_zero h0⟩
  split_ifs with h1
  · rw [h1, Nat.sub_self, pow_zero]
  · exact zero_pow (by omega)

/-- The value computed with given times of a planar code with `n + 1` crossings and a circle
without crossings is zero at `a = 1` and `δ = 0`, if the value is zero on the planar codes with
`n` crossings, a circle without crossings and another component. -/
theorem descentValue_eq_zero_of_loops_pos (z : R) {n : ℕ}
    (ih : ∀ Y : Σ D : PD, D.Orientation, Y.1.IsPlanar → Y.1.numCrossings = n → 0 < Y.1.loops →
      (0 < n ∨ 2 ≤ Y.1.loops) → homflyValue 1 z 0 Y = 0) :
    ∀ (k : ℕ) (X : Σ D : PD, D.Orientation) (t : X.1.Dart → ℕ), (badSet X t).card = k →
      X.1.IsPlanar → X.1.numCrossings = n + 1 → 0 < X.1.loops →
      descentValue 1 z 0 (homflyValue 1 z 0) X t = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
    intro X t hk hX hn hl
    by_cases h : (badSet X t).Nonempty
    · have hc := mem_badSet.mp (Finset.min'_mem _ h)
      have hloops : (smoothed X ((badSet X t).min' h)).1.loops =
          X.1.loops + X.1.resolveLoops ((badSet X t).min' h)
            (X.1.orientedState X.2 ((badSet X t).min' h)) := rfl
      have hcr := numCrossings_smoothed_add_one X ((badSet X t).min' h)
      have hres : n = 0 → 0 < X.1.resolveLoops ((badSet X t).min' h)
          (X.1.orientedState X.2 ((badSet X t).min' h)) := fun h0 =>
        X.1.resolveLoops_pos_of_numCrossings_eq_one (by omega) _ _
      have h2 : 0 < n ∨ 2 ≤ (smoothed X ((badSet X t).min' h)).1.loops := by
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · exact Or.inr (by have := hres h0; omega)
        · exact Or.inl h0
      rw [descentValue_of_nonempty _ _ _ _ X t h,
        ihk _ (hk ▸ card_badSet_switched hc) (switched X _) t rfl (isPlanar_switched hX _) hn hl,
        ih (smoothed X ((badSet X t).min' h)) (IsPlanar.smoothed hX _) (by omega) (by omega) h2]
      simp
    · rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [descentValue_of_empty _ _ _ _ X t h]
      have := X.1.loops_lt_numComponents ⟨0, by omega⟩
      exact zero_pow (by omega)

/-- At `a = 1` and `δ = 0` the value of a planar code with a circle without crossings and
another component is zero. -/
theorem homflyValue_eq_zero_of_loops_pos (z : R) :
    ∀ (n : ℕ) (X : Σ D : PD, D.Orientation), X.1.IsPlanar → X.1.numCrossings = n →
      0 < X.1.loops → (0 < n ∨ 2 ≤ X.1.loops) → homflyValue 1 z 0 X = 0 := by
  intro n
  induction n with
  | zero =>
    intro X _ hn hl h2
    rw [homflyValue_of_numCrossings_eq_zero _ _ _ X hn,
      numComponents_of_numCrossings_eq_zero _ hn]
    exact zero_pow (by omega)
  | succ n ih =>
    intro X hX hn hl _
    rw [homflyValue_eq]
    exact descentValue_eq_zero_of_loops_pos z ih _ X _ rfl hX hn hl

/-- **The value of a diagram with a circle without crossings.**  At `a = 1` and `δ = 0` a planar
code with a crossing and a circle without crossings has the value `0`. -/
theorem homflyValue_of_loops_pos (z : R) (X : Σ D : PD, D.Orientation) (hX : X.1.IsPlanar)
    (hn : 0 < X.1.numCrossings) (hl : 0 < X.1.loops) : homflyValue 1 z 0 X = 0 :=
  homflyValue_eq_zero_of_loops_pos z _ X hX rfl hl (Or.inl hn)

end conway

end FurtherProofs.RationalSurgery.LinkPoly
