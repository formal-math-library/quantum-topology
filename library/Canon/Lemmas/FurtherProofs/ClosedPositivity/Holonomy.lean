import Canon.Lemmas.FurtherProofs.ClosedPositivity.CircleChange
import Canon.Lemmas.FurtherProofs.ClosedPositivity.OrbitProducts

/-!
# The classes of the circles from the holonomy of the edges

Let the darts of a diagram on a surface have values in a group, the classes of their edges in the
fundamental group, with respect to paths from a base point to the crossings. The circle through a
dart then has a holonomy, the product of the values along the circle. Other darts of the circle and
the other direction give conjugate elements and their inverses.

* `next e s`: the next dart along a circle of the smoothing `s`;
* `loopClass`: the class of an element of the group, up to conjugation and inversion;
* `circleHol`: the holonomy of the circle through a dart.
-/

namespace FurtherProofs.ClosedPositivity

open StateCircles Function

section Group

variable {G : Type*} [Group G] {a b : G}

/-- The inverses of conjugate elements are conjugate. -/
theorem isConj_inv (h : IsConj a b) : IsConj a⁻¹ b⁻¹ := by
  obtain ⟨c, rfl⟩ := isConj_iff.1 h
  exact isConj_iff.2 ⟨c, by simp [mul_assoc]⟩

variable (G) in
/-- Two elements of a group are related if one is conjugate to the other one or to its inverse. -/
def conjInv : Setoid G where
  r a b := IsConj a b ∨ IsConj a b⁻¹
  iseqv :=
    { refl := fun a => Or.inl (IsConj.refl a)
      symm := fun h => h.imp IsConj.symm fun h => by simpa using (isConj_inv h).symm
      trans := by
        rintro a b c (h | h) (h' | h')
        · exact Or.inl (h.trans h')
        · exact Or.inr (h.trans h')
        · exact Or.inr (h.trans (isConj_inv h'))
        · exact Or.inl (h.trans (by simpa using isConj_inv h')) }

open Classical in
/-- The class of an element up to conjugation and inversion; `none` is the class of `1`. -/
noncomputable def loopClass (a : G) : Option (Quotient (conjInv G)) :=
  if a = 1 then none else some (Quotient.mk _ a)

/-- Only the neutral element has no class. -/
@[simp] theorem loopClass_eq_none : loopClass a = none ↔ a = 1 := by
  simp [loopClass]

/-- Elements that are conjugate up to inversion have the same class. -/
theorem loopClass_eq (h : conjInv G a b) : loopClass a = loopClass b := by
  have h1 : a = 1 ↔ b = 1 := by
    rcases h with h | h
    · exact ⟨fun h1 => isConj_one_right.1 (h1 ▸ h), fun h1 => isConj_one_left.1 (h1 ▸ h)⟩
    · exact ⟨fun h1 => inv_eq_one.1 (isConj_one_right.1 (h1 ▸ h)),
        fun h1 => isConj_one_left.1 (by simpa [h1] using h)⟩
  by_cases ha : a = 1
  · rw [loopClass, loopClass, if_pos ha, if_pos (h1.1 ha)]
  · rw [loopClass, loopClass, if_neg ha, if_neg (mt h1.2 ha), Quotient.sound h]

end Group

variable {C G : Type*} [Group G] {e : C × ZMod 4 → C × ZMod 4} {s : C → Bool}
  {hol : C × ZMod 4 → G}

/-- The next dart along a circle of the smoothing `s`: along the edge of `d` and then along
the arc. -/
def next (e : C × ZMod 4 → C × ZMod 4) (s : C → Bool) (d : C × ZMod 4) : C × ZMod 4 := arc s (e d)

section Next

variable (he : ∀ d, e (e d) = d)
include he

/-- Different darts have different next darts. -/
theorem next_injective : Injective (next e s) :=
  (Involutive.injective (arc_arc s)).comp (Involutive.injective he)

/-- A circle runs back from the other end of the edge of the next dart. -/
theorem next_edge_next (d : C × ZMod 4) : next e s (e (next e s d)) = e d := by
  simp [next, he]

/-- From the other end of its edge a dart leads to the other end of its arc. -/
theorem next_edge (d : C × ZMod 4) : next e s (e d) = arc s d := by
  rw [next, he]

/-- A circle runs back over any number of edges. -/
theorem iterate_next_edge (n : ℕ) (d : C × ZMod 4) :
    (next e s)^[n] (e ((next e s)^[n] d)) = e d := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply, iterate_succ_apply', next_edge_next he, ih]

variable (hne : ∀ d, e d ≠ d)
include hne

/-- **A circle does not return along an edge**: its two directions have different darts. -/
theorem iterate_next_ne_edge (n : ℕ) (d : C × ZMod 4) : (next e s)^[n] d ≠ e d := by
  intro h
  obtain ⟨k, rfl | rfl⟩ := n.even_or_odd'
  · have h1 := iterate_next_edge (s := s) he k d
    rw [← h, two_mul, iterate_add_apply] at h1
    exact hne _ ((next_injective he).iterate k h1)
  · have h1 := iterate_next_edge (s := s) he k d
    rw [← h, two_mul, add_assoc, iterate_add_apply, iterate_succ_apply'] at h1
    exact arc_ne s _ ((next_injective he).iterate k h1).symm

/-- A circle that runs on from a dart does not reach the other end of its arc. -/
theorem iterate_next_ne_arc (n : ℕ) (d : C × ZMod 4) : (next e s)^[n] d ≠ arc s d := by
  cases n with
  | zero => exact (arc_ne s d).symm
  | succ n =>
    rw [iterate_succ_apply', ← next_edge he]
    exact fun h => iterate_next_ne_edge he hne n d (next_injective he h)

end Next

/-- The holonomy of the circle of the smoothing `s` through the dart `d`, beginning with the edge
of `d`. -/
noncomputable def circleHol (e : C × ZMod 4 → C × ZMod 4) (hol : C × ZMod 4 → G) (s : C → Bool)
    (d : C × ZMod 4) : G :=
  turn (next e s) hol d

/-- The next darts lie on the same circle. -/
theorem circle_iterate_next (n : ℕ) (d : C × ZMod 4) : circle e s d ((next e s)^[n] d) := by
  induction n with
  | zero => exact Setoid.refl' _ _
  | succ n ih =>
    rw [iterate_succ_apply']
    exact Setoid.trans' _ ih (Setoid.trans' _ (circleSetoid_apply_left _ _ _)
      (circleSetoid_apply_right _ _ _))

/-- A circle that avoids a crossing has the same holonomy for both smoothings of the crossing. -/
theorem Avoids.circleHol_update [DecidableEq C] {c : C} {d : C × ZMod 4} (h : Avoids e s c d)
    (b : Bool) : circleHol e hol (Function.update s c b) d = circleHol e hol s d :=
  turn_congr fun k => arc_update_of_ne s b (h.fst_ne
    (Setoid.trans' _ (circle_iterate_next k d) (circleSetoid_apply_left _ _ _)))

section Holonomy

variable [Finite C] (he : ∀ d, e (e d) = d)
include he

/-- Circles are closed. -/
theorem mem_periodicPts_next (d : C × ZMod 4) : d ∈ periodicPts (next e s) :=
  (next_injective he).mem_periodicPts d

/-- The holonomies of a circle from one dart and from the next dart are conjugate. -/
theorem conjInv_circleHol_next (d : C × ZMod 4) :
    conjInv G (circleHol e hol s (next e s d)) (circleHol e hol s d) := by
  rw [circleHol, turn_apply (mem_periodicPts_next he d)]
  exact Or.inl (isConj_iff.2 ⟨hol d, by simp [mul_assoc, circleHol]⟩)

/-- From the other end of an edge a circle has the inverse holonomy, up to conjugation. -/
theorem conjInv_circleHol_edge (hhol : ∀ d, hol (e d) = (hol d)⁻¹) (d : C × ZMod 4) :
    conjInv G (circleHol e hol s (e d)) (circleHol e hol s d) := by
  refine (conjInv G).trans' (Or.inr ?_) (conjInv_circleHol_next he d)
  rw [circleHol, turn_reverse (mem_periodicPts_next he d) (next_injective he)
    (Involutive.injective he) (next_edge_next he) hhol, circleHol]

/-- From the other end of an arc a circle has the inverse holonomy, up to conjugation. -/
theorem conjInv_circleHol_arc (hhol : ∀ d, hol (e d) = (hol d)⁻¹) (d : C × ZMod 4) :
    conjInv G (circleHol e hol s (arc s d)) (circleHol e hol s d) := by
  rw [← next_edge he]
  exact (conjInv G).trans' (conjInv_circleHol_next he _) (conjInv_circleHol_edge he hhol d)

/-- **Two circles merge**: the holonomy of the new circle is the product of the holonomies. -/
theorem circleHol_merge [DecidableEq C] (hne : ∀ d, e d ≠ d) {c : C} {i : ZMod 4}
    (h : ¬ circle e s (c, i) (c, i + 2)) : circleHol e hol (update s c (!s c)) (c, i) =
      circleHol e hol s (c, i) * circleHol e hol s (c, i + 2) := by
  have key : ∀ i : ZMod 4, ¬ circle e s (c, i) (c, i + 2) → ∀ k,
      next e (update s c (!s c)) ((next e s)^[k] (c, i)) =
        if (next e s)^[k + 1] (c, i) = (c, i) then (c, i + 2) else (next e s)^[k + 1] (c, i) := by
    intro i h k
    rw [iterate_succ_apply']
    have h1 := circle_iterate_next (e := e) (s := s) (k + 1) (c, i)
    have h2 := iterate_next_ne_arc (s := s) he hne (k + 1) (c, i)
    rw [iterate_succ_apply'] at h1 h2
    rw [next] at h1 h2
    rw [next, next]
    generalize e ((next e s)^[k] (c, i)) = w at h1 h2 ⊢
    obtain ⟨c', j⟩ := w
    by_cases hc : c' = c
    · subst hc
      have hi : arc s (c', j) = (c', i) := by
        have h3 : ∀ (b : Bool) (i j : ZMod 4), j = i ∨ j = (if b then -1 else 1) - i ∨ j = i + 2 ∨
            j = (if b then -1 else 1) - (i + 2) := by decide
        rcases h3 (s c') i (arc s (c', j)).2 with h4 | h4 | h4 | h4
        · exact Prod.ext rfl h4
        · exact (h2 (Prod.ext rfl h4)).elim
        · exact absurd ((Prod.ext rfl h4 : arc s (c', j) = (c', i + 2)) ▸ h1) h
        · refine absurd (Setoid.trans' _ h1 ?_) h
          rw [show arc s (c', j) = arc s (c', i + 2) from Prod.ext rfl h4]
          exact Setoid.symm' _ (circleSetoid_apply_right _ _ _)
      rw [if_pos hi]
      have h3 : ∀ (b : Bool) (i j : ZMod 4), (if b then -1 else 1) - j = i →
          (if !b then -1 else 1) - j = i + 2 := by decide
      refine Prod.ext rfl ?_
      rw [arc, update_self]
      exact h3 _ _ _ (congrArg Prod.snd hi)
    · rw [if_neg fun h3 => hc (congrArg Prod.fst h3), arc_update_of_ne s _ hc]
  refine turn_merge (mem_periodicPts_next he _) (mem_periodicPts_next he _)
    (fun k hk => h (hk ▸ circle_iterate_next k _)) (key i h) fun k => ?_
  have h1 := key (i + 2) (fun h1 => h (by
    rw [add_assoc, show (2 + 2 : ZMod 4) = 0 from rfl, add_zero] at h1
    exact Setoid.symm' _ h1)) k
  rwa [add_assoc, show (2 + 2 : ZMod 4) = 0 from rfl, add_zero] at h1

end Holonomy

end FurtherProofs.ClosedPositivity
