import Canon.Lemmas.FurtherProofs.ClosedPositivity.LabelledStates
import Canon.Lemmas.StateCircles.ThreeTransitions
import Mathlib.Algebra.BigOperators.Finprod

/-!
# The circles of two states that differ at one crossing

If the smoothing of one crossing changes, then two circles merge, or one circle is cut in two, or
the darts are distributed on the circles as before (`circle_update`).

A sum over the circles changes accordingly (`finsum_quotient_sup_ofPair`).
-/

namespace FurtherProofs.ClosedPositivity

open StateCircles

section Setoid

variable {X : Type*}

/-- Related pairs give the same identification. -/
theorem sup_ofPair_congr (S : Setoid X) {u v u' v' : X} (hu : S u u') (hv : S v v') :
    S ⊔ Setoid.ofPair u v = S ⊔ Setoid.ofPair u' v' := by
  refine Setoid.ext fun x y => ?_
  rw [Setoid.sup_ofPair_rel, Setoid.sup_ofPair_rel]
  have hx : ∀ {a b : X}, S a b → (S x a ↔ S x b) := fun h =>
    ⟨fun k => S.trans' k h, fun k => S.trans' k (S.symm' h)⟩
  have hy : ∀ {a b : X}, S a b → (S a y ↔ S b y) := fun h =>
    ⟨fun k => S.trans' (S.symm' h) k, fun k => S.trans' h k⟩
  rw [hx hu, hx hv, hy hu, hy hv]

/-- The order of a pair does not matter. -/
theorem sup_ofPair_comm (S : Setoid X) (u v : X) :
    S ⊔ Setoid.ofPair u v = S ⊔ Setoid.ofPair v u := by
  refine Setoid.ext fun x y => ?_
  rw [Setoid.sup_ofPair_rel, Setoid.sup_ofPair_rel]
  exact or_congr_right or_comm

/-- A function that is constant on the classes of `S` and agrees on `u` and `v` is constant on the
classes that arise when `u` and `v` are identified. -/
theorem eq_of_sup_ofPair {S : Setoid X} {u v : X} {α : Type*} {g : X → α}
    (hg : ∀ x y, S x y → g x = g y) (huv : g u = g v) {x y : X} (h : (S ⊔ Setoid.ofPair u v) x y) :
    g x = g y := by
  rcases (Setoid.sup_ofPair_rel S u v x y).mp h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hg _ _ h
  · rw [hg _ _ h1, huv, hg _ _ h2]
  · rw [hg _ _ h1, ← huv, hg _ _ h2]

/-- The values of `g` at the representatives of the classes, if `g` is constant on classes. -/
theorem apply_out {S : Setoid X} {α : Type*} {g : X → α} (hg : ∀ x y, S x y → g x = g y) (x : X) :
    g (Quotient.mk S x).out = g x :=
  hg _ _ (Quotient.mk_out x)

/-- **Sums over classes.** Identify two classes of an equivalence relation on a finite type. If `g`
is constant on the old classes, `g'` on the new ones and they agree away from the two classes, then
the sums over all classes differ by the values on the two classes and on the new one. -/
theorem finsum_quotient_sup_ofPair [Finite X] {S : Setoid X} {u v : X} (huv : ¬ S u v)
    {g g' : X → ℤ} (hg : ∀ x y, S x y → g x = g y)
    (hg' : ∀ x y, (S ⊔ Setoid.ofPair u v) x y → g' x = g' y)
    (h : ∀ x, ¬ S x u → ¬ S x v → g' x = g x) :
    ∑ᶠ q : Quotient S, g q.out =
      ∑ᶠ q : Quotient (S ⊔ Setoid.ofPair u v), g' q.out + g u + g v - g' u := by
  classical
  have := Fintype.ofFinite (Quotient S)
  have := Fintype.ofFinite (Quotient (S ⊔ Setoid.ofPair u v))
  have hvu : Quotient.mk S v ∈ (Finset.univ : Finset (Quotient S)).erase (Quotient.mk S u) :=
    Finset.mem_erase.mpr ⟨fun h => huv (S.symm' (Quotient.exact h)), Finset.mem_univ _⟩
  have hmk : ∀ (q : Quotient S) (x : X), S q.out x ↔ q = Quotient.mk S x := fun q x => by
    rw [← Quotient.eq, Quotient.out_eq]
  have hbij : ∑ q ∈ (Finset.univ.erase (Quotient.mk S u)).erase (Quotient.mk S v), g q.out =
      ∑ q ∈ Finset.univ.erase (Quotient.mk (S ⊔ Setoid.ofPair u v) u), g' q.out := by
    have hmem : ∀ q ∈ (Finset.univ.erase (Quotient.mk S u)).erase (Quotient.mk S v),
        ¬ S q.out u ∧ ¬ S q.out v := fun q hq => by
      rw [Finset.mem_erase, Finset.mem_erase] at hq
      exact ⟨fun h => hq.2.1 ((hmk _ _).mp h), fun h => hq.1 ((hmk _ _).mp h)⟩
    refine Finset.sum_bij (fun q _ => Quotient.mk (S ⊔ Setoid.ofPair u v) q.out) ?_ ?_ ?_ ?_
    · intro q hq
      refine Finset.mem_erase.mpr ⟨fun h0 => ?_, Finset.mem_univ _⟩
      have h1 := Quotient.exact h0
      rcases (Setoid.sup_ofPair_rel S u v _ _).mp h1 with h2 | ⟨h2, -⟩ | ⟨h2, -⟩
      · exact (hmem q hq).1 h2
      · exact (hmem q hq).1 h2
      · exact (hmem q hq).2 h2
    · intro q hq q' hq' h0
      have h1 := Quotient.exact h0
      rcases (Setoid.sup_ofPair_rel S u v _ _).mp h1 with h2 | ⟨h2, -⟩ | ⟨h2, -⟩
      · exact ((hmk _ _).mp h2).trans (Quotient.out_eq q')
      · exact absurd h2 (hmem q hq).1
      · exact absurd h2 (hmem q hq).2
    · intro b hb
      have hb' : ¬ (S ⊔ Setoid.ofPair u v) b.out u := fun h0 =>
        (Finset.mem_erase.mp hb).1 ((Quotient.out_eq b).symm.trans (Quotient.sound h0))
      rw [Setoid.sup_ofPair_rel] at hb'
      refine ⟨Quotient.mk S b.out, Finset.mem_erase.mpr ⟨fun h0 => ?_,
        Finset.mem_erase.mpr ⟨fun h0 => ?_, Finset.mem_univ _⟩⟩, ?_⟩
      · exact hb' (Or.inr (Or.inr ⟨Quotient.exact h0, S.refl' u⟩))
      · exact hb' (Or.inl (Quotient.exact h0))
      · refine Eq.trans (Quotient.sound ?_) (Quotient.out_eq b)
        exact (le_sup_left : S ≤ _) (Quotient.mk_out b.out)
    · intro q hq
      rw [apply_out hg', h _ (hmem q hq).1 (hmem q hq).2]
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (Quotient.mk S u)),
    ← Finset.add_sum_erase _ _ hvu,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (Quotient.mk (S ⊔ Setoid.ofPair u v) u)),
    hbij, apply_out hg, apply_out hg, apply_out hg']
  ring

end Setoid

variable {C : Type*} {e : C × ZMod 4 → C × ZMod 4}

/-- Every dart at a crossing lies on the circle of `(c, 0)` or on that of `(c, 2)`. -/
theorem circle_zero_or_two (s : C → Bool) (c : C) (i : ZMod 4) :
    circle e s (c, i) (c, 0) ∨ circle e s (c, i) (c, 2) := by
  have h1 := circleSetoid_apply_right e (arc s) (c, i)
  have key : ∀ (b : Bool) (i : ZMod 4),
      i = 0 ∨ i = 2 ∨ (if b then -1 else 1) - i = 0 ∨ (if b then -1 else 1) - i = 2 := by decide
  rcases key (s c) i with rfl | rfl | h | h
  · exact Or.inl (Setoid.refl' _ _)
  · exact Or.inr (Setoid.refl' _ _)
  · exact Or.inl (by rwa [arc, h] at h1)
  · exact Or.inr (by rwa [arc, h] at h1)

/-- The circle through the dart `d` avoids the crossing `c`. -/
def Avoids (e : C × ZMod 4 → C × ZMod 4) (s : C → Bool) (c : C) (d : C × ZMod 4) : Prop :=
  ¬ circle e s d (c, 0) ∧ ¬ circle e s d (c, 2)

/-- The darts of a circle that avoids a crossing belong to other crossings. -/
theorem Avoids.fst_ne {s : C → Bool} {c : C} {d d' : C × ZMod 4} (h : Avoids e s c d)
    (hd : circle e s d d') : d'.1 ≠ c := by
  rintro rfl
  rcases circle_zero_or_two (e := e) s d'.1 d'.2 with h' | h'
  · exact h.1 (Setoid.trans' _ hd h')
  · exact h.2 (Setoid.trans' _ hd h')

/-- A change of the smoothing at one crossing keeps the arcs at the others. -/
theorem arc_update_of_ne [DecidableEq C] (s : C → Bool) {c : C} (b : Bool) {d : C × ZMod 4}
    (h : d.1 ≠ c) : arc (Function.update s c b) d = arc s d := by
  rw [arc, arc, Function.update_of_ne h]

/-- **Change of one smoothing.** Two circles merge, or one is cut in two, or the darts of the
circles stay the same and both arcs at the crossing lie on one circle. -/
theorem circle_update [Finite C] [DecidableEq C] (he : ∀ d, e (e d) = d) (hne : ∀ d, e d ≠ d)
    (s : C → Bool) (c : C) :
    (¬ circle e s (c, 0) (c, 2) ∧ circle e (Function.update s c (!s c)) =
        circle e s ⊔ Setoid.ofPair (c, 0) (c, 2)) ∨
      (¬ circle e (Function.update s c (!s c)) (c, 0) (c, 2) ∧
        circle e s = circle e (Function.update s c (!s c)) ⊔ Setoid.ofPair (c, 0) (c, 2)) ∨
      (circle e s (c, 0) (c, 2) ∧ circle e (Function.update s c (!s c)) = circle e s) := by
  -- the strands of the diagram cut open at `c`
  let τ : C × ZMod 4 → C × ZMod 4 := fun d => if d.1 = c then d else arc s d
  have hτ : ∀ d, τ (τ d) = d := by
    intro d
    by_cases hd : d.1 = c <;> simp [τ, hd]
  have hfix : ∀ d, τ d = d ↔ d.1 = c := by
    intro d
    by_cases hd : d.1 = c
    · simp [τ, hd]
    · simp [τ, hd, arc_ne]
  set O := circleSetoid e τ with hO
  have hpartner : ∀ i : ZMod 4, ∃ j, j ≠ i ∧ O (c, i) (c, j) ∧
      ∀ k, O (c, i) (c, k) → k = i ∨ k = j := by
    intro i
    obtain ⟨⟨c', j⟩, h1, h2, h3, h4, -⟩ := exists_partner (α := Function.Involutive.toPerm e he)
      (τ := Function.Involutive.toPerm τ hτ) he hne hτ (s := (c, i)) ((hfix _).mpr rfl)
    obtain rfl : c' = c := (hfix _).mp h2
    refine ⟨j, fun h => h1 (h ▸ rfl), h3, fun k hk => ?_⟩
    exact (h4 (c', k) hk ((hfix _).mpr rfl)).imp (congrArg Prod.snd) (congrArg Prod.snd)
  -- both states close the strands again
  have hclose : ∀ t : C → Bool, (∀ x, x ≠ c → t x = s x) → circle e t =
      O ⊔ Setoid.ofPair (c, 0) (arc t (c, 0)) ⊔ Setoid.ofPair (c, 2) (arc t (c, 2)) := by
    intro t ht
    have hcorner : ∀ (i : ZMod 4) (b : Bool), i = 0 ∨ i = (if b then -1 else 1) - 0 ∨ i = 2 ∨
        i = (if b then -1 else 1) - 2 := by decide
    refine circleSetoid_eq_sup e τ (arc t) _ _ _ _ (fun x h1 h2 h3 h4 => ?_) ?_ ?_
    · have hx : x.1 ≠ c := by
        rintro rfl
        rcases hcorner x.2 (t x.1) with h | h | h | h
        · exact h1 (Prod.ext rfl h)
        · exact h2 (Prod.ext rfl h)
        · exact h3 (Prod.ext rfl h)
        · exact h4 (Prod.ext rfl h)
      simp [τ, hx, arc, ht x.1 hx]
    · simp [hfix]
    · simp
  set T := O ⊔ Setoid.ofPair (c, 0) (c, 3) ⊔ Setoid.ofPair (c, 2) (c, 1) with hT
  set F := O ⊔ Setoid.ofPair (c, 0) (c, 1) ⊔ Setoid.ofPair (c, 2) (c, 3) with hF
  have htrue : ∀ t : C → Bool, (∀ x, x ≠ c → t x = s x) → t c = true → circle e t = T := by
    intro t ht htc
    rw [hclose t ht]
    simp only [arc, htc, if_true]
    rfl
  have hfalse : ∀ t : C → Bool, (∀ x, x ≠ c → t x = s x) → t c = false → circle e t = F := by
    intro t ht htc
    rw [hclose t ht]
    simp only [arc, htc, Bool.false_eq_true, if_false]
    rfl
  -- the three ways in which the strands join the four darts
  have key : (¬ T (c, 0) (c, 2) ∧ F = T ⊔ Setoid.ofPair (c, 0) (c, 2)) ∨
      (¬ F (c, 0) (c, 2) ∧ T = F ⊔ Setoid.ofPair (c, 0) (c, 2)) ∨
      (T (c, 0) (c, 2) ∧ F = T) := by
    have hcases : ∀ j : ZMod 4, j ≠ 0 → j = 1 ∨ j = 2 ∨ j = 3 := by decide
    have hcases₂ : ∀ j : ZMod 4, j ≠ 2 → j = 0 ∨ j = 1 ∨ j = 3 := by decide
    have hcases₁ : ∀ j : ZMod 4, j ≠ 1 → j = 0 ∨ j = 2 ∨ j = 3 := by decide
    obtain ⟨j, hj0, hj, hj'⟩ := hpartner 0
    rcases hcases j hj0 with rfl | rfl | rfl
    · have hO : ¬ O (c, 0) (c, 2) := fun h => absurd (hj' 2 h) (by decide)
      have h23 : O (c, 2) (c, 3) := by
        obtain ⟨k, hk2, hk, -⟩ := hpartner 2
        rcases hcases₂ k hk2 with rfl | rfl | rfl
        · exact absurd (O.symm' hk) hO
        · exact absurd (O.trans' hj (O.symm' hk)) hO
        · exact hk
      have hFO : F = O := by
        rw [hF, Setoid.sup_ofPair_eq_self O hj, Setoid.sup_ofPair_eq_self O h23]
      refine Or.inr (Or.inl ⟨hFO ▸ hO, ?_⟩)
      rw [hFO, hT, sup_ofPair_congr O (O.refl' _) (O.symm' h23), Setoid.sup_ofPair_eq_self]
      exact Setoid.trans' _ (Setoid.symm' _ ((le_sup_right : Setoid.ofPair _ _ ≤ _)
        (Setoid.ofPair_rel _ _))) ((le_sup_left : O ≤ _) hj)
    · have h13 : O (c, 1) (c, 3) := by
        obtain ⟨k, hk1, hk, -⟩ := hpartner 1
        rcases hcases₁ k hk1 with rfl | rfl | rfl
        · exact absurd (hj' 1 (O.symm' hk)) (by decide)
        · exact absurd (hj' 1 (O.trans' hj (O.symm' hk))) (by decide)
        · exact hk
      refine Or.inr (Or.inr ⟨(le_sup_left.trans le_sup_left : O ≤ T) hj, ?_⟩)
      have h01 : (O ⊔ Setoid.ofPair (c, 0) (c, 1)) (c, 2) (c, 1) :=
        Setoid.trans' _ (Setoid.symm' _ ((le_sup_left : O ≤ _) hj))
          ((le_sup_right : Setoid.ofPair _ _ ≤ _) (Setoid.ofPair_rel _ _))
      rw [hF, hT, sup_ofPair_congr O (O.refl' (c, 0)) (O.symm' h13),
        Setoid.sup_ofPair_eq_self _ h01,
        Setoid.sup_ofPair_eq_self _ (Setoid.trans' _ h01 ((le_sup_left : O ≤ _) h13))]
    · have hO : ¬ O (c, 0) (c, 2) := fun h => absurd (hj' 2 h) (by decide)
      have h21 : O (c, 2) (c, 1) := by
        obtain ⟨k, hk2, hk, -⟩ := hpartner 2
        rcases hcases₂ k hk2 with rfl | rfl | rfl
        · exact absurd (O.symm' hk) hO
        · exact hk
        · exact absurd (O.trans' hj (O.symm' hk)) hO
      have hTO : T = O := by
        rw [hT, Setoid.sup_ofPair_eq_self O hj, Setoid.sup_ofPair_eq_self O h21]
      refine Or.inl ⟨hTO ▸ hO, ?_⟩
      rw [hTO, hF, sup_ofPair_congr O (O.refl' _) (O.symm' h21), Setoid.sup_ofPair_eq_self]
      exact Setoid.trans' _ (Setoid.symm' _ ((le_sup_right : Setoid.ofPair _ _ ≤ _)
        (Setoid.ofPair_rel _ _))) ((le_sup_left : O ≤ _) hj)
  have hs' : ∀ x, x ≠ c → Function.update s c (!s c) x = s x := fun x hx =>
    Function.update_of_ne hx _ _
  rcases Bool.eq_false_or_eq_true (s c) with hsc | hsc
  rotate_left
  · rw [hfalse s (fun _ _ => rfl) hsc, htrue _ hs' (by simp [hsc])]
    rcases key with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨h.2 ▸ h.1, h.2.symm⟩)
  · rw [htrue s (fun _ _ => rfl) hsc, hfalse _ hs' (by simp [hsc])]
    exact key

end FurtherProofs.ClosedPositivity
