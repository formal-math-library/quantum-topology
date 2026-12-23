/-
The passage of a cycle from the split quotient before a step to the one after it.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.SplitQuotient
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Transfer along a step

A map between two complexes with split quotients that acts there on the second coordinate alone
commutes there with the second differentials, and these square to zero when the complexes and the
first differential do.  So a step only has to show that its matrix is a homotopy equivalence of
two such differentials.  A step through a middle complex needs no split quotient there, only the
numbering of the pairs.

## Main results

* `FloerTheory.BorderedUniqueness.actsOnSecond_mul`: two maps that act on the second coordinate.
* `FloerTheory.BorderedUniqueness.IsSplitQuotient.right_mul_self`: the second differential squares
  to zero.
* `FloerTheory.BorderedUniqueness.IsSplitQuotient.right_comm`: the matrix commutes with them.
* `FloerTheory.BorderedUniqueness.HasEquivalenceCycle.transfer`: the step.
-/

namespace FloerTheory.BorderedUniqueness

open Matrix

variable {A Y Y' Y'' X X' X'' : Type*} [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y]
  [Fintype Y'] [DecidableEq Y'] [Fintype X] [Fintype X'] {s : A → ZMod 2} {t : Y → ZMod 2}
  {t' : Y' → ZMod 2} {t'' : Y'' → ZMod 2} {dA : Matrix A A (ZMod 2)}

omit [DecidableEq A] [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] [Fintype X] in
/-- A sum over the complex after maps with no entry from outside the pairs is one over pairs. -/
theorem sum_eq_sum_pairs [Fintype Y'] {e : {p : A × Y' // s p.1 = t' p.2} → X'}
    (he : Function.Injective e) {f : X' → ZMod 2} (hf : ∀ x, x ∉ Set.range e → f x = 0) :
    ∑ x, f x = ∑ r, f (e r) := by
  classical
  rw [← Finset.sum_image (f := f) he.injOn]
  exact (Finset.sum_subset (Finset.subset_univ _) fun x _ hx =>
    hf x fun ⟨r, hr⟩ => hx (Finset.mem_image.2 ⟨r, Finset.mem_univ _, hr⟩)).symm

omit [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] in
/-- A sum over pairs with one first coordinate is one over its fibre. -/
theorem sum_pairs_eq [Fintype Y] (a : A) {g : Y → ZMod 2} (hg : ∀ y, s a ≠ t y → g y = 0)
    {f : {p : A × Y // s p.1 = t p.2} → ZMod 2}
    (hf : ∀ r, f r = if r.1.1 = a then g r.1.2 else 0) : ∑ r, f r = ∑ y, g y := by
  classical
  have h : ∀ r : {p : A × Y // s p.1 = t p.2}, f r =
      (fun p : A × Y => if p.1 = a then g p.2 else 0) r.1 := hf
  rw [Finset.sum_congr rfl fun r _ => h r, ← Finset.sum_subtype
    (Finset.univ.filter fun p : A × Y => s p.1 = t p.2) (by simp)
    (fun p : A × Y => if p.1 = a then g p.2 else 0), Finset.sum_filter_of_ne fun p _ hp => ?_]
  · simp [Fintype.sum_prod_type, Finset.sum_ite_irrel, Finset.sum_ite_eq']
  · by_contra hne
    by_cases hpa : p.1 = a
    · exact hp (by simp [hpa, hg p.2 (hpa ▸ hne)])
    · exact hp (by simp [hpa])

omit [Fintype Y] [DecidableEq Y] [DecidableEq Y'] [Fintype X] in
/-- **Two steps.**  If two maps have no entry into the pairs from outside the pairs and act there
on the second coordinate alone, so does their product, by the product matrix. -/
theorem actsOnSecond_mul {e : {p : A × Y // s p.1 = t p.2} → X}
    {e' : {p : A × Y' // s p.1 = t' p.2} → X'} {e'' : {p : A × Y'' // s p.1 = t'' p.2} → X''}
    (he' : Function.Injective e') {F : Matrix X X' (ZMod 2)} {F' : Matrix X' X'' (ZMod 2)}
    {G : Matrix Y Y' (ZMod 2)} {G' : Matrix Y' Y'' (ZMod 2)} (hG : IsIdemCompatible t t' G)
    (hG' : IsIdemCompatible t' t'' G') (hout : ∀ x, x ∉ Set.range e → ∀ q, F x (e' q) = 0)
    (hblock : ∀ p q, F (e p) (e' q) = if p.1.1 = q.1.1 then G p.1.2 q.1.2 else 0)
    (hout' : ∀ x, x ∉ Set.range e' → ∀ q, F' x (e'' q) = 0)
    (hblock' : ∀ p q, F' (e' p) (e'' q) = if p.1.1 = q.1.1 then G' p.1.2 q.1.2 else 0) :
    (∀ x, x ∉ Set.range e → ∀ q, (F * F') x (e'' q) = 0) ∧
      (∀ p q, (F * F') (e p) (e'' q) = if p.1.1 = q.1.1 then (G * G') p.1.2 q.1.2 else 0) ∧
      IsIdemCompatible t t'' (G * G') := by
  refine ⟨fun x hx q => ?_, fun p q => ?_, hG.mul hG'⟩
  · rw [mul_apply, sum_eq_sum_pairs he' fun m hm => by rw [hout' m hm q, mul_zero]]
    exact Finset.sum_eq_zero fun r _ => by rw [hout x hx r, zero_mul]
  rw [mul_apply, sum_eq_sum_pairs he' fun m hm => by rw [hout' m hm q, mul_zero]]
  rw [sum_pairs_eq p.1.1 (g := fun y => G p.1.2 y * if p.1.1 = q.1.1 then G' y q.1.2 else 0)
    (fun y hy => by rw [hG p.1.2 y (p.2 ▸ hy), zero_mul]) fun r => ?_]
  · by_cases h : p.1.1 = q.1.1
    · simp [h, mul_apply]
    · simp [h]
  · rw [hblock, hblock']
    by_cases h : r.1.1 = p.1.1
    · simp [h]
    · simp [h, Ne.symm h]

omit [Fintype Y'] [DecidableEq Y'] [Fintype X'] in
/-- **The second differential squares to zero** when the complex and the first one do and every
idempotent has a first coordinate. -/
theorem IsSplitQuotient.right_mul_self {e : {p : A × Y // s p.1 = t p.2} → X}
    {d : Matrix X X (ZMod 2)} {dR : Matrix Y Y (ZMod 2)} (h : IsSplitQuotient e d dA dR)
    (hd : d * d = 0) (hA : dA * dA = 0) (hA' : IsIdemCompatible s s dA)
    (hR : IsIdemCompatible t t dR) (hsur : ∀ y, ∃ a, s a = t y) : dR * dR = 0 := by
  obtain ⟨he, hout, hsplit⟩ := h
  ext y y'
  by_cases hy : t y = t y'
  swap
  · exact (hR.mul hR) y y' hy
  obtain ⟨a, ha⟩ := hsur y
  have h0 := congrFun (congrFun hd (e ⟨(a, y), ha⟩)) (e ⟨(a, y'), ha.trans hy⟩)
  rw [mul_apply, sum_eq_sum_pairs he fun x hx => by rw [hout x hx, mul_zero]] at h0
  simp only [hsplit] at h0
  rw [Matrix.zero_apply] at h0 ⊢
  -- the terms with both arrows in the first coordinate
  have hAA : ∑ r : {p : A × Y // s p.1 = t p.2},
      (if y = r.1.2 then dA r.1.1 a else 0) * (if r.1.2 = y' then dA a r.1.1 else 0) = 0 := by
    classical
    calc _ = ∑ p : A × Y, (if p.2 = y ∧ y = y' then dA a p.1 * dA p.1 a else 0) := by
          rw [← Finset.sum_filter_of_ne (p := fun p : A × Y => s p.1 = t p.2) (fun p _ hp => ?_),
            Finset.sum_subtype (p := fun p : A × Y => s p.1 = t p.2)
              (Finset.univ.filter fun p : A × Y => s p.1 = t p.2) (by simp)]
          · refine Finset.sum_congr rfl fun r _ => ?_
            by_cases h1 : y = r.1.2
            · subst h1
              by_cases h2 : r.1.2 = y' <;> simp [h2, mul_comm]
            · simp [h1, Ne.symm h1]
          · by_contra hne
            by_cases hc : p.2 = y ∧ y = y'
            · rw [if_pos hc, hA' a p.1 (by rw [ha, ← hc.1]; exact Ne.symm hne)] at hp
              exact hp (zero_mul _)
            · exact hp (if_neg hc)
      _ = _ := by
          rw [Fintype.sum_prod_type]
          by_cases hyy : y = y'
          · simpa [hyy, mul_apply] using congrFun (congrFun hA a) a
          · simp [hyy]
  simp only [add_mul, mul_add, Finset.sum_add_distrib, hAA, zero_add] at h0
  rw [sum_pairs_eq a (g := fun z => dR y z * if z = y' then dA a a else 0)
      (fun z hz => by rw [hR y z (ha ▸ hz), zero_mul]) (fun r => ?_),
    sum_pairs_eq a (g := fun z => (if y = z then dA a a else 0) * dR z y')
      (fun z hz => by rw [hR z y' (fun h => hz (ha.trans (hy.trans h.symm))), mul_zero])
      (fun r => ?_),
    sum_pairs_eq a (g := fun z => dR y z * dR z y')
      (fun z hz => by rw [hR y z (ha ▸ hz), zero_mul]) (fun r => ?_)] at h0
  · simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, if_true, mul_comm (dA a a)] at h0
    rw [mul_apply]
    calc ∑ z, dR y z * dR z y'
        = dR y y' * dA a a + dR y y' * dA a a + ∑ z, dR y z * dR z y' := by
          rw [CharTwo.add_self_eq_zero, zero_add]
      _ = 0 := by rw [← h0]; abel
  all_goals
    by_cases hr : r.1.1 = a
    · simp [hr]
    · simp [hr, Ne.symm hr]

omit [DecidableEq Y'] in
/-- **The matrix of a step commutes** with the second differentials. -/
theorem IsSplitQuotient.right_comm [DecidableEq Y'] {e : {p : A × Y // s p.1 = t p.2} → X}
    {e' : {p : A × Y' // s p.1 = t' p.2} → X'} {d : Matrix X X (ZMod 2)}
    {d' : Matrix X' X' (ZMod 2)} {dR : Matrix Y Y (ZMod 2)} {dR' : Matrix Y' Y' (ZMod 2)}
    (h : IsSplitQuotient e d dA dR) (h' : IsSplitQuotient e' d' dA dR')
    (hR : IsIdemCompatible t t dR) (hR' : IsIdemCompatible t' t' dR')
    {F : Matrix X X' (ZMod 2)} {G : Matrix Y Y' (ZMod 2)} (hG : IsIdemCompatible t t' G)
    (hF : d * F = F * d') (hout : ∀ x, x ∉ Set.range e → ∀ q, F x (e' q) = 0)
    (hblock : ∀ p q, F (e p) (e' q) = if p.1.1 = q.1.1 then G p.1.2 q.1.2 else 0)
    (hsur : ∀ y, ∃ a, s a = t y) : dR * G = G * dR' := by
  ext y y'
  by_cases hy : t y = t' y'
  swap
  · rw [(hR.mul hG) y y' hy, (hG.mul hR') y y' hy]
  obtain ⟨a, ha⟩ := hsur y
  have h0 := congrFun (congrFun hF (e ⟨(a, y), ha⟩)) (e' ⟨(a, y'), ha.trans hy⟩)
  rw [mul_apply, mul_apply, sum_eq_sum_pairs h.1 fun x hx => by rw [hout x hx, mul_zero],
    sum_eq_sum_pairs h'.1 fun x hx => by rw [h'.2.1 x hx, mul_zero]] at h0
  simp only [h.2.2, h'.2.2, hblock, add_mul, mul_add, Finset.sum_add_distrib] at h0
  rw [sum_pairs_eq a (g := fun z => (if y = z then dA a a else 0) * G z y')
      (fun z hz => by rw [hG z y' (fun h => hz (ha.trans (hy.trans h.symm))), mul_zero])
      (fun r => ?_),
    sum_pairs_eq a (g := fun z => dR y z * G z y')
      (fun z hz => by rw [hR y z (ha ▸ hz), zero_mul]) (fun r => ?_),
    sum_pairs_eq a (g := fun z => G y z * if z = y' then dA a a else 0)
      (fun z hz => by rw [hG y z (ha ▸ hz), zero_mul]) (fun r => ?_),
    sum_pairs_eq a (g := fun z => G y z * dR' z y')
      (fun z hz => by rw [hG y z (ha ▸ hz), zero_mul]) (fun r => ?_)] at h0
  · simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, if_true, mul_comm (dA a a)] at h0
    rw [mul_apply, mul_apply]
    exact add_left_cancel h0
  all_goals
    by_cases hr : r.1.1 = a
    · simp [hr]
    · simp [hr, Ne.symm hr]

/-- **The step.**  A map that acts on the second coordinate alone keeps the cycles that give
homotopy equivalences as soon as its matrix is one between differentials that square to zero and
that it commutes with. -/
theorem HasEquivalenceCycle.transfer {e : {p : A × Y // s p.1 = t p.2} → X}
    {e' : {p : A × Y' // s p.1 = t' p.2} → X'} {d : Matrix X X (ZMod 2)}
    {d' : Matrix X' X' (ZMod 2)} {dR : Matrix Y Y (ZMod 2)} {dR' : Matrix Y' Y' (ZMod 2)}
    (hc : HasEquivalenceCycle e d dA dR) (h : IsSplitQuotient e d dA dR)
    (h' : IsSplitQuotient e' d' dA dR') (hR : IsIdemCompatible t t dR)
    (hR' : IsIdemCompatible t' t' dR') (hA : dA * dA = 0) (hA' : IsIdemCompatible s s dA)
    (hd : d * d = 0) (hd' : d' * d' = 0) (hsur : ∀ y, ∃ a, s a = t y)
    (hsur' : ∀ y, ∃ a, s a = t' y) {F : Matrix X X' (ZMod 2)} {G : Matrix Y Y' (ZMod 2)}
    (hG : IsIdemCompatible t t' G) (hF : d * F = F * d')
    (hout : ∀ x, x ∉ Set.range e → ∀ q, F x (e' q) = 0)
    (hblock : ∀ p q, F (e p) (e' q) = if p.1.1 = q.1.1 then G p.1.2 q.1.2 else 0)
    (heq : dR * dR = 0 → dR' * dR' = 0 → dR * G = G * dR' →
      IsMatrixEquivalence t dR t' dR' G) : HasEquivalenceCycle e' d' dA dR' :=
  hc.map h.1 hF hout hblock (heq (h.right_mul_self hd hA hA' hR hsur)
    (h'.right_mul_self hd' hA hA' hR' hsur') (h.right_comm h' hR hR' hG hF hout hblock hsur))

end FloerTheory.BorderedUniqueness
