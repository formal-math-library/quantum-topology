/-
Iterated differences of functions of integer vectors.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Iterated differences with a step

For a step `L` the difference of a function on integer vectors in the coordinate `c` is
`f (g + L e_c) - f g`, and `diffSet L R f` is its iteration over the coordinates in `R`.  A function
that is affine in every coordinate on the classes modulo `L` has periodic iterated differences.
The determinant of a matrix with variable diagonal is such a function, and its differences are
principal minors.

## Main definitions

* `HenningsSmall.diffSet L R f`: the iterated difference.
* `HenningsSmall.IsAffineStep L f`: affine in every coordinate with the step `L`.
* `HenningsSmall.minorRows M S`: the matrix `M` with the rows in `S` made unit rows.
-/

open Finset Matrix

namespace HenningsSmall

variable {ι : Type*} [DecidableEq ι] {k : Type*} [CommRing k] (L : ℤ)

/-- The vector with the step at the coordinates in `S`. -/
def stepVec (S : Finset ι) (c : ι) : ℤ := if c ∈ S then L else 0

/-- The iterated difference over the coordinates in `R`. -/
def diffSet (R : Finset ι) (f : (ι → ℤ) → k) (g : ι → ℤ) : k :=
  ∑ S ∈ R.powerset, (-1) ^ (R.card - S.card) * f (g + stepVec L S)

/-- The difference in one coordinate. -/
def diffOne (c : ι) (f : (ι → ℤ) → k) (g : ι → ℤ) : k := f (g + Pi.single c L) - f g

/-- A function affine in every coordinate on each class modulo the step. -/
def IsAffineStep (f : (ι → ℤ) → k) : Prop :=
  ∀ c g, f (g + Pi.single c (2 * L)) - 2 * f (g + Pi.single c L) + f g = 0

/-- No step at all. -/
@[simp] theorem stepVec_empty : stepVec L (∅ : Finset ι) = 0 := by
  funext c; simp [stepVec]

/-- The step at one coordinate more. -/
theorem stepVec_insert {c : ι} {S : Finset ι} (hc : c ∉ S) :
    stepVec L (insert c S) = stepVec L S + Pi.single c L := by
  funext d
  by_cases hd : d = c
  · subst hd; simp [stepVec, hc]
  · simp [stepVec, hd]

/-- The iterated difference over no coordinates. -/
@[simp] theorem diffSet_empty (f : (ι → ℤ) → k) (g : ι → ℤ) : diffSet L ∅ f g = f g := by
  simp [diffSet]

/-- One more coordinate is one more difference. -/
theorem diffSet_insert {c : ι} {R : Finset ι} (hc : c ∉ R) (f : (ι → ℤ) → k) (g : ι → ℤ) :
    diffSet L (insert c R) f g = diffSet L R (diffOne L c f) g := by
  rw [diffSet, sum_powerset_insert hc]
  simp only [diffSet, diffOne, mul_sub, ← sum_add_distrib]
  refine sum_congr rfl fun S hS => ?_
  have hS' := mem_powerset.1 hS
  have hcS : c ∉ S := fun h => hc (hS' h)
  have hle := card_le_card hS'
  rw [stepVec_insert L hcS, card_insert_of_notMem hc, card_insert_of_notMem hcS,
    Nat.succ_sub hle, Nat.succ_sub_succ_eq_sub, pow_succ, ← add_assoc]
  ring

/-- The iterated difference commutes with the difference in one coordinate. -/
theorem diffSet_diffOne (c : ι) (R : Finset ι) (f : (ι → ℤ) → k) (g : ι → ℤ) :
    diffSet L R (diffOne L c f) g = diffOne L c (diffSet L R f) g := by
  rw [diffSet, diffOne, diffSet, diffSet, ← sum_sub_distrib]
  refine sum_congr rfl fun S _ => ?_
  rw [diffOne, mul_sub, add_right_comm]

/-- The last coordinate of an iterated difference, taken outside. -/
theorem diffSet_insert' {c : ι} {R : Finset ι} (hc : c ∉ R) (f : (ι → ℤ) → k) (g : ι → ℤ) :
    diffSet L (insert c R) f g = diffOne L c (diffSet L R f) g :=
  (diffSet_insert L hc f g).trans (diffSet_diffOne L c R f g)

/-- The iterated difference only sees the values at the shifts. -/
theorem diffSet_congr {R : Finset ι} {f f' : (ι → ℤ) → k} {g g' : ι → ℤ}
    (h : ∀ S ⊆ R, f (g + stepVec L S) = f' (g' + stepVec L S)) :
    diffSet L R f g = diffSet L R f' g' :=
  sum_congr rfl fun S hS => by rw [h S (mem_powerset.1 hS)]

/-- A factor that is constant on the shifts comes out. -/
theorem diffSet_const_mul {R : Finset ι} {a f : (ι → ℤ) → k} {g : ι → ℤ} {a₀ : k}
    (ha : ∀ S ⊆ R, a (g + stepVec L S) = a₀) :
    diffSet L R (fun h => a h * f h) g = a₀ * diffSet L R f g := by
  rw [diffSet, diffSet, mul_sum]
  refine sum_congr rfl fun S hS => ?_
  rw [ha S (mem_powerset.1 hS)]
  ring

/-- Iterated differences of an affine function are affine. -/
theorem IsAffineStep.diffSet {f : (ι → ℤ) → k} (hf : IsAffineStep L f) (R : Finset ι) :
    IsAffineStep L (diffSet L R f) := by
  intro c g
  simp only [HenningsSmall.diffSet, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_eq_zero fun S _ => ?_
  have h := hf c (g + stepVec L S)
  simp only [add_right_comm g _ (stepVec L S)]
  linear_combination ((-1 : k) ^ (R.card - S.card)) * h

/-- An affine function on a class is its value plus multiples of its difference. -/
theorem IsAffineStep.apply_add_single {f : (ι → ℤ) → k} (hf : IsAffineStep L f) (c : ι)
    (g : ι → ℤ) (t : ℤ) : f (g + Pi.single c (t * L)) = f g + t * diffOne L c f g := by
  have key : ∀ s : ℤ, f (g + Pi.single c ((s + 1 + 1) * L)) -
    2 * f (g + Pi.single c ((s + 1) * L)) +
      f (g + Pi.single c (s * L)) = 0 := fun s => by
    have h := hf c (g + Pi.single c (s * L))
    rwa [add_assoc, add_assoc, ← Pi.single_add, ← Pi.single_add, show s * L + 2 * L =
      (s + 1 + 1) * L by ring, show s * L + L = (s + 1) * L by ring] at h
  have both : ∀ s : ℤ, f (g + Pi.single c (s * L)) = f g + s * diffOne L c f g ∧
      f (g + Pi.single c ((s + 1) * L)) = f g + (s + 1 : ℤ) * diffOne L c f g := by
    intro s
    induction s with
    | zero => simp [diffOne]
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      have h := key i
      push_cast at ih ⊢
      linear_combination h + 2 * ih.2 - ih.1
    | pred i ih =>
      have h := key (-(i : ℤ) - 1)
      rw [sub_add_cancel] at h
      refine ⟨?_, by rw [sub_add_cancel]; exact ih.1⟩
      push_cast at ih ⊢
      linear_combination h + 2 * ih.1 - ih.2
  exact (both t).1

/-- An iterated difference is periodic in each of its coordinates. -/
theorem IsAffineStep.diffSet_add_single {f : (ι → ℤ) → k} (hf : IsAffineStep L f) {R : Finset ι}
    {c : ι} (hc : c ∈ R) (g : ι → ℤ) (t : ℤ) :
    HenningsSmall.diffSet L R f (g + Pi.single c (t * L)) = HenningsSmall.diffSet L R f g := by
  have h := hf.diffSet (L := L) (R.erase c)
  rw [← insert_erase hc, diffSet_insert' L (notMem_erase c R), diffSet_insert' L
    (notMem_erase c R), diffOne, diffOne, add_assoc, ← Pi.single_add,
    show t * L + L = (t + 1) * L by ring, h.apply_add_single L c g (t + 1),
    h.apply_add_single L c g t, diffOne]
  push_cast
  ring

/-- An iterated difference is periodic under shifts at its coordinates. -/
theorem IsAffineStep.diffSet_add_stepVec {f : (ι → ℤ) → k} (hf : IsAffineStep L f)
    {R S : Finset ι} (hS : S ⊆ R) (g : ι → ℤ) :
    HenningsSmall.diffSet L R f (g + stepVec L S) = HenningsSmall.diffSet L R f g := by
  induction S using Finset.induction with
  | empty => simp
  | @insert c S hc ih =>
    have h := hf.diffSet_add_single L (hS (mem_insert_self c S)) (g + stepVec L S) 1
    rw [one_mul] at h
    rw [stepVec_insert L hc, ← add_assoc, h, ih ((subset_insert c S).trans hS)]

variable [Fintype ι]

/-- The matrix `M` with the rows in `S` replaced by rows of the identity. -/
def minorRows (M : Matrix ι ι ℤ) (S : Finset ι) : Matrix ι ι ℤ :=
  Matrix.of fun a => if a ∈ S then (Pi.single a 1 : ι → ℤ) else M a

/-- The principal minor of `B + diag g` off `S`, as an element of `k`. -/
def minorDet (k : Type*) [CommRing k] (B : Matrix ι ι ℤ) (S : Finset ι) (g : ι → ℤ) : k :=
  ((minorRows (B + Matrix.diagonal g) S).det : k)

/-- No row replaced: the determinant. -/
theorem minorDet_empty (B : Matrix ι ι ℤ) (g : ι → ℤ) :
    minorDet k B ∅ g = ((B + Matrix.diagonal g).det : k) := by
  have : minorRows (B + Matrix.diagonal g) ∅ = B + Matrix.diagonal g := by
    exact Matrix.ext fun a b => by simp [minorRows]
  rw [minorDet, this]

/-- A change at one diagonal entry changes a minor by a multiple of a smaller one. -/
theorem minorDet_add_single (B : Matrix ι ι ℤ) {S : Finset ι} {c : ι} (hc : c ∉ S) (g : ι → ℤ)
    (x : ℤ) :
    minorDet k B S (g + Pi.single c x) = minorDet k B S g + x * minorDet k B (insert c S) g := by
  set M := minorRows (B + Matrix.diagonal g) S
  have h1 : minorRows (B + Matrix.diagonal (g + Pi.single c x)) S =
      M.updateRow c (M c + x • (Pi.single c 1 : ι → ℤ)) := by
    refine Matrix.ext fun a b => ?_
    by_cases ha : a = c
    · subst ha
      rcases eq_or_ne a b with rfl | hb
      · simp [M, minorRows, hc, Matrix.diagonal]; ring
      · simp [M, minorRows, hc, Matrix.diagonal, hb, hb.symm]
    · rw [Matrix.updateRow_ne ha]
      by_cases hS : a ∈ S
      · simp [M, minorRows, hS]
      · simp [M, minorRows, hS, Matrix.diagonal, ha]
  have h2 : minorRows (B + Matrix.diagonal g) (insert c S) = M.updateRow c (Pi.single c 1) := by
    refine Matrix.ext fun a b => ?_
    by_cases ha : a = c
    · subst ha; simp [minorRows]
    · simp [M, minorRows, ha]
  rw [minorDet, minorDet, minorDet, h1, h2, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
    Matrix.updateRow_eq_self]
  push_cast
  ring

/-- The differences of a minor are smaller minors. -/
theorem diffSet_minorDet (B : Matrix ι ι ℤ) {S R : Finset ι} (hd : Disjoint R S) (g : ι → ℤ) :
    diffSet L R (minorDet k B S) g = (L : k) ^ R.card * minorDet k B (S ∪ R) g := by
  induction R using Finset.induction generalizing S with
  | empty => simp
  | @insert c R hc ih =>
    rw [disjoint_insert_left] at hd
    have h : diffOne L c (minorDet k B S) = fun h => (L : k) * minorDet k B (insert c S) h := by
      funext h
      rw [diffOne, minorDet_add_single B hd.1]
      ring
    rw [diffSet_insert L hc, h, diffSet_const_mul L (a := fun _ => (L : k)) (fun _ _ => rfl),
      ih (disjoint_insert_right.2 ⟨hc, hd.2⟩), card_insert_of_notMem hc, pow_succ',
      Finset.insert_union, Finset.union_insert, mul_assoc]

/-- With all rows but one replaced a minor is the diagonal entry. -/
theorem minorDet_erase_one (B : Matrix ι ι ℤ) (j : ι) (g : ι → ℤ) :
    minorDet k B (univ.erase j) g = ((B j j + g j : ℤ) : k) := by
  rw [minorDet, Matrix.det_apply', Finset.sum_eq_single 1 (fun σ _ hσ => ?_) (by simp)]
  · congr 1
    rw [Finset.prod_eq_single j (fun b _ hb => by simp [minorRows, hb]) (by simp)]
    simp [minorRows]
  · have hex : ∃ a, a ≠ j ∧ σ a ≠ a := by
      by_contra! hfix
      refine hσ (Equiv.ext fun a => ?_)
      rcases eq_or_ne a j with rfl | ha
      · by_contra hne
        have := hfix (σ a) hne
        exact hne (σ.injective this)
      · exact hfix a ha
    obtain ⟨a, haj, hσa⟩ := hex
    have hne : σ a ≠ j ∨ σ (σ a) ≠ σ a := Or.inr fun h => hσa (σ.injective h)
    rcases eq_or_ne (σ a) j with h | h
    · obtain ⟨b, hb⟩ := σ.surjective a
      rw [Finset.prod_eq_zero (mem_univ b), mul_zero]
      have hab : a ≠ b := fun e => hσa (e ▸ hb)
      simp [minorRows, hb, haj, hab.symm]
    · rw [Finset.prod_eq_zero (mem_univ a), mul_zero]
      simp [minorRows, h, Ne.symm hσa]

/-- With all rows but two replaced a minor is the two by two principal minor. -/
theorem minorDet_erase_two (B : Matrix ι ι ℤ) {j c : ι} (hjc : j ≠ c) (g : ι → ℤ) :
    minorDet k B ((univ.erase j).erase c) g =
      (((B j j + g j) * (B c c + g c) - B j c * B c j : ℤ) : k) := by
  rw [minorDet, Matrix.det_apply', ← Finset.sum_subset (subset_univ {1, Equiv.swap j c})
    (fun σ _ hσ => ?_)]
  · have hsw : (1 : Equiv.Perm ι) ≠ Equiv.swap j c := fun h => hjc (by
      simpa using (congrArg (fun e : Equiv.Perm ι => e j) h))
    have hp : ∀ σ : Equiv.Perm ι, (∀ b, b ≠ j → b ≠ c → σ b = b) →
        (∏ b, minorRows (B + Matrix.diagonal g) ((univ.erase j).erase c) (σ b) b) =
          (∏ b ∈ ({j, c} : Finset ι),
            minorRows (B + Matrix.diagonal g) ((univ.erase j).erase c) (σ b) b) := fun σ hσ =>
      (Finset.prod_subset (subset_univ _) fun b _ hb => by
        simp only [mem_insert, mem_singleton, not_or] at hb
        simp [minorRows, hσ b hb.1 hb.2, hb.1, hb.2]).symm
    rw [sum_pair hsw, hp 1 (fun _ _ _ => rfl),
      hp _ (fun b h1 h2 => Equiv.swap_apply_of_ne_of_ne h1 h2), prod_pair hjc, prod_pair hjc]
    simp [minorRows, Equiv.Perm.sign_swap hjc, hjc, hjc.symm]
    ring
  · simp only [mem_insert, mem_singleton, not_or] at hσ
    have hex : ∃ b, σ b ≠ j ∧ σ b ≠ c ∧ σ b ≠ b := by
      by_contra! h
      have hfix : ∀ a, a ≠ j → a ≠ c → σ a = a := fun a ha hb => by
        obtain ⟨b, hb'⟩ := σ.surjective a
        have := h b (by rwa [hb']) (by rwa [hb'])
        rw [← hb', this]
        exact this
      have hmem : ∀ a, a = j ∨ a = c → σ a = j ∨ σ a = c := fun a ha => by
        by_contra! hne
        have := hfix (σ a) hne.1 hne.2
        rcases ha with rfl | rfl
        · exact hne.1 (σ.injective this)
        · exact hne.2 (σ.injective this)
      rcases hmem j (.inl rfl) with hj | hj
      · refine hσ.1 (Equiv.ext fun a => ?_)
        rcases eq_or_ne a j with rfl | ha
        · exact hj
        rcases eq_or_ne a c with rfl | hb
        · exact (hmem a (.inr rfl)).resolve_left fun e => ha (σ.injective (e.trans hj.symm))
        · exact hfix a ha hb
      · refine hσ.2 (Equiv.ext fun a => ?_)
        rcases eq_or_ne a j with rfl | ha
        · simpa using hj
        rcases eq_or_ne a c with rfl | hb
        · simpa using (hmem a (.inr rfl)).resolve_right fun e => ha (σ.injective (e.trans hj.symm))
        · rw [Equiv.swap_apply_of_ne_of_ne ha hb]; exact hfix a ha hb
    obtain ⟨b, h1, h2, h3⟩ := hex
    rw [Finset.prod_eq_zero (mem_univ b), mul_zero]
    simp [minorRows, h1, h2, Ne.symm h3]

end HenningsSmall
